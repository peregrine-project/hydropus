import Asm.Nat.CmpRun

/-!
# The eraser's run on `Nat.succ`

Under `nat := .machine` the eraser compiles `Nat.succ a` to `Nat.add a' 1` after registering `Nat`
as a λ□ inductive (`visitConstructor`, `register_inductive`). `erasePure_succ_realises`: for an
expression `a` of the fragment `NExp`, run from the initial state, the pure eraser emits
`Nat.add a' (enc 1)` (`succE`), which evaluates under `LBEvalP RNat` to `enc (a + 1)` and realises
`a + 1` in `asmModelR`. The hypotheses on the declarations are `NatCtorDecls`: `Nat`, `Nat.zero` and
`Nat.succ` declared as Lean declares them, the constructors not `@[extern]` in the view.
-/

open Lean Erasure EraseProof EraseProof.TravFrame

namespace AsmNat

variable {pc : PureCtx} {st : ErasureState} {tc : TravCtx} {ps : PureState} {fuel : Nat}

theorem withAppEta_one {A : Expr} {T : Expr} {k : Expr → Array Expr → EraseT PureM LBTerm}
    (hT : Pure.inferType ⟨pc.decls⟩ oracleFuel tc.locals List.nil (.app (.const ``Nat.succ List.nil) A) = .ok T) :
    (withAppEtaToMinArity (m := PureM) (fuel + 1) (.app (.const ``Nat.succ List.nil) A) 1 k).runPure
      st tc pc ps = (k (.const ``Nat.succ List.nil) #[A]).runPure st tc pc ps := by
  rw [withAppEtaToMinArity]
  have hI : ((Backend.inferType (m := PureM) tc.lctx tc.locals
      (.app (.const ``Nat.succ List.nil) A)).run pc).run ps = .ok (T, ps) := by
    show ((match Pure.inferType ⟨pc.decls⟩ oracleFuel tc.locals List.nil _ with
      | .ok t => (pure t : PureM Expr) | .error err => throw err).run pc).run ps = _
    rw [hT]
    rfl
  simp only [runPure_bind, runPure_liftM, runPure_read', hbind, hI]
  simp only [withApp_app1']
  rw [withAppEtaToMinArity.go.eq_def]
  rfl

theorem visitConstApp_succ {A : Expr} {T : Expr} {cv : ConstructorVal}
    (hf : findConst pc.decls ``Nat.succ = some (.ctorInfo cv)) (har : cv.numParams + cv.numFields = 1)
    (hT : Pure.inferType ⟨pc.decls⟩ oracleFuel tc.locals List.nil (.app (.const ``Nat.succ List.nil) A) = .ok T) :
    (visitConstApp (m := PureM) (fuel + 2) (.app (.const ``Nat.succ List.nil) A)).runPure st tc pc ps =
      (visitConstructor (m := PureM) (fuel + 1) ``Nat.succ #[A]).runPure st tc pc ps := by
  rw [visitConstApp, withApp_app1']
  have hc : Erasure.casesInfo? pc.decls ``Nat.succ = none := rfl
  have ha : Erasure.ctorArity? pc.decls ``Nat.succ = some 1 := by
    simp [Erasure.ctorArity?, hf, har]
  have h1 : (ReaderT.run (Backend.casesInfo? (m := PureM) ``Nat.succ) pc).run ps =
      .ok (Erasure.casesInfo? pc.decls ``Nat.succ, ps) := rfl
  have h2 : (ReaderT.run (Backend.ctorArity? (m := PureM) ``Nat.succ) pc).run ps =
      .ok (Erasure.ctorArity? pc.decls ``Nat.succ, ps) := rfl
  simp only [runPure_bind, runPure_liftM, h1, h2, hc, ha, hbind]
  exact withAppEta_one hT

open EraseProof.Test.NVL (Nat_ind Zero_ctor Succ_ctor sTy tN)

/-- `Nat`, `Nat.zero` and `Nat.succ` are declared as Lean declares them, and the view does not
mark the constructors `@[extern]`. -/
structure NatCtorDecls (pc : PureCtx) : Prop where
  nat : findConst pc.decls ``Nat = some (.inductInfo Nat_ind)
  zero : findConst pc.decls ``Nat.zero = some (.ctorInfo Zero_ctor)
  succ : findConst pc.decls ``Nat.succ = some (.ctorInfo Succ_ctor)
  extZ : pc.view.isExtern ``Nat.zero = false
  extS : pc.view.isExtern ``Nat.succ = false

theorem runPure_get' : (get : EraseT PureM ErasureState).runPure st tc pc ps = .ok ((st, st), ps) := rfl

theorem runPure_pure' {α : Type} (a : α) :
    (pure a : EraseT PureM α).runPure st tc pc ps = .ok ((a, st), ps) := rfl

theorem runPure_modify' (f : ErasureState → ErasureState) :
    (modify f : EraseT PureM Unit).runPure st tc pc ps = .ok (((), f st), ps) := rfl

theorem runPure_readPC :
    (liftM (read : PureM PureCtx) : EraseT PureM PureCtx).runPure st tc pc ps = .ok ((pc, st), ps) := rfl

theorem runPure_isPropFormer (e : Expr) :
    (liftM (Backend.isPropFormerType (m := PureM) e) : EraseT PureM Bool).runPure st tc pc ps =
      (match Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel List.nil e with
        | .ok b => .ok ((b, st), ps) | .error err => .error err) := by
  show ((match Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel List.nil e with
    | .ok b => (pure b : PureM Bool) | .error err => throw err).run pc).run ps >>= _ = _
  cases Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel List.nil e <;> rfl

theorem readRun : (ReaderT.run (read : PureM PureCtx) pc).run ps = .ok (pc, ps) := rfl

theorem isPropFormer_sort1 (decls : List ConstantInfo) :
    Pure.isPropFormerType ⟨decls⟩ oracleFuel List.nil (.sort (.succ .zero)) = .ok false := by
  rw [oracleFuel_eq]
  rfl

theorem runPure_argMask (lctx : LocalContext) (ci : ConstructorVal) :
    (liftM (Backend.argMask (m := PureM) lctx ci) : EraseT PureM ConstructorArgMask).runPure st tc pc ps =
      .ok ((Array.replicate ci.numFields .keep, st), ps) := rfl

theorem runPure_map' {α β : Type} (f : α → β) (x : EraseT PureM α) :
    (f <$> x).runPure st tc pc ps = (x.runPure st tc pc ps) >>= fun r => .ok ((f r.1.1, r.1.2), r.2) := by
  simp only [EraseT.runPure]
  show ((((StateT.map f x).run st).run tc).run pc).run ps = _
  simp only [StateT.run, StateT.map]
  rfl

/-- **The registration of `Nat`** from the initial state: no constant is registered. -/
theorem register_nat (hN : NatCtorDecls pc) :
    ∃ st', (register_inductive (m := PureM) Nat_ind).runPure ({} : ErasureState) tc pc ps =
      .ok ((({ mutualBlockName := mutualBlockKername [``Nat], idx := 0 }, [#[], #[.keep]]), st'), ps) ∧
      st'.constants = ({} : ErasureState).constants := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN
  have hP : ∀ st ps, (liftM (Backend.isPropFormerType (m := PureM) (.sort (.succ .zero))) :
      EraseT PureM Bool).runPure st tc pc ps = .ok ((false, st), ps) := by
    intro st ps
    rw [runPure_isPropFormer, isPropFormer_sort1]
  simp [register_inductive, getConst, Backend.findConst?, PureM.findConst?, h1, h2, h3, h4, h5,
    Backend.isExtern, Nat_ind, runPure_bind, runPure_liftM, runPure_read', hbind, runPure_get',
    runPure_pure', runPure_modify', List.mapM_cons, Zero_ctor, Succ_ctor, readRun]
  by_cases hr : tc.config.remove_irrel_constr_args = true <;>
    simp [hr, runPure_bind, runPure_read', runPure_argMask, runPure_pure', hbind, hP, getOrFail,
      runPure_map']

theorem visitConstructor_succ (hN : NatCtorDecls pc) (hcfg : tc.config.nat = .machine) (A : Expr) (g : Nat) :
    ∃ st', st'.constants = ({} : ErasureState).constants ∧
      (visitConstructor (m := PureM) (g + 1) ``Nat.succ #[A]).runPure {} tc pc ps =
        ((visitConst (m := PureM) g (.const ``Nat.add List.nil)) >>= fun f =>
          visitAppArgs (m := PureM) g f #[A, .lit (.natVal 1)]).runPure st' tc pc ps := by
  obtain ⟨st', hreg, hc⟩ := register_nat (tc := tc) (ps := ps) hN
  refine ⟨st', hc, ?_⟩
  have h1 := hN.succ
  have h2 := hN.nat
  have h5 := hN.extS
  rw [visitConstructor]
  simp [getConst, Backend.findConst?, PureM.findConst?, h1, h2, h5, Backend.isExtern, Succ_ctor,
    runPure_bind, runPure_liftM, runPure_read', hbind, readRun, hreg, hcfg, runPure_pure', getOrFail]
  done

/-! ## The oracle on `Nat.succ a` -/

theorem inferType_succ {decls : List ConstantInfo}
    (hS : findConst decls ``Nat.succ = some (.ctorInfo Succ_ctor)) (e : NExp)
    (f : Nat) (ls : List Local) :
    Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.app (.const ``Nat.succ List.nil) e.toExpr) =
      .ok (.const ``Nat List.nil) := by
  simp [Pure.inferType, hS, Succ_ctor, sTy, tN]
  rfl

theorem isErasable_succ {decls : List ConstantInfo} (hD : OracleDecls decls)
    (hS : findConst decls ``Nat.succ = some (.ctorInfo Succ_ctor)) (e : NExp)
    (f : Nat) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ (f + 3) ls (.app (.const ``Nat.succ List.nil) e.toExpr) = .ok false := by
  obtain ⟨iv, hN, hlp, hty⟩ := hD.nat
  have hT := inferType_succ hS e f ls
  have hA : Pure.isArity ⟨decls⟩ (f + 3) ls (.const ``Nat List.nil) = .ok false := by
    simp [Pure.isArity, hN, Pure.whnf]; rfl
  have hS' : Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.const ``Nat List.nil) =
      .ok (.sort (.succ .zero)) := by
    have hlp' : (ConstantInfo.inductInfo iv).levelParams = [] := hlp
    have hty' : (ConstantInfo.inductInfo iv).type = .sort (.succ .zero) := hty
    simp [Pure.inferType, hN, hlp', hty', Pure.instLevels, Pure.instLevel]; rfl
  simp [Pure.isErasable, Erasure.spine, hS, hT, hA, hS', Pure.whnf, Pure.alwaysZero, bind,
    Except.bind, pure, Except.pure]

/-! ## The run on `Nat.succ a` -/

/-- What the eraser emits for `Nat.succ a`: `Nat.add a 1`. -/
def succE (e : NExp) : NExp := .app2 ``Nat.add Nat.add e (.lit 1)

theorem succE_den (e : NExp) : (succE e).den = e.den + 1 := rfl

theorem axSt_of_constants {st : ErasureState} (h : st.constants = ({} : ErasureState).constants) :
    AxSt st := ⟨fun n kn hk => by rw [h] at hk; simp at hk⟩

/-- **The run of the traversal on `Nat.succ a`** from the initial state. -/
theorem run_succ (hD : OracleDecls pc.decls) (hN : NatCtorDecls pc)
    (hcfg : tc.config.nat = .machine) (hfix : tc.fixvars = none) (e : NExp)
    (hl : e.Lits) (hax : e.OpsAx pc.decls)
    (hem : OpEmit pc tc.config ``Nat.add ∧ e.Emit pc tc.config)
    (hinl : pc.view.inlineAttr? ``Nat.add = none ∧ e.NoInline pc.view)
    (fuel : Nat) (hfu : e.need + 5 ≤ fuel) :
    ∃ st', (visitExpr (m := PureM) fuel (.app (.const ``Nat.succ List.nil) e.toExpr)).runPure {} tc pc ps =
      .ok (((succE e).toLB, st'), ps) ∧ AxSt st' ∧ (succE e).Reg st' := by
  have hg3 : 3 ≤ e.need := NExp.need_ge e
  obtain ⟨g', rfl⟩ : ∃ g', fuel = g' + 8 := ⟨fuel - 8, by omega⟩
  have hga : e.need ≤ g' + 3 := by omega
  have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals
      (.app (.const ``Nat.succ List.nil) e.toExpr) = .ok false := by
    rw [oracleFuel_eq]
    exact isErasable_succ hD hN.succ e _ _
  have hT : Pure.inferType ⟨pc.decls⟩ oracleFuel tc.locals List.nil
      (.app (.const ``Nat.succ List.nil) e.toExpr) = .ok (.const ``Nat List.nil) := by
    rw [oracleFuel_eq]
    exact inferType_succ hN.succ e _ _
  obtain ⟨st₀, hc₀, hk₀⟩ := visitConstructor_succ (ps := ps) hN hcfg e.toExpr (g' + 4)
  have H₀ := axSt_of_constants hc₀
  obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run (ps := ps) hem.1 hinl.1 hfix H₀ g'
  obtain ⟨st₂, h2, H2, m2, r2⟩ := run_nexp (ps := ps) hD hcfg hfix e hl hax hem.2 hinl.2
    (g' + 3) hga st₁ H1
  obtain ⟨st₃, h3, H3, m3, _⟩ := run_nexp (ps := ps) hD hcfg hfix (.lit 1) (show 1 ≤ machineMaxLiteral by decide) trivial
    trivial trivial (g' + 3) (by simp [NExp.need]) st₂ H2
  refine ⟨st₃, ?_, H3, ?_, NExp.Reg.mono m3 r2, trivial⟩
  · rw [visitExpr_app_step he, visitApp_app1, visitConstApp_succ hN.succ rfl hT, hk₀, runPure_bind,
      h1, hbind, visitAppArgs_two]
    simp only [NExp.toExpr] at h3
    rw [h2, hbind, h3, hbind]
    rfl
  · obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
    rw [m3 _ kn (m2 _ kn hk')]; rfl

/-- **The pure eraser on `Nat.succ a`**: it emits `Nat.add a' (enc 1)`, which evaluates under
`LBEvalP RNat` to `enc (a + 1)` and realises `a + 1` at `anat` in `asmModelR ρ RNat` over the
emitted environment. -/
theorem erasePure_succ_realises {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (hD : OracleDecls decls) (hN : NatCtorDecls ⟨decls, view⟩) (hcfg : cfg.nat = .machine)
    (e : NExp) (hf : e.Frag) (hax : e.OpsAx decls)
    (hem : OpEmit ⟨decls, view⟩ cfg ``Nat.add ∧ e.Emit ⟨decls, view⟩ cfg)
    (hinl : view.inlineAttr? ``Nat.add = none ∧ e.NoInline view) (hfuel : e.need + 5 ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls (.app (.const ``Nat.succ List.nil) e.toExpr) =
        .ok (.untyped lenv (some (succE e).toLB), inl) ∧
      (∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv (succE e).toLB (enc (e.den + 1))) ∧
      ∀ ρ : NaturalModel.SetModel.Real.RParams, ρ.lenv = lenv →
        CompR.{u} ρ RNat anat (natEl (e.den + 1)) (succE e).toLB := by
  obtain ⟨st', hrun, H, hr⟩ := run_succ (pc := ⟨decls, view⟩) (tc := { «config» := cfg })
    (ps := {}) hD hN hcfg rfl e (NExp.Frag.lits hf) hax hem hinl travFuel hfuel
  have hf' : (succE e).Frag := ⟨rfl, hf, show 1 ≤ machineMaxLiteral by decide⟩
  have hax' := NExp.Reg.axs H hr
  refine ⟨st'.gdecls, st'.inlinings, ?_, fun fl => (succE e).evalP hf' hax', fun ρ hρ => ?_⟩
  · unfold erasePure
    rw [hrun]
    rfl
  · exact (succE e).realises hf' (hρ ▸ hax')

/-! ## Non-vacuity: `Nat.succ (2 ^ 100 + 1)` -/

namespace NonVacuity

theorem natCtorDecls_DN : NatCtorDecls ⟨DN, viewN⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The erasure of `Nat.succ (Nat.add (Nat.pow 2 100) 1)` realises `2 ^ 100 + 2`. -/
theorem s1_realises : ∃ lenv inl,
    erasePure viewN cfgM DN (.app (.const ``Nat.succ List.nil) n1.toExpr) =
        .ok (.untyped lenv (some (succE n1).toLB), inl) ∧
      (∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv (succE n1).toLB (enc (2 ^ 100 + 2))) ∧
      ∀ ρ : NaturalModel.SetModel.Real.RParams, ρ.lenv = lenv →
        CompR.{0} ρ RNat anat (natEl (2 ^ 100 + 2)) (succE n1).toLB :=
  erasePure_succ_realises oracleDecls_DN natCtorDecls_DN rfl n1 n1_frag n1_opsAx
    ⟨.inl ⟨_, rfl⟩, n1_emit⟩ ⟨rfl, n1_noInline⟩ (by decide)

end NonVacuity

end AsmNat
