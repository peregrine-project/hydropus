import Asm.Nat.MRun

/-!
# The eraser's run on decisions

A decision `op a b` with `op : (a b : Nat) → Decidable P` (`Nat.decEq`, `Nat.decLt`, `Nat.decLe`),
`a`, `b` in the fragment `NExp`. The oracle answers `false` when `Decidable` is declared as an
inductive of type `Prop → Type` (`isErasable_dec`); the traversal's run is that of a comparison
(`run_cmpE`, the run of `run_cmp` from any non-erasable head); the emitted program evaluates
under `LBEvalP RNat` to `decT` of the value (`erasePure_dec_eval`).
-/

open Lean Erasure EraseProof EraseProof.TravFrame

namespace AsmNat

/-- `(a b : Nat) → Decidable P`. -/
def decTy (P : Expr) : Expr :=
  .forallE `a (.const ``Nat List.nil)
    (.forallE `b (.const ``Nat List.nil) (.app (.const ``Decidable List.nil) P) .default) .default

/-- `Decidable` is an inductive of type `Prop → Type` without universe parameters. -/
def DecDecl (decls : List ConstantInfo) : Prop :=
  ∃ iv : InductiveVal, findConst decls ``Decidable = some (.inductInfo iv) ∧
    iv.levelParams = [] ∧ iv.type = .forallE `p (.sort .zero) (.sort (.succ .zero)) .default

variable {decls : List ConstantInfo}

theorem iotaApp_dec {iv : InductiveVal} (hN : findConst decls ``Decidable = some (.inductInfo iv))
    (X : Expr) : Pure.iotaApp? decls (.app (.const ``Decidable List.nil) X) = none := by
  unfold Pure.iotaApp?
  simp [Erasure.spine, hN]

/-- **The oracle on decisions**: not erasable. -/
theorem isErasable_dec (hDec : DecDecl decls) {n : Name} {P : Expr} (hop : OpTy decls n (decTy P))
    (A B : Expr) (f : Nat) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ (f + 3) ls (.app (.app (.const n List.nil) A) B) = .ok false := by
  obtain ⟨iv, hN, hlp, hty⟩ := hDec
  obtain ⟨ci, hf, hl, ht, hnt⟩ := hop
  have hlp' : (ConstantInfo.inductInfo iv).levelParams = [] := hlp
  have hty' : (ConstantInfo.inductInfo iv).type =
      .forallE `p (.sort .zero) (.sort (.succ .zero)) .default := hty
  have hI := iotaApp_dec hN
  cases ci with
  | thmInfo tv => exact absurd rfl (hnt tv)
  | _ =>
    simp [hI, Pure.isErasable, Erasure.spine, hf, hl, ht, hN, hlp', hty', decTy, Pure.inferType,
      Pure.isArity, Pure.whnf, Pure.instLevels, Pure.instLevel, Expr.instantiate1', Pure.alwaysZero,
      bind, Except.bind, pure, Except.pure]
    done

variable {pc : PureCtx} {tc : TravCtx} {ps : PureState}

/-- The run of `run_cmp`, for any head that the oracle does not erase. -/
theorem run_cmpE (hD : OracleDecls pc.decls) (hcfg : tc.config.nat = .machine)
    (hfix : tc.fixvars = none) (e : CmpExp)
    (he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals e.toExpr = .ok false)
    (hl : e.a.Lits ∧ e.b.Lits) (hax : e.a.OpsAx pc.decls ∧ e.b.OpsAx pc.decls)
    (hem : OpEmit pc tc.config e.name ∧ e.a.Emit pc tc.config ∧ e.b.Emit pc tc.config)
    (hinl : pc.view.inlineAttr? e.name = none ∧ e.a.NoInline pc.view ∧ e.b.NoInline pc.view)
    (fuel : Nat) (hfu : max e.a.need e.b.need + 4 ≤ fuel) (st : ErasureState) (H : AxSt st) :
    ∃ st', (visitExpr (m := PureM) fuel e.toExpr).runPure st tc pc ps =
      .ok ((e.toLB, st'), ps) ∧ AxSt st' ∧ Mono st st' ∧ (st'.constants[e.name]?).isSome ∧
        e.a.Reg st' ∧ e.b.Reg st' := by
  obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 4 := ⟨fuel - 4, by omega⟩
  have hga : e.a.need ≤ g := by omega
  have hgb : e.b.need ≤ g := by omega
  have hg3 : 3 ≤ g := le_trans (NExp.need_ge _) hga
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
  obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run (ps := ps) hem.1 hinl.1 hfix H g'
  obtain ⟨st₂, h2, H2, m2, r2⟩ := run_nexp (ps := ps) hD hcfg hfix e.a hl.1 hax.1 hem.2.1
    hinl.2.1 (g' + 3) hga st₁ H1
  obtain ⟨st₃, h3, H3, m3, r3⟩ := run_nexp (ps := ps) hD hcfg hfix e.b hl.2 hax.2 hem.2.2
    hinl.2.2 (g' + 3) hgb st₂ H2
  refine ⟨st₃, ?_, H3, (m1.trans m2).trans m3, ?_, NExp.Reg.mono m3 r2, r3⟩
  · simp only [CmpExp.toExpr] at he ⊢
    rw [visitExpr_app_step he, visitApp_app2, visitConstApp_op2 hem.1, runPure_bind, h1, hbind,
      visitAppArgs_two, h2, hbind, h3, hbind]
    rfl
  · obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
    rw [m3 _ kn (m2 _ kn hk')]; rfl

/-- **The pure eraser on a decision**, and the evaluation of the emitted program to `decT` of the
value. -/
theorem erasePure_dec_eval {view : EnvView} {cfg : ErasureConfig} {P : Expr}
    (hD : OracleDecls decls) (hDec : DecDecl decls) (hcfg : cfg.nat = .machine) (e : CmpExp)
    (hdec : e.dec = true) (hf : e.Frag) (hop : OpTy decls e.name (decTy P))
    (hax : e.a.OpsAx decls ∧ e.b.OpsAx decls)
    (hem : OpEmit ⟨decls, view⟩ cfg e.name ∧ e.a.Emit ⟨decls, view⟩ cfg ∧ e.b.Emit ⟨decls, view⟩ cfg)
    (hinl : view.inlineAttr? e.name = none ∧ e.a.NoInline view ∧ e.b.NoInline view)
    (hfuel : max e.a.need e.b.need + 4 ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls e.toExpr = .ok (.untyped lenv (some e.toLB), inl) ∧
      e.Axs lenv ∧ ∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv e.toLB (decT e.den) := by
  have he : Pure.isErasable ⟨decls⟩ oracleFuel ([] : List Local) e.toExpr = .ok false := by
    rw [oracleFuel_eq]
    exact isErasable_dec hDec hop _ _ _ _
  obtain ⟨st', hrun, H, _, hr, ra, rb⟩ := run_cmpE (pc := ⟨decls, view⟩) (tc := { «config» := cfg })
    (ps := {}) hD hcfg rfl e he ⟨NExp.Frag.lits hf.2.1, NExp.Frag.lits hf.2.2⟩ hax hem hinl
    travFuel hfuel {} axSt_empty
  have hax' : e.Axs st'.gdecls := by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp hr
    obtain ⟨rfl, hl⟩ := H.reg _ kn hk
    exact ⟨hl, NExp.Reg.axs H ra, NExp.Reg.axs H rb⟩
  refine ⟨st'.gdecls, st'.inlinings, ?_, hax', fun fl => ?_⟩
  · unfold erasePure
    rw [hrun]
    rfl
  · have := (e.eval hf hax' (fl := fl)).toP
    simpa [CmpExp.resT, hdec] using this

/-! ## Non-vacuity: `Nat.decEq (2 ^ 100 + 1) (2 ^ 100 + 1)` -/

namespace NonVacuity

/-- `Decidable` as Lean declares it. -/
def Dec_ind : InductiveVal :=
  { name := ``Decidable, levelParams := [], type := .forallE `p (.sort .zero) (.sort (.succ .zero)) .default,
    numParams := 1, numIndices := 0, all := [``Decidable], ctors := [``Decidable.isFalse, ``Decidable.isTrue],
    numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }

/-- `n = m` with `n`, `m` the bound variables `1` and `0`. -/
def eqP : Expr :=
  .app (.app (.app (.const ``Eq (List.cons (.succ .zero) List.nil)) (.const ``Nat List.nil)) (.bvar 1))
    (.bvar 0)

/-- `DN` with `Nat.decEq` as an axiom of type `(a b : Nat) → Decidable (a = b)` and `Decidable`. -/
def DD : List ConstantInfo :=
  .axiomInfo { name := ``Nat.decEq, levelParams := [], type := decTy eqP, isUnsafe := false } ::
    DN ++ [.inductInfo Dec_ind]

/-- The view over `DD`. -/
def viewD : EnvView where
  find? := findConst DD
  isExtern _ := false
  inlineAttr? _ := none
  implementedBy? _ := none

/-- `Nat.decEq n1 n1`, both sides above the machine-integer range. -/
def d1 : CmpExp := { name := ``Nat.decEq, f := fun a b => a == b, dec := true, a := n1, b := n1 }

theorem d1_frag : d1.Frag := ⟨rfl, n1_frag, n1_frag⟩

theorem d1_den : d1.den = true := by decide

theorem d1_eval : ∃ lenv inl,
    erasePure viewD cfgM DD d1.toExpr = .ok (.untyped lenv (some d1.toLB), inl) ∧
      d1.Axs lenv ∧ ∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv d1.toLB (decT true) :=
  erasePure_dec_eval (P := eqP) ⟨⟨EraseProof.Test.NVL.Nat_ind, rfl, rfl, rfl⟩⟩ ⟨Dec_ind, rfl, rfl, rfl⟩
    rfl d1 rfl d1_frag (OpTy.ax rfl rfl rfl)
    ⟨⟨OpTy.ax rfl rfl rfl, ⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩, trivial⟩,
      ⟨OpTy.ax rfl rfl rfl, ⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩, trivial⟩⟩
    ⟨.inl ⟨_, rfl⟩, ⟨.inl ⟨_, rfl⟩, ⟨.inl ⟨_, rfl⟩, trivial, trivial⟩, trivial⟩,
      ⟨.inl ⟨_, rfl⟩, ⟨.inl ⟨_, rfl⟩, trivial, trivial⟩, trivial⟩⟩
    ⟨rfl, ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩, ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩⟩
    (by decide)

end NonVacuity

end AsmNat
