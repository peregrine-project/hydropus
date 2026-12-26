import Asm.Nat.CaseRun

/-!
# The eraser's run on `Nat.casesOn`

Under `nat := .machine` the eraser compiles `Nat.casesOn (motive := fun _ => Nat) d z s` to
`let n := d' in case (Nat.beq n 0) of [false ↦ s' (Nat.sub n 1), true ↦ z']`, registering `Bool`
(`visitCases`, `visitCasesOn`). For `d`, `z` in `MExp` and `s = fun m => B` with `B` in `MExp` (not
using `m`): the oracle (`isErasable_casesE`, `casesInfo_nat`), the run of the traversal
(`run_cases`, under the invariant `NatInv`, which records the λ□ block `Bool` once registered), the
evaluation of the emitted term (`casesT'_eval`), and the theorem at `erasePure`
(`erasePure_cases_realises`: the emitted program evaluates to `enc` of the value and realises it in
`asmModelR`). Instance: `cases1_realises`.
-/

open Lean Erasure EraseProof EraseProof.TravFrame

namespace AsmNat

open EraseProof.Test.NVL (Nat_ind Zero_ctor Succ_ctor Nat_rec tN sTy)
open EraseProof.Test.NVA (Nat_casesOn)

/-- `Nat.casesOn` and `Nat.rec` declared as Lean declares them. -/
structure NatCasesDecls (decls : List ConstantInfo) : Prop where
  nat : findConst decls ``Nat = some (.inductInfo Nat_ind)
  zero : findConst decls ``Nat.zero = some (.ctorInfo Zero_ctor)
  succ : findConst decls ``Nat.succ = some (.ctorInfo Succ_ctor)
  cases : findConst decls ``Nat.casesOn = some (.defnInfo Nat_casesOn)
  recr : findConst decls ``Nat.rec = some (.recInfo Nat_rec)

/-- The `CasesInfo` of `Nat.casesOn`. -/
def natCI : Lean.CasesInfo :=
  { declName := ``Nat.casesOn, indName := ``Nat, arity := 4, discrPos := 1, motivePos := 0,
    altsRange := { lower := 2, upper := 4 },
    altNumParams := #[.ctor ``Nat.zero 0, .ctor ``Nat.succ 1] }

theorem casesInfo_nat {decls : List ConstantInfo} (h : NatCasesDecls decls) :
    Erasure.casesInfo? decls ``Nat.casesOn = some natCI := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h5' : findConst decls (mkRecName ``Nat) = some (.recInfo Nat_rec) := h5
  have hA : Erasure.ctorAlts decls ([``Nat.zero, ``Nat.succ]) =
      some ([.ctor ``Nat.zero 0, .ctor ``Nat.succ 1]) := by
    simp [Erasure.ctorAlts, h2, h3]; exact ⟨rfl, rfl⟩
  have hB : Erasure.blockCtorCount decls (Nat_rec.all.take (Nat_rec.all.idxOf ``Nat)) = some 0 := rfl
  simp only [Erasure.casesInfo?, h1, h4, h5']
  rw [show Nat_ind.ctors = ([``Nat.zero, ``Nat.succ]) from rfl, hA, hB]
  rfl

/-- `fun _ : Nat => Nat`. -/
def motN : Expr := .lam `x tN tN .default

/-- `Nat.casesOn (motive := fun _ => Nat) d z s`. -/
def casesE (d z s : Expr) : Expr :=
  .app (.app (.app (.app (.const ``Nat.casesOn (List.cons (.succ .zero) List.nil)) motN) d) z) s

variable {decls : List ConstantInfo}

theorem motN_lift (k : Nat) : motN.liftLooseBVars' 0 k = motN := rfl

theorem motN_inst (a : Expr) (k : Nat) : motN.instantiate1' a k = motN := rfl

/-- The type the oracle infers: the motive applied to the (substituted) discriminant. -/
def casesX (d z s : Expr) : Expr := ((d.liftLooseBVars' 0 2).instantiate1' z 1).instantiate1' s

theorem inferType_casesE (h : NatCasesDecls decls) (d z s : Expr) (f : Nat) (ls : List Local) :
    Pure.inferType ⟨decls⟩ (f + 8) ls List.nil (casesE d z s) = .ok (.app motN (casesX d z s)) := by
  simp [casesE, Pure.inferType, h.cases, Nat_casesOn, EraseProof.Test.NVA.casesOnTy, Pure.instLevels,
    Pure.whnf, Expr.instantiate1', ConstantInfo.levelParams, ConstantInfo.type,
    ConstantInfo.toConstantVal, Pure.instLevel, EraseProof.Test.NVL.motTy, tN,
    EraseProof.Test.NVL.cZ, EraseProof.Test.NVL.cS, motN_lift, motN_inst, casesX]
  rfl

theorem isArity_motN (h : NatCasesDecls decls) (X : Expr) (f : Nat) (ls : List Local) :
    Pure.isArity ⟨decls⟩ (f + 3) ls (.app motN X) = .ok false := by
  simp [Pure.isArity, Pure.whnf, motN, tN, Expr.instantiate1', Pure.iotaApp?, Erasure.spine, h.nat]
  rfl

theorem inferType_motN (h : NatCasesDecls decls) (X : Expr) (f : Nat) (ls : List Local) :
    Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.app motN X) = .ok (.sort (.succ .zero)) := by
  simp [Pure.inferType, Pure.whnf, motN, tN, Expr.instantiate1', h.nat, Nat_ind,
    ConstantInfo.levelParams, ConstantInfo.type, ConstantInfo.toConstantVal, Pure.instLevels]
  rfl

theorem isErasable_casesE (h : NatCasesDecls decls) (d z s : Expr) (f : Nat) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ (f + 8) ls (casesE d z s) = .ok false := by
  have hT := inferType_casesE h d z s f ls
  have hA : Pure.isArity ⟨decls⟩ (f + 8) ls (.app motN (casesX d z s)) = .ok false :=
    isArity_motN h (casesX d z s) (f + 5) ls
  have hS : Pure.inferType ⟨decls⟩ (f + 8) ls List.nil (.app motN (casesX d z s)) =
      .ok (.sort (.succ .zero)) := inferType_motN h (casesX d z s) (f + 5) ls
  have hc : findConst decls ``Nat.casesOn = some (.defnInfo Nat_casesOn) := h.cases
  have hsp : Erasure.spine (casesE d z s) =
      (.const ``Nat.casesOn (List.cons (.succ .zero) List.nil), [motN, d, z, s]) := rfl
  simp only [Pure.isErasable, hsp, hc, hT, hbind, hA, hS]
  rfl

variable {pc : PureCtx} {st : ErasureState} {tc : TravCtx} {ps : PureState}

theorem withApp_casesE {γ : Sort _} (d z s : Expr) (k : Expr → Array Expr → γ) :
    (casesE d z s).withApp k =
      k (.const ``Nat.casesOn (List.cons (.succ .zero) List.nil)) #[motN, d, z, s] := by
  krfl

theorem oracleFuel_eq8 : oracleFuel = (2 ^ 20 - 8) + 8 := by decide

theorem withAppEta_cases (h : NatCasesDecls pc.decls) (d z s : Expr) (g : Nat)
    (k : Expr → Array Expr → EraseT PureM LBTerm) :
    (withAppEtaToMinArity (m := PureM) (g + 1) (casesE d z s) 4 k).runPure st tc pc ps =
      (k (.const ``Nat.casesOn (List.cons (.succ .zero) List.nil)) #[motN, d, z, s]).runPure
        st tc pc ps := by
  rw [withAppEtaToMinArity]
  have hT : Pure.inferType ⟨pc.decls⟩ oracleFuel tc.locals List.nil (casesE d z s) =
      .ok (.app motN (casesX d z s)) := by
    rw [oracleFuel_eq8]; exact inferType_casesE h d z s _ _
  have hI : ((Backend.inferType (m := PureM) tc.lctx tc.locals (casesE d z s)).run pc).run ps =
      .ok (.app motN (casesX d z s), ps) := by
    show ((match Pure.inferType ⟨pc.decls⟩ oracleFuel tc.locals List.nil _ with
      | .ok t => (pure t : PureM Expr) | .error err => throw err).run pc).run ps = _
    rw [hT]
    rfl
  simp only [runPure_bind, runPure_liftM, runPure_read', hbind, hI]
  simp only [withApp_casesE]
  rw [withAppEtaToMinArity.go.eq_def]
  rfl

theorem visitConstApp_cases (h : NatCasesDecls pc.decls) (d z s : Expr) (g : Nat) :
    (visitConstApp (m := PureM) (g + 2) (casesE d z s)).runPure st tc pc ps =
      (visitCases (m := PureM) (g + 1) natCI #[motN, d, z, s]).runPure st tc pc ps := by
  rw [visitConstApp, withApp_casesE]
  have h1 : (ReaderT.run (Backend.casesInfo? (m := PureM) ``Nat.casesOn) pc).run ps =
      .ok (some natCI, ps) := by
    show Except.ok (Erasure.casesInfo? pc.decls ``Nat.casesOn, ps) = _
    rw [casesInfo_nat h]
  simp only [runPure_bind, runPure_liftM, h1, hbind]
  rw [show natCI.arity = 4 from rfl]
  exact withAppEta_cases h d z s g (fun _ args => visitCases (g + 1) natCI args)

/-! ## The discriminant's sort -/

/-- The oracle infers `Nat` for every expression of `MExp`, in every context of bound variables. -/
theorem inferType_mexpΓ (hS : findConst decls ``Nat.succ = some (.ctorInfo Succ_ctor))
    (hZ : findConst decls ``Nat.zero = some (.ctorInfo Zero_ctor)) (e : MExp) (hax : e.OpsAx decls)
    (f : Nat) (ls : List Local) (Γ : List Expr) :
    Pure.inferType ⟨decls⟩ (f + 3) ls Γ e.toExpr = .ok (.const ``Nat List.nil) := by
  cases e with
  | lit k => simp [MExp.toExpr, Pure.inferType]; rfl
  | app1 n F a =>
    obtain ⟨⟨ci, hf, hl, ht, _⟩, _⟩ := hax
    simp [MExp.toExpr, Pure.inferType, hf, hl, ht, nat1Ty, Pure.instLevels, Pure.whnf,
      Expr.instantiate1']
    rfl
  | app2 n F a b =>
    obtain ⟨⟨ci, hf, hl, ht, _⟩, _, _⟩ := hax
    simp [MExp.toExpr, Pure.inferType, hf, hl, ht, nat2Ty, Pure.instLevels, Pure.whnf,
      Expr.instantiate1']
    rfl
  | succ a =>
    simp [MExp.toExpr, Pure.inferType, hS, Succ_ctor, sTy, tN]
    rfl
  | zero =>
    simp [MExp.toExpr, Pure.inferType, hZ, Zero_ctor, tN]
    rfl

theorem inferType_mexp (hS : findConst decls ``Nat.succ = some (.ctorInfo Succ_ctor))
    (hZ : findConst decls ``Nat.zero = some (.ctorInfo Zero_ctor)) (e : MExp) (hax : e.OpsAx decls)
    (f : Nat) (ls : List Local) :
    Pure.inferType ⟨decls⟩ (f + 3) ls List.nil e.toExpr = .ok (.const ``Nat List.nil) :=
  inferType_mexpΓ hS hZ e hax f ls List.nil

theorem typeLevel_mexp (hD : OracleDecls decls) (hS : findConst decls ``Nat.succ = some (.ctorInfo Succ_ctor))
    (hZ : findConst decls ``Nat.zero = some (.ctorInfo Zero_ctor)) (e : MExp) (hax : e.OpsAx decls)
    (f : Nat) (ls : List Local) :
    Pure.typeLevel ⟨decls⟩ (f + 3) ls e.toExpr = .ok (.succ .zero) := by
  obtain ⟨_, hS'⟩ := natSort hD f ls
  have hT := inferType_mexp hS hZ e hax f ls
  simp only [Pure.typeLevel, hT, hbind, hS']
  rfl

/-! ## `visitCases` -/

/-- The alternatives `visitCases` collects. -/
def altsCA (z s : Expr) : AssocMap Name (Nat × Expr) :=
  ((∅ : AssocMap Name (Nat × Expr)).insert ``Nat.zero (0, z)).insert ``Nat.succ (1, s)

theorem visitCases_nat (h : NatCasesDecls pc.decls) (hD : OracleDecls pc.decls) (d : MExp)
    (hax : d.OpsAx pc.decls) (z s : Expr) (g : Nat) {dl : LBTerm} {st₁ : ErasureState}
    (hd : (visitExpr (m := PureM) g d.toExpr).runPure st tc pc ps = .ok ((dl, st₁), ps)) :
    (visitCases (m := PureM) (g + 1) natCI #[motN, d.toExpr, z, s]).runPure st tc pc ps =
      (visitCasesOn (m := PureM) g Nat_ind (altsCA z s) ∅ none dl).runPure st₁ tc pc ps := by
  have hL : Pure.typeLevel ⟨pc.decls⟩ oracleFuel tc.locals d.toExpr = .ok (.succ .zero) := by
    rw [oracleFuel_eq]; exact typeLevel_mexp hD h.succ h.zero d hax _ _
  have hTL : (liftM (Backend.typeLevel (m := PureM) tc.lctx tc.locals d.toExpr) :
      EraseT PureM Level).runPure st tc pc ps = .ok ((.succ .zero, st), ps) := by
    show ((match Pure.typeLevel ⟨pc.decls⟩ oracleFuel tc.locals d.toExpr with
      | .ok u => (pure u : PureM Level) | .error err => throw err).run pc).run ps >>= _ = _
    rw [hL]; rfl
  rw [visitCases]
  simp [getOrFail, getConst, Backend.findConst?, PureM.findConst?, natCI, h.nat, h.cases,
    Nat_casesOn, Nat_ind, runPure_bind, runPure_read', hbind, readRun, runPure_pure', hTL, hd,
    runPure_readPC, List.range', List.forIn_cons, List.forIn_nil, Std.toStream, Std.Stream.next?,
    runPure_map', altsCA, Level.isNeverZero, InductiveVal.numCtors]

/-! ## `visitCasesOn` under `nat := .machine` -/

/-- The fresh free variable of the pure backend. -/
def fvN (ps : PureState) : FVarId := ⟨.num `_pure ps.next⟩

/-- The traversal context under the local `n : Nat`. -/
def tcN (tc : TravCtx) (x : FVarId) : TravCtx :=
  { tc with lctx := tc.lctx.mkLocalDecl x `n (.const ``Nat List.nil) .default,
            locals := ⟨x, `n, .const ``Nat List.nil, none⟩ :: tc.locals }

theorem withLocalDecl_n {α : Type} (k : FVarId → EraseT PureM α) :
    (withLocalDecl (m := PureM) `n (.const ``Nat List.nil) .default k).runPure st tc pc ps =
      (k (fvN ps)).runPure st (tcN tc (fvN ps)) pc ⟨ps.next + 1⟩ := rfl

theorem mkAlt_nil (b : LBTerm) :
    (mkAlt (m := PureM) List.nil b).runPure st tc pc ps = .ok ((((List.nil : List BinderName), b), st), ps) := rfl

theorem mkLetIn_n (dl b : LBTerm) :
    (mkLetIn (m := PureM) (fvN ps) dl b).runPure st (tcN tc (fvN ps)) pc ps' =
      .ok ((.letIn (.named "n") dl (abstract (fvN ps) b), st), ps') := by
  have hq : (fvN ps == fvN ps) = true := by
    show (Name.num `_pure ps.next == Name.num `_pure ps.next) = true
    exact beq_self_eq_true _
  simp only [mkLetIn, fvar_to_name, runPure_bind, runPure_read', hbind, tcN, getOrFail]
  have hb : binderNameOf `n = .named "n" := by krfl
  simp [List.find?, runPure_pure', hq]
  simp only [hbind, hb]

theorem visitCasesOn_nat {BI : InductiveVal} {z s : Expr} (hcfg : tc.config.nat = .machine)
    (hB : findConst pc.decls ``Bool = some (.inductInfo BI)) (g : Nat) (dl : LBTerm)
    {zl gl cl : LBTerm} {RB : InductiveId × InductiveArgMasks} {st₂ st₃ st₄ st₅ : ErasureState}
    (hz : (visitExpr (m := PureM) g z).runPure st tc pc ps = .ok ((zl, st₂), ps))
    (hreg : (register_inductive (m := PureM) BI).runPure st₂ tc pc ps = .ok ((RB, st₃), ps))
    {ps₄ ps₅ : PureState}
    (hg : (visitExpr (m := PureM) g (.app s (mkAppN (.const ``Nat.sub List.nil)
      #[.fvar (fvN ps), .lit (.natVal 1)]))).runPure st₃ (tcN tc (fvN ps)) pc ⟨ps.next + 1⟩ =
        .ok ((gl, st₄), ps₄))
    (hc : (visitExpr (m := PureM) g (mkAppN (.const ``Nat.beq List.nil)
      #[.fvar (fvN ps), .lit (.natVal 0)])).runPure st₄ (tcN tc (fvN ps)) pc ps₄ =
        .ok ((cl, st₅), ps₅)) :
    (visitCasesOn (m := PureM) (g + 1) Nat_ind (altsCA z s) ∅ none dl).runPure st tc pc ps =
      .ok ((.letIn (.named "n") dl (abstract (fvN ps)
        (.case (RB.1, 0) cl ([(List.nil, gl), (List.nil, zl)]))), st₅), ps₅) := by
  rw [visitCasesOn]
  simp [getOrFail, getConst, Backend.findConst?, PureM.findConst?, hB, runPure_bind,
    runPure_read', hbind, readRun, runPure_pure', runPure_readPC, altsCA, hcfg, hz, hreg, Nat_ind,
    Erasure.AssocMap.getElem?_insert, ConstantInfo.inductiveVal!, withLocalDecl_n, hg, hc, mkAlt_nil,
    mkLetIn_n]

/-! ## The registration of `Bool` -/

open EraseProof.Test.NVF (Boolf_ctor Boolt_ctor)

/-- `Bool`, `Bool.false`, `Bool.true` declared as Lean declares them, not `@[extern]`. -/
structure BoolCtorDecls (pc : PureCtx) : Prop where
  bool : findConst pc.decls ``Bool = some (.inductInfo NonVacuity.Bool_ind)
  ff : findConst pc.decls ``Bool.false = some (.ctorInfo Boolf_ctor)
  tt : findConst pc.decls ``Bool.true = some (.ctorInfo Boolt_ctor)
  extF : pc.view.isExtern ``Bool.false = false
  extT : pc.view.isExtern ``Bool.true = false

theorem register_bool_fresh (hBo : BoolCtorDecls pc) (hnone : st.inductives[``Bool]? = none) :
    ∃ st', (register_inductive (m := PureM) NonVacuity.Bool_ind).runPure st tc pc ps =
      .ok ((RB0, st'), ps) ∧ st'.constants = st.constants ∧ st'.inductives[``Bool]? = some RB0 ∧
      st'.inductives[``Nat]? = st.inductives[``Nat]? ∧
      st'.gdecls = (BB, .inductiveDecl mibBool) :: st.gdecls := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hBo
  have hP : ∀ st ps, (liftM (Backend.isPropFormerType (m := PureM) (.sort (.succ .zero))) :
      EraseT PureM Bool).runPure st tc pc ps = .ok ((false, st), ps) := by
    intro st ps
    rw [runPure_isPropFormer, isPropFormer_sort1]
  simp [register_inductive, getConst, Backend.findConst?, PureM.findConst?, h1, h2, h3, h4, h5,
    Backend.isExtern, NonVacuity.Bool_ind, runPure_bind, runPure_liftM, runPure_read', hbind,
    runPure_get', runPure_pure', runPure_modify', List.mapM_cons, Boolf_ctor, Boolt_ctor, readRun, hnone]
  by_cases hr : tc.config.remove_irrel_constr_args = true <;>
    simp [hr, runPure_bind, runPure_read', runPure_argMask, runPure_pure', hbind, hP, getOrFail,
      runPure_map', RB0, BB, boolInd, Erasure.AssocMap.getElem?_insert]
  all_goals rfl

theorem register_bool_known (hk : st.inductives[``Bool]? = some RB0) :
    (register_inductive (m := PureM) NonVacuity.Bool_ind).runPure st tc pc ps = .ok ((RB0, st), ps) := by
  simp [register_inductive, runPure_bind, runPure_get', hbind, NonVacuity.Bool_ind, hk, runPure_pure']

/-- `register_inductive Bool` keeps the invariant. -/
theorem register_bool_inv (hBo : BoolCtorDecls pc) (H : NatInv st) :
    ∃ st', (register_inductive (m := PureM) NonVacuity.Bool_ind).runPure st tc pc ps =
      .ok ((RB0, st'), ps) ∧ NatInv st' ∧ MonoP st st' ∧ BoolIn st' := by
  rcases H.bind with h | ⟨h, hl⟩
  · obtain ⟨st', hr, hc, hi, hn, hg⟩ := register_bool_fresh (tc := tc) (ps := ps) hBo h
    have hL : lookupInd st'.gdecls boolInd = some (mibBool, boolBody) := by
      rw [hg]
      unfold lookupInd
      rw [List.find?_cons]
      rfl
    refine ⟨st', hr, ⟨⟨fun n kn hk => ?_⟩, fun n kn hk => ?_, hn ▸ H.ind, .inr ⟨hi, hL⟩⟩,
      ⟨fun n kn hk => ?_, fun _ => hL⟩, hL⟩
    · rw [hc] at hk
      obtain ⟨h1, h2⟩ := H.ax.reg n kn hk
      refine ⟨h1, ?_⟩
      rw [hg, lookupConst_cons_ne _ _ _ _ (H.blk n kn hk).2.1]
      exact h2
    · rw [hc] at hk; exact H.blk n kn hk
    · rw [hc]; exact hk
  · exact ⟨st, register_bool_known h, H, MonoP.refl st, hl⟩

/-! ## The successor arm: a β-redex under the local `n` -/

/-- `fun m : Nat => B`. -/
def lamM (B : Expr) : Expr := .lam `m tN B .default

theorem isErasable_lamApp (hD : OracleDecls decls) (hS : findConst decls ``Nat.succ = some (.ctorInfo Succ_ctor))
    (hZ : findConst decls ``Nat.zero = some (.ctorInfo Zero_ctor)) (B : MExp) (hax : B.OpsAx decls)
    (A : Expr) (f : Nat) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ (f + 8) ls (.app (lamM B.toExpr) A) = .ok false := by
  obtain ⟨hA, hS'⟩ := natSort hD (f + 5) ls
  have hB := inferType_mexpΓ hS hZ B hax (f + 3) ls (List.cons tN List.nil)
  have hT : Pure.inferType ⟨decls⟩ (f + 8) ls List.nil (.app (lamM B.toExpr) A) =
      .ok (.const ``Nat List.nil) := by
    simp only [Pure.inferType, lamM]
    rw [show f + 3 + 3 = f + 6 from rfl] at hB
    simp only [hB, hbind]
    rfl
  have hA8 : Pure.isArity ⟨decls⟩ (f + 8) ls (.const ``Nat List.nil) = .ok false := hA
  have hS8 : Pure.inferType ⟨decls⟩ (f + 8) ls List.nil (.const ``Nat List.nil) =
      .ok (.sort (.succ .zero)) := hS'
  simp only [Pure.isErasable, Erasure.spine, hT, hbind, hA8, hS8]
  rfl

theorem isErasable_lam (hD : OracleDecls decls) (hS : findConst decls ``Nat.succ = some (.ctorInfo Succ_ctor))
    (hZ : findConst decls ``Nat.zero = some (.ctorInfo Zero_ctor)) (B : MExp) (hax : B.OpsAx decls)
    (f : Nat) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ (f + 8) ls (lamM B.toExpr) = .ok false := by
  obtain ⟨hA, hS'⟩ := natSort hD (f + 4) ls
  have hB := inferType_mexpΓ hS hZ B hax (f + 4) ls (List.cons tN List.nil)
  obtain ⟨iv, hN, hlp, hty⟩ := hD.nat
  have hT : Pure.inferType ⟨decls⟩ (f + 8) ls List.nil (lamM B.toExpr) =
      .ok (.forallE `m tN (.const ``Nat List.nil) .default) := by
    simp only [Pure.inferType, lamM]
    rw [show f + 4 + 3 = f + 7 from rfl] at hB
    simp only [hB, hbind]
    rfl
  have hS2 : Pure.inferType ⟨decls⟩ (f + 8) ls List.nil (.forallE `m tN (.const ``Nat List.nil) .default) =
      .ok (.sort (.imax (.succ .zero) (.succ .zero))) := by
    have hlp' : (ConstantInfo.inductInfo iv).levelParams = [] := hlp
    have hty' : (ConstantInfo.inductInfo iv).type = .sort (.succ .zero) := hty
    simp [Pure.inferType, tN, hN, hlp', hty', Pure.instLevels, Pure.instLevel, Pure.whnf]
    rfl
  have hA' : Pure.isArity ⟨decls⟩ (f + 8) ls (.forallE `m tN (.const ``Nat List.nil) .default) = .ok false := by
    simp [Pure.isArity, Pure.whnf, tN, hN]
    rfl
  have hsp : Erasure.spine (lamM B.toExpr) = (lamM B.toExpr, List.nil) := rfl
  simp only [Pure.isErasable, hsp, hT, hbind, hA', hS2]
  rfl

theorem isErasable_fvar (hD : OracleDecls decls) {x : FVarId} {ls : List Local}
    (hx : Pure.findLocal ls x = some ({ fvarId := x, userName := `n, type := tN, value? := none } : Local))
    (f : Nat) :
    Pure.isErasable ⟨decls⟩ (f + 3) ls (.fvar x) = .ok false := by
  obtain ⟨hA, hS'⟩ := natSort hD f ls
  have hT : Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.fvar x) = .ok (.const ``Nat List.nil) := by
    simp only [Pure.inferType, hx]
    rfl
  simp only [Pure.isErasable, Erasure.spine, hT, hbind, hA, hS']
  rfl

/-- The expressions of `MExp` have no loose bound variable. -/
theorem MExp.instantiate1'_toExpr (a : Expr) : ∀ (e : MExp) (k : Nat), e.toExpr.instantiate1' a k = e.toExpr
  | .lit _, _ => rfl
  | .app1 _ _ e, k => by
    simp only [MExp.toExpr, Expr.instantiate1']
    rw [MExp.instantiate1'_toExpr a e k]
  | .app2 _ _ e₁ e₂, k => by
    simp only [MExp.toExpr, Expr.instantiate1']
    rw [MExp.instantiate1'_toExpr a e₁ k, MExp.instantiate1'_toExpr a e₂ k]
  | .succ e, k => by
    simp only [MExp.toExpr, Expr.instantiate1']
    rw [MExp.instantiate1'_toExpr a e k]
  | .zero, _ => rfl

/-- The terms of `NExp` have no free variable. -/
theorem NExp.toBvar_toLB (x : FVarId) : ∀ (e : NExp) (k : Nat), toBvar x k e.toLB = e.toLB
  | .lit _, _ => by simp only [NExp.toLB, primN, toBvar]
  | .app1 _ _ e, k => by
    simp only [NExp.toLB, toBvar]
    rw [NExp.toBvar_toLB x e k]
  | .app2 _ _ e₁ e₂, k => by
    simp only [NExp.toLB, AsmNat.app2, toBvar]
    rw [NExp.toBvar_toLB x e₁ k, NExp.toBvar_toLB x e₂ k]

/-! ## Runs under the local -/

/-- The local `x : Nat` named `nm`. -/
def locN (x : FVarId) (nm : Name) : Local := { fvarId := x, userName := nm, type := tN, value? := none }

/-- The traversal context under a local `x : Nat` named `nm`. -/
def tcL (tc : TravCtx) (x : FVarId) (nm : Name) : TravCtx :=
  { tc with lctx := tc.lctx.mkLocalDecl x nm tN .default, locals := locN x nm :: tc.locals }

theorem tcN_eq (tc : TravCtx) (x : FVarId) : tcN tc x = tcL tc x `n := rfl

theorem withLocalDecl_gen {α : Type} (nm : Name) (k : FVarId → EraseT PureM α) :
    (withLocalDecl (m := PureM) nm tN .default k).runPure st tc pc ps =
      (k (fvN ps)).runPure st (tcL tc (fvN ps) nm) pc ⟨ps.next + 1⟩ := rfl

theorem findLocal_tcL (tc : TravCtx) (x : FVarId) (nm : Name) :
    Pure.findLocal (tcL tc x nm).locals x = some (locN x nm) := by
  have hq : (x == x) = true := by
    rcases x with ⟨n⟩
    show (n == n) = true
    exact beq_self_eq_true _
  simp [Pure.findLocal, tcL, locN, List.find?, hq]

theorem visitExpr_fvar {x : FVarId}
    (he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.fvar x) = .ok false) (g : Nat) :
    (visitExpr (m := PureM) (g + 1) (.fvar x)).runPure st tc pc ps = .ok ((.fvar x, st), ps) := by
  rw [visitExpr]
  rw [runPure_read_bind, runPure_read_bind, runPure_bind, runPure_liftM, isErasable_run, he]
  rfl

/-- A literal of the machine range erases to `primN k` and leaves the state unchanged. -/
theorem run_litK (hD : OracleDecls pc.decls) (hcfg : tc.config.nat = .machine) {k : Nat}
    (hk : k ≤ machineMaxLiteral) (g : Nat) :
    (visitExpr (m := PureM) (g + 3) (.lit (.natVal k))).runPure st tc pc ps = .ok ((primN k, st), ps) := by
  have h1 : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.lit (.natVal k)) = .ok false := by
    rw [oracleFuel_eq]
    exact isErasable_nexp hD (.lit k) trivial _ _
  rw [show g + 3 = (g + 2) + 1 from rfl, visitExpr_lit_step h1, visitLiteral_machine_le hcfg hk,
    enc_small hk]

/-- `op (fvar x) k` with `op` a binary operation emitted as an axiom, under a context where
`x : Nat`. -/
theorem run_opFvar (hD : OracleDecls pc.decls)
    (hcfg : tc.config.nat = .machine) (hfix : tc.fixvars = none)
    {op : Name} (hE : OpEmit pc tc.config op) (hinl : pc.view.inlineAttr? op = none)
    (hk : KFresh (toKername op)) {x : FVarId} (hx : Pure.findLocal tc.locals x = some (locN x `n))
    {k : Nat} (hkm : k ≤ machineMaxLiteral)
    (he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals
      (.app (.app (.const op List.nil) (.fvar x)) (.lit (.natVal k))) = .ok false)
    (g : Nat) (H : NatInv st) :
    ∃ st', (visitExpr (m := PureM) (g + 7)
        (mkAppN (.const op List.nil) #[.fvar x, .lit (.natVal k)])).runPure st tc pc ps =
      .ok ((AsmNat.app2 op (.fvar x) (primN k), st'), ps) ∧ NatInv st' ∧ MonoP st st' ∧
      (st'.constants[op]?).isSome := by
  obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run' (ps := ps) hE hinl hk hfix H g
  have hfv : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.fvar x) = .ok false := by
    rw [oracleFuel_eq]; exact isErasable_fvar hD hx _
  refine ⟨st₁, ?_, H1, m1, r1⟩
  have hfa : (visitExpr (m := PureM) (g + 3) (.fvar x)).runPure st₁ tc pc ps = .ok ((.fvar x, st₁), ps) :=
    visitExpr_fvar hfv (g + 2)
  rw [show mkAppN (.const op List.nil) #[.fvar x, .lit (.natVal k)] =
      Expr.app (.app (.const op List.nil) (.fvar x)) (.lit (.natVal k)) from rfl,
    visitExpr_app_step he, visitApp_app2, visitConstApp_op2 hE, runPure_bind, h1, hbind,
    visitAppArgs_two, hfa, hbind, run_litK hD hcfg hkm g, hbind]
  rfl

theorem mkLambda_m (b : LBTerm) (ps' : PureState) :
    (Erasure.mkLambda (m := PureM) (fvN ps) b).runPure st (tcL tc (fvN ps) `m) pc ps' =
      .ok ((.lambda (.named "m") (abstract (fvN ps) b), st), ps') := by
  have hq : (fvN ps == fvN ps) = true := by
    show (Name.num `_pure ps.next == Name.num `_pure ps.next) = true
    exact beq_self_eq_true _
  have hb : binderNameOf `m = .named "m" := by krfl
  simp only [Erasure.mkLambda, fvar_to_name, runPure_bind, runPure_read', hbind, tcL, getOrFail, locN]
  simp [List.find?, runPure_pure', hq]
  simp only [hbind, hb]

/-- **The λ of the successor arm**: `fun m => B` erases to `λ m. B'`. -/
theorem run_lam (hD : OracleDecls pc.decls) (hN : NatCtorDecls pc)
    (hcfg : tc.config.nat = .machine) (hfix : tc.fixvars = none)
    (hAdd : OpEmit pc tc.config ``Nat.add ∧ pc.view.inlineAttr? ``Nat.add = none)
    (B : MExp) (hl : B.toN.Lits) (hax : B.OpsAx pc.decls) (hem : B.Emit pc tc.config)
    (g : Nat) (hg : B.need ≤ g + 1) (H : NatInv st) :
    ∃ st', (visitExpr (m := PureM) (g + 3) (lamM B.toExpr)).runPure st tc pc ps =
      .ok ((.lambda (.named "m") B.toN.toLB, st'), ⟨ps.next + 1⟩) ∧ NatInv st' ∧ MonoP st st' ∧
        B.toN.Reg st' := by
  have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (lamM B.toExpr) = .ok false := by
    rw [oracleFuel_eq8]; exact isErasable_lam hD hN.succ hN.zero B hax _ _
  obtain ⟨st', h1, H', m', r'⟩ := run_mexp (ps := ⟨ps.next + 1⟩) (tc := tcL tc (fvN ps) `m) hD hN hcfg hfix
    hAdd B hl hax hem (g + 1) hg st H
  refine ⟨st', ?_, H', m', r'⟩
  have hinst : Backend.instantiate1 (m := PureM) B.toExpr (.fvar (fvN ps)) = B.toExpr :=
    MExp.instantiate1'_toExpr _ B 0
  have hstep : ∀ G, (visitExpr (m := PureM) (G + 1) (lamM B.toExpr)).runPure st tc pc ps =
      (visitLambda (m := PureM) G (lamM B.toExpr)).runPure st tc pc ps := by
    intro G
    unfold lamM at he ⊢
    rw [visitExpr]
    rw [runPure_read_bind, runPure_read_bind, runPure_bind, runPure_liftM, isErasable_run, he]
    rfl
  have hlam : ∀ G, (visitLambda (m := PureM) (G + 1) (lamM B.toExpr)).runPure st tc pc ps =
      (lambdaMonocular (m := PureM) (lamM B.toExpr) (fun fvarid body => do
        Erasure.mkLambda fvarid (← visitExpr G body))).runPure st tc pc ps := by
    intro G
    unfold lamM
    rw [visitLambda]
  rw [hstep (g + 2), hlam (g + 1)]
  simp only [lambdaMonocular, lamM]
  rw [withLocalDecl_gen]
  simp only [hinst, runPure_bind, h1, hbind, mkLambda_m, NExp.toBvar_toLB, abstract]

theorem visitApp_lam (B A : Expr) (G : Nat) :
    (visitApp (m := PureM) (G + 1) (.app (lamM B) A)).runPure st tc pc ps =
      ((visitExpr (m := PureM) G (lamM B)) >>= fun f =>
        visitAppArgs (m := PureM) G f #[A]).runPure st tc pc ps := by
  rw [visitApp]
  rfl

/-- **The successor arm** `(fun m => B) (Nat.sub n 1)` under the local `n`. -/
theorem run_gtz (hD : OracleDecls pc.decls) (hN : NatCtorDecls pc)
    (hcfg : tc.config.nat = .machine) (hfix : tc.fixvars = none)
    (hAdd : OpEmit pc tc.config ``Nat.add ∧ pc.view.inlineAttr? ``Nat.add = none)
    (hSub : OpEmit pc tc.config ``Nat.sub ∧ pc.view.inlineAttr? ``Nat.sub = none)
    (hSubT : OpTy pc.decls ``Nat.sub nat2Ty)
    {x : FVarId} (hx : Pure.findLocal tc.locals x = some (locN x `n))
    (B : MExp) (hl : B.toN.Lits) (hax : B.OpsAx pc.decls) (hem : B.Emit pc tc.config)
    (g : Nat) (hg : B.need ≤ g + 6) (H : NatInv st) :
    ∃ st', (visitExpr (m := PureM) (g + 10) (.app (lamM B.toExpr)
        (mkAppN (.const ``Nat.sub List.nil) #[.fvar x, .lit (.natVal 1)]))).runPure st tc pc ps =
      .ok ((.app (.lambda (.named "m") B.toN.toLB) (AsmNat.app2 ``Nat.sub (.fvar x) (primN 1)), st'),
        ⟨ps.next + 1⟩) ∧ NatInv st' ∧ MonoP st st' ∧ B.toN.Reg st' ∧
        (st'.constants[``Nat.sub]?).isSome := by
  have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.app (lamM B.toExpr)
      (mkAppN (.const ``Nat.sub List.nil) #[.fvar x, .lit (.natVal 1)])) = .ok false := by
    rw [oracleFuel_eq8]; exact isErasable_lamApp hD hN.succ hN.zero B hax _ _ _
  obtain ⟨st₁, h1, H1, m1, r1⟩ := run_lam (ps := ps) hD hN hcfg hfix hAdd B hl hax hem (g + 5) hg H
  have heS : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals
      (.app (.app (.const ``Nat.sub List.nil) (.fvar x)) (.lit (.natVal 1))) = .ok false := by
    rw [oracleFuel_eq]; exact isErasable_app2 hD hSubT _ _ _ _
  obtain ⟨st₂, h2, H2, m2, r2⟩ := run_opFvar (ps := ⟨ps.next + 1⟩) hD hcfg hfix hSub.1 hSub.2 ⟨rfl, rfl, rfl⟩
    hx (show 1 ≤ machineMaxLiteral by decide) heS g H1
  refine ⟨st₂, ?_, H2, m1.trans m2, NExp.Reg.mono m2.mono r1, r2⟩
  rw [show g + 10 = (g + 9) + 1 from rfl, visitExpr_app_step he, show g + 9 = (g + 8) + 1 from rfl,
    visitApp_lam, runPure_bind, show g + 8 = g + 5 + 3 from rfl, h1, hbind,
    show g + 5 + 3 = (g + 7) + 1 from rfl, visitAppArgs_one, h2, hbind]
  rfl

/-! ## The run on `Nat.casesOn` -/

/-- What the eraser emits for `Nat.casesOn (motive := fun _ => Nat) d z (fun m => B)` under
`nat := .machine`: `let n := d in case (Nat.beq n 0) of [false ↦ (λ m. B) (Nat.sub n 1), true ↦ z]`. -/
def casesT' (dl zl bl : LBTerm) : LBTerm :=
  .letIn (.named "n") dl
    (.case (boolInd, 0) (AsmNat.app2 ``Nat.beq (.bvar 0) (primN 0))
      ([(List.nil, .app (.lambda (.named "m") bl) (AsmNat.app2 ``Nat.sub (.bvar 0) (primN 1))),
        (List.nil, zl)]))

theorem abstract_cases (x : FVarId) (d z B : NExp) :
    LBTerm.letIn (.named "n") d.toLB (abstract x
      (.case (boolInd, 0) (AsmNat.app2 ``Nat.beq (.fvar x) (primN 0))
        ([(List.nil, .app (.lambda (.named "m") B.toLB) (AsmNat.app2 ``Nat.sub (.fvar x) (primN 1))),
          (List.nil, z.toLB)]))) = casesT' d.toLB z.toLB B.toLB := by
  have hq : (x == x) = true := by
    rcases x with ⟨n⟩
    show (n == n) = true
    exact beq_self_eq_true _
  simp [abstract, toBvar, toBvarAlts, AsmNat.app2, primN, hq, NExp.toBvar_toLB, casesT']

theorem visitApp_casesE (d z s : Expr) (G : Nat) :
    (visitApp (m := PureM) (G + 1) (casesE d z s)).runPure st tc pc ps =
      (visitConstApp (m := PureM) G (casesE d z s)).runPure st tc pc ps := by
  rw [visitApp]
  rfl

theorem boolDecl_of (hBo : BoolCtorDecls pc) : BoolDecl pc.decls :=
  ⟨NonVacuity.Bool_ind, hBo.bool, rfl, rfl⟩

/-- **The run of the traversal on `Nat.casesOn`** with the motive `fun _ => Nat`, a discriminant
`d`, a zero arm `z` and a successor arm `fun m => B` in `MExp` (`B` not using `m`). -/
theorem run_cases (hD : OracleDecls pc.decls) (hN : NatCtorDecls pc) (hC : NatCasesDecls pc.decls)
    (hBo : BoolCtorDecls pc) (hcfg : tc.config.nat = .machine) (hfix : tc.fixvars = none)
    (hAdd : OpEmit pc tc.config ``Nat.add ∧ pc.view.inlineAttr? ``Nat.add = none)
    (hSub : OpEmit pc tc.config ``Nat.sub ∧ pc.view.inlineAttr? ``Nat.sub = none)
    (hSubT : OpTy pc.decls ``Nat.sub nat2Ty)
    (hBeq : OpEmit pc tc.config ``Nat.beq ∧ pc.view.inlineAttr? ``Nat.beq = none)
    (hBeqT : OpTy pc.decls ``Nat.beq cmpTy)
    (d z B : MExp) (hl : d.toN.Lits ∧ z.toN.Lits ∧ B.toN.Lits)
    (hax : d.OpsAx pc.decls ∧ z.OpsAx pc.decls ∧ B.OpsAx pc.decls)
    (hem : d.Emit pc tc.config ∧ z.Emit pc tc.config ∧ B.Emit pc tc.config)
    (g : Nat) (hg : d.need ≤ g + 11 ∧ z.need ≤ g + 10 ∧ B.need ≤ g + 6) (H : NatInv st) :
    ∃ st' ps', (visitExpr (m := PureM) (g + 15) (casesE d.toExpr z.toExpr (lamM B.toExpr))).runPure
        st tc pc ps = .ok ((casesT' d.toN.toLB z.toN.toLB B.toN.toLB, st'), ps') ∧ NatInv st' ∧
      d.toN.Reg st' ∧ z.toN.Reg st' ∧ B.toN.Reg st' ∧ (st'.constants[``Nat.sub]?).isSome ∧
      (st'.constants[``Nat.beq]?).isSome ∧ BoolIn st' := by
  have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals
      (casesE d.toExpr z.toExpr (lamM B.toExpr)) = .ok false := by
    rw [oracleFuel_eq8]; exact isErasable_casesE hC _ _ _ _ _
  obtain ⟨st₁, h1, H1, m1, r1⟩ := run_mexp (ps := ps) hD hN hcfg hfix hAdd d hl.1 hax.1 hem.1
    (g + 11) hg.1 st H
  obtain ⟨st₂, h2, H2, m2, r2⟩ := run_mexp (ps := ps) hD hN hcfg hfix hAdd z hl.2.1 hax.2.1 hem.2.1
    (g + 10) hg.2.1 st₁ H1
  obtain ⟨st₃, h3, H3, m3, b3⟩ := register_bool_inv (tc := tc) (ps := ps) hBo H2
  have hx : Pure.findLocal (tcN tc (fvN ps)).locals (fvN ps) = some (locN (fvN ps) `n) :=
    findLocal_tcL tc (fvN ps) `n
  obtain ⟨st₄, h4, H4, m4, r4, s4⟩ := run_gtz (ps := ⟨ps.next + 1⟩) (tc := tcN tc (fvN ps)) hD hN hcfg
    hfix hAdd hSub hSubT hx B hl.2.2 hax.2.2 hem.2.2 g hg.2.2 H3
  have heB : Pure.isErasable ⟨pc.decls⟩ oracleFuel (tcN tc (fvN ps)).locals
      (.app (.app (.const ``Nat.beq List.nil) (.fvar (fvN ps))) (.lit (.natVal 0))) = .ok false := by
    rw [oracleFuel_eq]; exact isErasable_cmpA (boolDecl_of hBo) hBeqT _ _ _ _
  obtain ⟨st₅, h5, H5, m5, r5⟩ := run_opFvar (ps := ⟨ps.next + 1 + 1⟩) (tc := tcN tc (fvN ps)) hD hcfg
    hfix hBeq.1 hBeq.2 ⟨rfl, rfl, rfl⟩ hx (show 0 ≤ machineMaxLiteral from Nat.zero_le _) heB (g + 3) H4
  have hz := visitCasesOn_nat (st := st₁) (tc := tc) (pc := pc) (ps := ps) (z := z.toExpr)
    (s := lamM B.toExpr) hcfg hBo.bool (g + 10) d.toN.toLB h2 h3 h4 h5
  refine ⟨st₅, ⟨ps.next + 1 + 1⟩, ?_, H5, ?_, ?_, ?_, ?_, r5, m5.bool (m4.bool b3)⟩
  · have hstep : (visitExpr (m := PureM) (g + 14 + 1) (casesE d.toExpr z.toExpr (lamM B.toExpr))).runPure
        st tc pc ps = (visitApp (m := PureM) (g + 14) (casesE d.toExpr z.toExpr (lamM B.toExpr))).runPure
        st tc pc ps := visitExpr_app_step he
    rw [show g + 15 = (g + 14) + 1 from rfl, hstep, show g + 14 = (g + 13) + 1 from rfl,
      visitApp_casesE, show g + 13 = (g + 11) + 2 from rfl, visitConstApp_cases hC,
      show g + 11 + 1 = (g + 11) + 1 from rfl, visitCases_nat hC hD d hax.1 _ _ (g + 11) h1,
      show g + 11 = (g + 10) + 1 from rfl, hz, ← abstract_cases]
    rfl
  · exact NExp.Reg.mono (((m2.trans m3).trans m4).trans m5).mono r1
  · exact NExp.Reg.mono ((m3.trans m4).trans m5).mono r2
  · exact NExp.Reg.mono m5.mono r4
  · obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp s4
    rw [m5.mono _ kn hk]; rfl

/-! ## Evaluation of the emitted `case` -/

theorem NExp.csubst_toLB (t : LBTerm) : ∀ (e : NExp) (k : Nat), csubst t k e.toLB = e.toLB
  | .lit _, _ => by simp only [NExp.toLB, primN, csubst]
  | .app1 _ _ e, k => by
    simp only [NExp.toLB, csubst]
    rw [NExp.csubst_toLB t e k]
  | .app2 _ _ e₁ e₂, k => by
    simp only [NExp.toLB, AsmNat.app2, csubst]
    rw [NExp.csubst_toLB t e₁ k, NExp.csubst_toLB t e₂ k]

theorem primN_enc (k : Nat) (hk : k ≤ machineMaxLiteral) : primN k = enc k := (enc_small hk).symm

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **Evaluation of the emitted `Nat.casesOn`**: `casesT'` evaluates to `enc` of
`Nat.casesOn d z (fun _ => B)`. -/
theorem casesT'_eval (hb : fl.with_constructor_as_block = false)
    (hL : lookupInd lenv boolInd = some (mibBool, boolBody))
    (hBeq : IsAx lenv ``Nat.beq) (hSub : IsAx lenv ``Nat.sub) (d z B : NExp)
    (hf : d.Frag ∧ z.Frag ∧ B.Frag) (ha : d.Axs lenv ∧ z.Axs lenv ∧ B.Axs lenv) :
    LBEvalD RNat fl lenv (casesT' d.toLB z.toLB B.toLB)
      (enc (Nat.casesOn (motive := fun _ => Nat) d.den z.den (fun _ => B.den))) := by
  have hd := d.eval hf.1 ha.1 (fl := fl)
  refine .zeta hd ?_
  simp only [casesT', csubst, csubstB, NExp.csubst_toLB, AsmNat.app2, primN, List.length_nil,
    Nat.add_zero, ↓reduceIte]
  have hp0 : LBTerm.prim ⟨.primInt, 0#63⟩ = enc 0 := rfl
  have hp1 : LBTerm.prim ⟨.primInt, 1#63⟩ = enc 1 := rfl
  have hdisc : LBEvalD RNat fl lenv
      (.app (.app (.const (toKername ``Nat.beq)) (enc d.den)) (.prim ⟨.primInt, 0#63⟩))
      (boolT (d.den == 0)) := by
    rw [hp0]
    exact LBEvalD.ax2 hBeq RNat_beq (enc_evalD _) (enc_evalD _) (opBeq_enc _ _)
  have hctor0 : ctorIsPropParsDecl lenv boolInd 0 = some (false, 0, ⟨"Bool.false", 0⟩) := by
    unfold ctorIsPropParsDecl lookupCtor
    rw [hL]
    rfl
  have hctor1 : ctorIsPropParsDecl lenv boolInd 1 = some (false, 0, ⟨"Bool.true", 0⟩) := by
    unfold ctorIsPropParsDecl lookupCtor
    rw [hL]
    rfl
  cases hdv : d.den with
  | zero =>
    have hdisc' : LBEvalD RNat fl lenv
        (.app (.app (.const (toKername ``Nat.beq)) (enc 0)) (.prim ⟨.primInt, 0#63⟩))
        (mkApps (.construct boolInd 1 List.nil) List.nil) := by
      have := hdisc; rw [hdv] at this; exact this
    refine .iota hb hdisc' hctor1 rfl rfl rfl ?_
    simp only [iotaRed, substl, List.drop, List.reverse_nil, List.foldl]
    exact z.eval hf.2.1 ha.2.1
  | succ m =>
    have hdisc' : LBEvalD RNat fl lenv
        (.app (.app (.const (toKername ``Nat.beq)) (enc (m + 1))) (.prim ⟨.primInt, 0#63⟩))
        (mkApps (.construct boolInd 0 List.nil) List.nil) := by
      have := hdisc; rw [hdv] at this; exact this
    refine .iota hb hdisc' hctor0 rfl rfl rfl ?_
    simp only [iotaRed, substl, List.drop, List.reverse_nil, List.foldl]
    show LBEvalD RNat fl lenv (.app (.lambda (.named "m") B.toLB)
      (.app (.app (.const (toKername ``Nat.sub)) (enc (m + 1))) (.prim ⟨.primInt, 1#63⟩))) _
    rw [hp1]
    refine .beta (.atom rfl) (LBEvalD.ax2 hSub RNat_sub (enc_evalD _) (enc_evalD _) (opSub_enc _ _)) ?_
    rw [NExp.csubst_toLB]
    exact B.eval hf.2.2 ha.2.2

/-! ## The pure eraser on `Nat.casesOn` -/

/-- The value of `Nat.casesOn (motive := fun _ => Nat) d z (fun _ => B)`. -/
def casesDen (d z b : Nat) : Nat := Nat.casesOn (motive := fun _ => Nat) d z (fun _ => b)

/-- **The pure eraser on `Nat.casesOn`** with the motive `fun _ => Nat`, a discriminant, a zero
arm and a successor arm `fun m => B` (`B` not using `m`) in `MExp`, under `nat := .machine`: it emits
`casesT'`, which evaluates under `LBEvalP RNat` to `enc` of the value and realises the value at
`anat` in `asmModelR ρ RNat` over the emitted environment. -/
theorem erasePure_cases_realises {view : EnvView} {cfg : ErasureConfig}
    (hD : OracleDecls decls) (hN : NatCtorDecls ⟨decls, view⟩) (hC : NatCasesDecls decls)
    (hBo : BoolCtorDecls ⟨decls, view⟩) (hcfg : cfg.nat = .machine)
    (hAdd : OpEmit ⟨decls, view⟩ cfg ``Nat.add ∧ view.inlineAttr? ``Nat.add = none)
    (hSub : OpEmit ⟨decls, view⟩ cfg ``Nat.sub ∧ view.inlineAttr? ``Nat.sub = none)
    (hSubT : OpTy decls ``Nat.sub nat2Ty)
    (hBeq : OpEmit ⟨decls, view⟩ cfg ``Nat.beq ∧ view.inlineAttr? ``Nat.beq = none)
    (hBeqT : OpTy decls ``Nat.beq cmpTy)
    (d z B : MExp) (hf : d.toN.Frag ∧ z.toN.Frag ∧ B.toN.Frag)
    (hax : d.OpsAx decls ∧ z.OpsAx decls ∧ B.OpsAx decls)
    (hem : d.Emit ⟨decls, view⟩ cfg ∧ z.Emit ⟨decls, view⟩ cfg ∧ B.Emit ⟨decls, view⟩ cfg)
    (hfuel : d.need + 4 ≤ travFuel ∧ z.need + 5 ≤ travFuel ∧ B.need + 9 ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls (casesE d.toExpr z.toExpr (lamM B.toExpr)) =
        .ok (.untyped lenv (some (casesT' d.toN.toLB z.toN.toLB B.toN.toLB)), inl) ∧
      (∀ fl, fl.with_constructor_as_block = false →
        LcnfProof.Sim.LBEvalP RNat fl lenv (casesT' d.toN.toLB z.toN.toLB B.toN.toLB)
          (enc (casesDen d.toN.den z.toN.den B.toN.den))) ∧
      ∀ ρ : NaturalModel.SetModel.Real.RParams, ρ.lenv = lenv →
        ρ.fl.with_constructor_as_block = false →
        CompR.{u} ρ RNat anat (natEl (casesDen d.toN.den z.toN.den B.toN.den))
          (casesT' d.toN.toLB z.toN.toLB B.toN.toLB) := by
  have h15 : 15 ≤ travFuel := by decide
  obtain ⟨g, hg⟩ : ∃ g, travFuel = g + 15 := ⟨travFuel - 15, by omega⟩
  obtain ⟨st', ps', hrun, H, rd, rz, rB, rs, rb, hbo⟩ := run_cases (pc := ⟨decls, view⟩)
    (tc := { «config» := cfg }) (ps := {}) (st := {}) hD hN hC hBo hcfg rfl hAdd hSub hSubT hBeq hBeqT d z B
    ⟨NExp.Frag.lits hf.1, NExp.Frag.lits hf.2.1, NExp.Frag.lits hf.2.2⟩ hax hem g
    ⟨by omega, by omega, by omega⟩ natInv_empty
  have hsub : IsAx st'.gdecls ``Nat.sub := by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp rs
    obtain ⟨rfl, hl⟩ := H.ax.reg _ kn hk
    exact hl
  have hbeq : IsAx st'.gdecls ``Nat.beq := by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp rb
    obtain ⟨rfl, hl⟩ := H.ax.reg _ kn hk
    exact hl
  have hev : ∀ fl : WcbvFlags, fl.with_constructor_as_block = false →
      LBEvalD RNat fl st'.gdecls (casesT' d.toN.toLB z.toN.toLB B.toN.toLB)
        (enc (casesDen d.toN.den z.toN.den B.toN.den)) := fun fl hb =>
    casesT'_eval hb hbo hbeq hsub d.toN z.toN B.toN hf
      ⟨NExp.Reg.axs H.ax rd, NExp.Reg.axs H.ax rz, NExp.Reg.axs H.ax rB⟩
  refine ⟨st'.gdecls, st'.inlinings, ?_, fun fl hb => (hev fl hb).toP, fun ρ hρ hb => ?_⟩
  · unfold erasePure
    rw [hg, hrun]
    rfl
  · have he := hev ρ.fl hb
    rw [← hρ] at he
    exact compR_of he (enc_evalD _) (enc_closed0 _) ((anat_rel _ _).mpr rfl)

/-! ## Non-vacuity: `Nat.casesOn (2 ^ 100 + 1) 7 (fun _ => 2 ^ 100 * 3)` -/

namespace NonVacuity

/-- `2 ^ 100 + 1`, `7`, `2 ^ 100 * 3`. -/
def cd1 : MExp := .app2 ``Nat.add Nat.add (.app2 ``Nat.pow Nat.pow (.lit 2) (.lit 100)) (.lit 1)
def cz1 : MExp := .lit 7
def cb1 : MExp := .app2 ``Nat.mul Nat.mul (.app2 ``Nat.pow Nat.pow (.lit 2) (.lit 100)) (.lit 3)

theorem cases1_den : casesDen cd1.toN.den cz1.toN.den cb1.toN.den = 2 ^ 100 * 3 := rfl

theorem cases1_realises : ∃ lenv inl,
    erasePure viewC cfgM DC (casesE cd1.toExpr cz1.toExpr (lamM cb1.toExpr)) =
        .ok (.untyped lenv (some (casesT' cd1.toN.toLB cz1.toN.toLB cb1.toN.toLB)), inl) ∧
      (∀ fl, fl.with_constructor_as_block = false →
        LcnfProof.Sim.LBEvalP RNat fl lenv (casesT' cd1.toN.toLB cz1.toN.toLB cb1.toN.toLB)
          (enc (2 ^ 100 * 3))) ∧
      ∀ ρ : NaturalModel.SetModel.Real.RParams, ρ.lenv = lenv →
        ρ.fl.with_constructor_as_block = false →
        CompR.{0} ρ RNat anat (natEl (2 ^ 100 * 3)) (casesT' cd1.toN.toLB cz1.toN.toLB cb1.toN.toLB) :=
  erasePure_cases_realises ⟨⟨EraseProof.Test.NVL.Nat_ind, rfl, rfl, rfl⟩⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨.inl ⟨_, rfl⟩, rfl⟩ ⟨.inl ⟨_, rfl⟩, rfl⟩
    (OpTy.ax rfl rfl rfl) ⟨.inl ⟨_, rfl⟩, rfl⟩ (OpTy.ax rfl rfl rfl) cd1 cz1 cb1
    ⟨⟨rfl, ⟨rfl, frag_lit (by decide), frag_lit (by decide)⟩, frag_lit (by decide)⟩,
      frag_lit (by decide), ⟨rfl, ⟨rfl, frag_lit (by decide), frag_lit (by decide)⟩, frag_lit (by decide)⟩⟩
    ⟨⟨OpTy.ax rfl rfl rfl, ⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩, trivial⟩, trivial,
      ⟨OpTy.ax rfl rfl rfl, ⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩, trivial⟩⟩
    ⟨⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, trivial, trivial⟩, trivial⟩,
      trivial,
      ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, trivial, trivial⟩, trivial⟩⟩
    ⟨by decide, by decide, by decide⟩

end NonVacuity

end AsmNat
