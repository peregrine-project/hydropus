import Asm.Nat.SuccRun

/-!
# The eraser's run on `Nat.succ` and `Nat.zero` inside the fragment

`MExp` is `NExp` with `Nat.succ` and `Nat.zero`; the eraser compiles `Nat.zero` to `primN 0`. Under `nat := .machine` the eraser compiles `Nat.succ a` to
`Nat.add a' 1` and registers `Nat` as a λ□ inductive on the first `Nat.succ` it meets
(`register_nat_fresh`; afterwards `register_nat_known`), so the run's state invariant `NatInv` adds to
`AxSt` that `Nat` is unregistered or registered with the masks of its constructors, and that no
registered constant has the kername of the block `Nat`. `MExp.toN` is the `NExp` the eraser's
output denotes; `erasePure_mexp_realises`: the emitted program evaluates under `LBEvalP RNat` to
`enc` of the value and realises it in `asmModelR`.
-/

open Lean Erasure EraseProof EraseProof.TravFrame
open EraseProof.Test.NVL (Nat_ind Zero_ctor Succ_ctor sTy tN)

namespace AsmNat

variable {pc : PureCtx} {st : ErasureState} {tc : TravCtx} {ps : PureState} {fuel : Nat}

/-- The kername of the λ□ block `Nat`. -/
def NB : Kername := mutualBlockKername [``Nat]

/-- What `register_inductive` returns for `Nat`. -/
def R0 : InductiveId × InductiveArgMasks := ({ mutualBlockName := NB, idx := 0 }, [#[], #[.keep]])

/-- The kername of the λ□ block `Bool`. -/
def BB : Kername := mutualBlockKername [``Bool]

/-- What `register_inductive` returns for `Bool`. -/
def RB0 : InductiveId × InductiveArgMasks := (boolInd, [#[], #[]])

/-- A kername that is neither the block `Nat` nor the block `Bool`. -/
abbrev KFresh (kn : Kername) : Prop := (NB == kn) = false ∧ (BB == kn) = false ∧ (kn == BB) = false

/-- The λ□ body of `Bool` that `register_inductive` emits. -/
def boolBody : OneInductiveBody :=
  { name := "Bool", propositional := false, ctors := ([⟨"Bool.false", 0⟩, ⟨"Bool.true", 0⟩]),
    projs := List.nil }

/-- The λ□ block of `Bool`. -/
def mibBool : MutualInductiveBody := ⟨.finite, 0, ([boolBody])⟩

theorem register_nat_fresh (hN : NatCtorDecls pc) (hnone : st.inductives[``Nat]? = none) :
    ∃ st', (register_inductive (m := PureM) Nat_ind).runPure st tc pc ps = .ok ((R0, st'), ps) ∧
      st'.constants = st.constants ∧ st'.inductives[``Nat]? = some R0 ∧
      st'.inductives[``Bool]? = st.inductives[``Bool]? ∧
      ∃ b, st'.gdecls = (NB, .inductiveDecl b) :: st.gdecls := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN
  have hP : ∀ st ps, (liftM (Backend.isPropFormerType (m := PureM) (.sort (.succ .zero))) :
      EraseT PureM Bool).runPure st tc pc ps = .ok ((false, st), ps) := by
    intro st ps
    rw [runPure_isPropFormer, isPropFormer_sort1]
  simp [register_inductive, getConst, Backend.findConst?, PureM.findConst?, h1, h2, h3, h4, h5,
    Backend.isExtern, Nat_ind, runPure_bind, runPure_liftM, runPure_read', hbind, runPure_get',
    runPure_pure', runPure_modify', List.mapM_cons, Zero_ctor, Succ_ctor, readRun, hnone]
  by_cases hr : tc.config.remove_irrel_constr_args = true <;>
    simp [hr, runPure_bind, runPure_read', runPure_argMask, runPure_pure', hbind, hP, getOrFail,
      runPure_map', R0, NB, Erasure.AssocMap.getElem?_insert]

theorem register_nat_known (hk : st.inductives[``Nat]? = some R0) :
    (register_inductive (m := PureM) Nat_ind).runPure st tc pc ps = .ok ((R0, st), ps) := by
  simp [register_inductive, runPure_bind, runPure_get', hbind, Nat_ind, hk, runPure_pure']

/-! ## The state invariant -/

/-- `AxSt`; `Nat` unregistered or registered as `R0`, `Bool` unregistered or registered as
`RB0`; no registered constant is named `NB` or `BB`. -/
structure NatInv (st : ErasureState) : Prop where
  ax : AxSt st
  blk : ∀ (n : Name) (kn : Kername), st.constants[n]? = some kn → KFresh kn
  ind : st.inductives[``Nat]? = none ∨ st.inductives[``Nat]? = some R0
  bind : st.inductives[``Bool]? = none ∨
    (st.inductives[``Bool]? = some RB0 ∧ lookupInd st.gdecls boolInd = some (mibBool, boolBody))

/-- The λ□ block `Bool` is in the environment. -/
def BoolIn (st : ErasureState) : Prop := lookupInd st.gdecls boolInd = some (mibBool, boolBody)

/-- Registrations are kept, and so is the block `Bool`. -/
structure MonoP (st st' : ErasureState) : Prop where
  mono : Mono st st'
  bool : BoolIn st → BoolIn st'

theorem MonoP.refl (st : ErasureState) : MonoP st st := ⟨Mono.refl st, id⟩

theorem MonoP.trans {s₁ s₂ s₃ : ErasureState} (h₁ : MonoP s₁ s₂) (h₂ : MonoP s₂ s₃) : MonoP s₁ s₃ :=
  ⟨Mono.trans h₁.mono h₂.mono, h₂.bool ∘ h₁.bool⟩

theorem lookupConst_cons_ne (L : GlobalDeclarations) (k kn : Kername) (d : GlobalDecl)
    (h : (k == kn) = false) : lookupConst ((k, d) :: L) kn = lookupConst L kn := by
  unfold lookupConst
  rw [List.find?_cons]
  simp [h]

theorem lookupInd_cons_ne (L : GlobalDeclarations) (k : Kername) (d : GlobalDecl) (ind : InductiveId)
    (h : (k == ind.mutualBlockName) = false) : lookupInd ((k, d) :: L) ind = lookupInd L ind := by
  unfold lookupInd
  rw [List.find?_cons]
  simp [h]

theorem NatInv.regAx (H : NatInv st) (n : Name) (hn : KFresh (toKername n)) : NatInv (regAx st n) := by
  refine ⟨H.ax.regAx n, fun n' kn h => ?_, H.ind, ?_⟩
  swap
  · rcases H.bind with h | ⟨h1, h2⟩
    · exact .inl h
    · refine .inr ⟨h1, ?_⟩
      show lookupInd ((toKername n, _) :: st.gdecls) boolInd = _
      rw [lookupInd_cons_ne _ _ _ _ hn.2.2]
      exact h2
  rw [regAx_getElem?] at h
  split at h
  · cases h; exact hn
  · exact H.blk n' kn h

/-- The head of an application of an operation under `NatInv`. -/
theorem head_run' {n : Name} (hE : OpEmit pc tc.config n) (hinl : pc.view.inlineAttr? n = none)
    (hn : KFresh (toKername n)) (hfix : tc.fixvars = none) (H : NatInv st) (g : Nat) :
    ∃ st₁, (visitConst (m := PureM) (g + 4) (.const n List.nil)).runPure st tc pc ps =
      .ok ((LBTerm.const (toKername n), st₁), ps) ∧ NatInv st₁ ∧ MonoP st st₁ ∧
      (st₁.constants[n]?).isSome := by
  rw [visitConst_run hfix]
  cases hc : st.constants[n]? with
  | some kn =>
    obtain ⟨rfl, _⟩ := H.ax.reg n kn hc
    refine ⟨st, ?_, H, MonoP.refl st, by rw [hc]; rfl⟩
    rw [show g + 3 = (g + 2) + 1 from rfl, get_constant_kername_reg hc]
    rfl
  | none =>
    have hb : BoolIn st → BoolIn (regAx st n) := fun h => by
      show lookupInd ((toKername n, _) :: st.gdecls) boolInd = _
      rw [lookupInd_cons_ne _ _ _ _ hn.2.2]
      exact h
    refine ⟨regAx st n, ?_, H.regAx n hn, ⟨mono_regAx hc, hb⟩, by rw [regAx_get]; rfl⟩
    rw [show g + 3 = (g + 1) + 2 from rfl, get_constant_kername_op hE hinl hc]
    rfl

/-- `register_inductive Nat` keeps the invariant. -/
theorem register_nat_inv (hN : NatCtorDecls pc) (H : NatInv st) :
    ∃ st', (register_inductive (m := PureM) Nat_ind).runPure st tc pc ps = .ok ((R0, st'), ps) ∧
      NatInv st' ∧ MonoP st st' := by
  rcases H.ind with h | h
  · obtain ⟨st', hr, hc, hi, hbo, b, hg⟩ := register_nat_fresh (tc := tc) (ps := ps) hN h
    refine ⟨st', hr, ⟨⟨fun n kn hk => ?_⟩, fun n kn hk => ?_, .inr hi, ?_⟩, ⟨fun n kn hk => ?_,
      fun h => ?_⟩⟩
    · rw [hc] at hk
      obtain ⟨h1, h2⟩ := H.ax.reg n kn hk
      refine ⟨h1, ?_⟩
      rw [hg, lookupConst_cons_ne _ _ _ _ (H.blk n kn hk).1]
      exact h2
    · rw [hc] at hk; exact H.blk n kn hk
    · rw [hbo]
      rcases H.bind with h' | ⟨h1, h2⟩
      · exact .inl h'
      · refine .inr ⟨h1, ?_⟩
        rw [hg, lookupInd_cons_ne _ _ _ _ rfl]
        exact h2
    · rw [hc]; exact hk
    · show lookupInd st'.gdecls boolInd = _
      rw [hg, lookupInd_cons_ne _ _ _ _ rfl]
      exact h
  · exact ⟨st, register_nat_known h, H, MonoP.refl st⟩

theorem visitConstructor_succ_inv (hN : NatCtorDecls pc) (hcfg : tc.config.nat = .machine)
    (H : NatInv st) (A : Expr) (g : Nat) :
    ∃ st', NatInv st' ∧ MonoP st st' ∧
      (visitConstructor (m := PureM) (g + 1) ``Nat.succ #[A]).runPure st tc pc ps =
        ((visitConst (m := PureM) g (.const ``Nat.add List.nil)) >>= fun f =>
          visitAppArgs (m := PureM) g f #[A, .lit (.natVal 1)]).runPure st' tc pc ps := by
  obtain ⟨st', hreg, H', hm⟩ := register_nat_inv (tc := tc) (ps := ps) hN H
  refine ⟨st', H', hm, ?_⟩
  have h1 := hN.succ
  have h2 := hN.nat
  have h5 := hN.extS
  rw [visitConstructor]
  simp [getConst, Backend.findConst?, PureM.findConst?, h1, h2, h5, Backend.isExtern, Succ_ctor,
    runPure_bind, runPure_liftM, runPure_read', hbind, readRun, hreg, hcfg, runPure_pure', getOrFail, R0]

/-! ## The oracle on applications, for any arguments -/

variable {decls : List ConstantInfo}

theorem natSort (hD : OracleDecls decls) (f : Nat) (ls : List Local) :
    Pure.isArity ⟨decls⟩ (f + 3) ls (.const ``Nat List.nil) = .ok false ∧
    Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.const ``Nat List.nil) = .ok (.sort (.succ .zero)) := by
  obtain ⟨iv, hN, hlp, hty⟩ := hD.nat
  refine ⟨by simp [Pure.isArity, hN, Pure.whnf]; rfl, ?_⟩
  have hlp' : (ConstantInfo.inductInfo iv).levelParams = [] := hlp
  have hty' : (ConstantInfo.inductInfo iv).type = .sort (.succ .zero) := hty
  simp [Pure.inferType, hN, hlp', hty', Pure.instLevels, Pure.instLevel]; rfl

theorem isErasable_app1 (hD : OracleDecls decls) {n : Name} (hop : OpTy decls n nat1Ty) (A : Expr)
    (f : Nat) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ (f + 3) ls (.app (.const n List.nil) A) = .ok false := by
  obtain ⟨hA, hS⟩ := natSort hD f ls
  obtain ⟨ci, hf, hl, ht, hnt⟩ := hop
  have hT : Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.app (.const n List.nil) A) =
      .ok (.const ``Nat List.nil) := by
    simp [Pure.inferType, hf, hl, ht, nat1Ty, Pure.instLevels, Pure.whnf, Expr.instantiate1']
    rfl
  cases ci with
  | thmInfo tv => exact absurd rfl (hnt tv)
  | _ =>
    simp [Pure.isErasable, Erasure.spine, hf, hT, hA, hS, Pure.whnf, Pure.alwaysZero, bind,
      Except.bind, pure, Except.pure]

theorem isErasable_app2 (hD : OracleDecls decls) {n : Name} (hop : OpTy decls n nat2Ty) (A B : Expr)
    (f : Nat) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ (f + 3) ls (.app (.app (.const n List.nil) A) B) = .ok false := by
  obtain ⟨hA, hS⟩ := natSort hD f ls
  obtain ⟨ci, hf, hl, ht, hnt⟩ := hop
  have hT : Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.app (.app (.const n List.nil) A) B) =
      .ok (.const ``Nat List.nil) := by
    simp [Pure.inferType, hf, hl, ht, nat2Ty, Pure.instLevels, Pure.whnf, Expr.instantiate1']
    rfl
  cases ci with
  | thmInfo tv => exact absurd rfl (hnt tv)
  | _ =>
    simp [Pure.isErasable, Erasure.spine, hf, hT, hA, hS, Pure.whnf, Pure.alwaysZero, bind,
      Except.bind, pure, Except.pure]

theorem isErasable_succA (hD : OracleDecls decls)
    (hS : findConst decls ``Nat.succ = some (.ctorInfo Succ_ctor)) (A : Expr) (f : Nat) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ (f + 3) ls (.app (.const ``Nat.succ List.nil) A) = .ok false := by
  obtain ⟨hA, hS'⟩ := natSort hD f ls
  have hT : Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.app (.const ``Nat.succ List.nil) A) =
      .ok (.const ``Nat List.nil) := by
    simp [Pure.inferType, hS, Succ_ctor, sTy, tN]
    rfl
  simp [Pure.isErasable, Erasure.spine, hS, hT, hA, hS', Pure.whnf, Pure.alwaysZero, bind,
    Except.bind, pure, Except.pure]

theorem inferType_succA (hS : findConst decls ``Nat.succ = some (.ctorInfo Succ_ctor)) (A : Expr)
    (f : Nat) (ls : List Local) :
    Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.app (.const ``Nat.succ List.nil) A) =
      .ok (.const ``Nat List.nil) := by
  simp [Pure.inferType, hS, Succ_ctor, sTy, tN]
  rfl

/-! ## `Nat.zero` -/

theorem visitExpr_const_step {n : Name}
    (hE : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.const n List.nil) = .ok false) :
    (visitExpr (m := PureM) (fuel + 1) (.const n List.nil)).runPure st tc pc ps =
      (visitApp (m := PureM) fuel (.const n List.nil)).runPure st tc pc ps := by
  rw [visitExpr]
  rw [runPure_read_bind, runPure_read_bind, runPure_bind, runPure_liftM, isErasable_run, hE]
  rfl

theorem visitApp_const {n : Name} :
    (visitApp (m := PureM) (fuel + 1) (.const n List.nil)).runPure st tc pc ps =
      (visitConstApp (m := PureM) fuel (.const n List.nil)).runPure st tc pc ps := by
  rw [visitApp]
  rfl

theorem visitConstApp_zero {T : Expr}
    (hf : findConst pc.decls ``Nat.zero = some (.ctorInfo Zero_ctor))
    (hT : Pure.inferType ⟨pc.decls⟩ oracleFuel tc.locals List.nil (.const ``Nat.zero List.nil) = .ok T) :
    (visitConstApp (m := PureM) (fuel + 2) (.const ``Nat.zero List.nil)).runPure st tc pc ps =
      (visitConstructor (m := PureM) (fuel + 1) ``Nat.zero #[]).runPure st tc pc ps := by
  rw [visitConstApp, EraseProof.Test.withApp_const]
  have hc : Erasure.casesInfo? pc.decls ``Nat.zero = none := rfl
  have ha : Erasure.ctorArity? pc.decls ``Nat.zero = some 0 := by
    simp [Erasure.ctorArity?, hf, Zero_ctor]
  have h1 : (ReaderT.run (Backend.casesInfo? (m := PureM) ``Nat.zero) pc).run ps =
      .ok (Erasure.casesInfo? pc.decls ``Nat.zero, ps) := rfl
  have h2 : (ReaderT.run (Backend.ctorArity? (m := PureM) ``Nat.zero) pc).run ps =
      .ok (Erasure.ctorArity? pc.decls ``Nat.zero, ps) := rfl
  simp only [runPure_bind, runPure_liftM, h1, h2, hc, ha, hbind]
  rw [withAppEtaToMinArity]
  have hI : ((Backend.inferType (m := PureM) tc.lctx tc.locals
      (.const ``Nat.zero List.nil)).run pc).run ps = .ok (T, ps) := by
    show ((match Pure.inferType ⟨pc.decls⟩ oracleFuel tc.locals List.nil _ with
      | .ok t => (pure t : PureM Expr) | .error err => throw err).run pc).run ps = _
    rw [hT]
    rfl
  simp only [runPure_bind, runPure_liftM, runPure_read', hbind, hI]
  simp only [EraseProof.Test.withApp_const]
  rw [withAppEtaToMinArity.go.eq_def]
  rfl

theorem visitConstructor_zero_inv (hN : NatCtorDecls pc) (hcfg : tc.config.nat = .machine)
    (H : NatInv st) (g : Nat) :
    ∃ st', NatInv st' ∧ MonoP st st' ∧
      (visitConstructor (m := PureM) (g + 1) ``Nat.zero #[]).runPure st tc pc ps =
        (visitLiteral (m := PureM) g (.natVal 0)).runPure st' tc pc ps := by
  obtain ⟨st', hreg, H', hm⟩ := register_nat_inv (tc := tc) (ps := ps) hN H
  refine ⟨st', H', hm, ?_⟩
  have h1 := hN.zero
  have h2 := hN.nat
  have h5 := hN.extZ
  rw [visitConstructor]
  simp [getConst, Backend.findConst?, PureM.findConst?, h1, h2, h5, Backend.isExtern, Zero_ctor,
    runPure_bind, runPure_liftM, runPure_read', hbind, readRun, hreg, hcfg, runPure_pure', getOrFail, R0]

theorem inferType_zero (hZ : findConst decls ``Nat.zero = some (.ctorInfo Zero_ctor)) (f : Nat)
    (ls : List Local) :
    Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.const ``Nat.zero List.nil) =
      .ok (.const ``Nat List.nil) := by
  simp [Pure.inferType, hZ, Zero_ctor, tN]
  rfl

theorem isErasable_zero (hD : OracleDecls decls)
    (hZ : findConst decls ``Nat.zero = some (.ctorInfo Zero_ctor)) (f : Nat) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ (f + 3) ls (.const ``Nat.zero List.nil) = .ok false := by
  obtain ⟨hA, hS'⟩ := natSort hD f ls
  have hT := inferType_zero hZ f ls
  simp [Pure.isErasable, Erasure.spine, hZ, hT, hA, hS', Pure.whnf, Pure.alwaysZero, bind,
    Except.bind, pure, Except.pure]

/-! ## The fragment with `Nat.succ` -/

/-- `NExp` with `Nat.succ` and `Nat.zero`. -/
inductive MExp
  | lit (k : Nat)
  | app1 (name : Name) (f : Nat → Nat) (a : MExp)
  | app2 (name : Name) (f : Nat → Nat → Nat) (a b : MExp)
  | succ (a : MExp)
  | zero

namespace MExp

/-- The Lean expression. -/
def toExpr : MExp → Lean.Expr
  | lit k => .lit (.natVal k)
  | app1 n _ a => .app (.const n List.nil) a.toExpr
  | app2 n _ a b => .app (.app (.const n List.nil) a.toExpr) b.toExpr
  | succ a => .app (.const ``Nat.succ List.nil) a.toExpr
  | zero => .const ``Nat.zero List.nil

/-- The `NExp` of the eraser's output: `Nat.succ a` is `Nat.add a 1`. -/
def toN : MExp → NExp
  | lit k => .lit k
  | app1 n f a => .app1 n f a.toN
  | app2 n f a b => .app2 n f a.toN b.toN
  | succ a => succE a.toN
  | zero => .lit 0

/-- The operations are declarations of their arity's type. -/
def OpsAx (decls : List ConstantInfo) : MExp → Prop
  | lit _ => True
  | app1 n _ a => OpTy decls n nat1Ty ∧ a.OpsAx decls
  | app2 n _ a b => OpTy decls n nat2Ty ∧ a.OpsAx decls ∧ b.OpsAx decls
  | succ a => a.OpsAx decls
  | zero => True

/-- Each operation is emitted as an axiom, has no inline attribute, and its kername is neither
`NB` nor `BB`. -/
def Emit (pc : PureCtx) (cfg : ErasureConfig) : MExp → Prop
  | lit _ => True
  | app1 n _ a => (OpEmit pc cfg n ∧ pc.view.inlineAttr? n = none ∧ KFresh (toKername n)) ∧
      a.Emit pc cfg
  | app2 n _ a b => (OpEmit pc cfg n ∧ pc.view.inlineAttr? n = none ∧ KFresh (toKername n)) ∧
      a.Emit pc cfg ∧ b.Emit pc cfg
  | succ a => a.Emit pc cfg
  | zero => True

/-- The fuel the run needs. -/
def need : MExp → Nat
  | lit _ => 3
  | app1 _ _ a => a.need + 4
  | app2 _ _ a b => max a.need b.need + 4
  | succ a => a.need + 5
  | zero => 6

theorem need_ge : ∀ e : MExp, 3 ≤ e.need
  | lit _ => le_rfl
  | app1 _ _ a => by simp only [need]; omega
  | app2 _ _ a b => by simp only [need]; omega
  | succ a => by simp only [need]; omega
  | zero => by simp only [need]; omega

end MExp

theorem nb_add : KFresh (toKername ``Nat.add) := ⟨rfl, rfl, rfl⟩

/-- The literal `1` erases to `primN 1` and leaves the state unchanged. -/
theorem run_nexp_lit1 (hD : OracleDecls pc.decls) (hcfg : tc.config.nat = .machine) (g : Nat)
    (st : ErasureState) :
    ∃ st₃, (visitExpr (m := PureM) (g + 3) (.lit (.natVal 1))).runPure st tc pc ps =
      .ok ((primN 1, st₃), ps) ∧ st₃ = st := by
  have h1 : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.lit (.natVal 1)) = .ok false := by
    rw [oracleFuel_eq]
    exact isErasable_nexp hD (.lit 1) trivial _ _
  have hk : 1 ≤ machineMaxLiteral := by decide
  refine ⟨st, ?_, rfl⟩
  rw [show g + 3 = (g + 2) + 1 from rfl, visitExpr_lit_step h1, visitLiteral_machine_le hcfg hk,
    enc_small hk]

/-- **The run of the traversal on `MExp`.** -/
theorem run_mexp (hD : OracleDecls pc.decls) (hN : NatCtorDecls pc)
    (hcfg : tc.config.nat = .machine) (hfix : tc.fixvars = none)
    (hAdd : OpEmit pc tc.config ``Nat.add ∧ pc.view.inlineAttr? ``Nat.add = none) :
    ∀ (e : MExp), e.toN.Lits → e.OpsAx pc.decls → e.Emit pc tc.config →
      ∀ fuel, e.need ≤ fuel →
      ∀ st, NatInv st → ∃ st', (visitExpr (m := PureM) fuel e.toExpr).runPure st tc pc ps =
        .ok ((e.toN.toLB, st'), ps) ∧ NatInv st' ∧ MonoP st st' ∧ e.toN.Reg st' := by
  intro e
  induction e with
  | lit k =>
    intro hk _ _ fuel hfu st H
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by simp [MExp.need] at hfu; omega⟩
    refine ⟨st, ?_, H, MonoP.refl st, trivial⟩
    have h1 : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.lit (.natVal k)) = .ok false := by
      rw [oracleFuel_eq]
      exact isErasable_nexp hD (.lit k) trivial _ _
    simp only [MExp.toExpr, MExp.toN] at h1 hk ⊢
    rw [visitExpr_lit_step h1, visitLiteral_machine_le hcfg hk, enc_small hk]
    rfl
  | app1 n F a iha =>
    intro hk hax hem fuel hfu st H
    obtain ⟨hop, haxa⟩ := hax
    obtain ⟨⟨hE, hinl, hnb⟩, hema⟩ := hem
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 4 := ⟨fuel - 4, by simp [MExp.need] at hfu; omega⟩
    have hg : a.need ≤ g := by simp [MExp.need] at hfu; omega
    have hg3 : 3 ≤ g := le_trans (MExp.need_ge a) hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
    obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run' (ps := ps) hE hinl hnb hfix H g'
    obtain ⟨st₂, h2, H2, m2, r2⟩ := iha hk haxa hema (g' + 3) hg st₁ H1
    refine ⟨st₂, ?_, H2, m1.trans m2, ?_, r2⟩
    · have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.app (.const n List.nil) a.toExpr)
          = .ok false := by
        rw [oracleFuel_eq]; exact isErasable_app1 hD hop _ _ _
      simp only [MExp.toExpr, MExp.toN, NExp.toLB]
      rw [visitExpr_app_step he, visitApp_app1, visitConstApp_op1 hE, runPure_bind, h1, hbind,
        visitAppArgs_one, h2, hbind]
      rfl
    · obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
      show (st₂.constants[n]?).isSome = true
      rw [m2.mono n kn hk']; rfl
  | app2 n F a b iha ihb =>
    intro hk hax hem fuel hfu st H
    obtain ⟨hop, haxa, haxb⟩ := hax
    obtain ⟨⟨hE, hinl, hnb⟩, hema, hemb⟩ := hem
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 4 := ⟨fuel - 4, by simp [MExp.need] at hfu; omega⟩
    have hga : a.need ≤ g := by simp [MExp.need] at hfu; omega
    have hgb : b.need ≤ g := by simp [MExp.need] at hfu; omega
    have hg3 : 3 ≤ g := le_trans (MExp.need_ge a) hga
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
    obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run' (ps := ps) hE hinl hnb hfix H g'
    obtain ⟨st₂, h2, H2, m2, r2⟩ := iha hk.1 haxa hema (g' + 3) hga st₁ H1
    obtain ⟨st₃, h3, H3, m3, r3⟩ := ihb hk.2 haxb hemb (g' + 3) hgb st₂ H2
    refine ⟨st₃, ?_, H3, (m1.trans m2).trans m3, ?_, NExp.Reg.mono m3.mono r2, r3⟩
    · have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals
          (.app (.app (.const n List.nil) a.toExpr) b.toExpr) = .ok false := by
        rw [oracleFuel_eq]; exact isErasable_app2 hD hop _ _ _ _
      simp only [MExp.toExpr, MExp.toN, NExp.toLB]
      rw [visitExpr_app_step he, visitApp_app2, visitConstApp_op2 hE, runPure_bind, h1, hbind,
        visitAppArgs_two, h2, hbind, h3, hbind]
      rfl
    · obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
      show (st₃.constants[n]?).isSome = true
      rw [m3.mono n kn (m2.mono n kn hk')]; rfl
  | succ a iha =>
    intro hk hax hem fuel hfu st H
    have hg3 : 3 ≤ a.need := MExp.need_ge a
    obtain ⟨g', rfl⟩ : ∃ g', fuel = g' + 8 := ⟨fuel - 8, by simp [MExp.need] at hfu; omega⟩
    have hga : a.need ≤ g' + 3 := by simp [MExp.need] at hfu; omega
    have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals
        (.app (.const ``Nat.succ List.nil) a.toExpr) = .ok false := by
      rw [oracleFuel_eq]; exact isErasable_succA hD hN.succ _ _ _
    have hT : Pure.inferType ⟨pc.decls⟩ oracleFuel tc.locals List.nil
        (.app (.const ``Nat.succ List.nil) a.toExpr) = .ok (.const ``Nat List.nil) := by
      rw [oracleFuel_eq]; exact inferType_succA hN.succ _ _ _
    obtain ⟨st₀, H₀, m₀, hk₀⟩ := visitConstructor_succ_inv (ps := ps) hN hcfg H a.toExpr (g' + 4)
    obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run' (ps := ps) hAdd.1 hAdd.2 nb_add hfix H₀ g'
    obtain ⟨st₂, h2, H2, m2, r2⟩ := iha hk.1 hax hem (g' + 3) hga st₁ H1
    obtain ⟨st₃, h3, hs3⟩ := run_nexp_lit1 (ps := ps) hD hcfg g' st₂
    rw [hs3] at h3
    refine ⟨st₂, ?_, H2, (m₀.trans m1).trans m2, ?_, r2, trivial⟩
    · simp only [MExp.toExpr, MExp.toN, succE, NExp.toLB]
      rw [visitExpr_app_step he, visitApp_app1, visitConstApp_succ hN.succ rfl hT, hk₀, runPure_bind,
        h1, hbind, visitAppArgs_two, h2, hbind, h3, hbind]
      rfl
    · obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
      show (st₂.constants[``Nat.add]?).isSome = true
      rw [m2.mono _ kn hk']; rfl
  | zero =>
    intro _ _ _ fuel hfu st H
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 6 := ⟨fuel - 6, by simp [MExp.need] at hfu; omega⟩
    have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.const ``Nat.zero List.nil) =
        .ok false := by
      rw [oracleFuel_eq]; exact isErasable_zero hD hN.zero _ _
    have hT : Pure.inferType ⟨pc.decls⟩ oracleFuel tc.locals List.nil (.const ``Nat.zero List.nil) =
        .ok (.const ``Nat List.nil) := by
      rw [oracleFuel_eq]; exact inferType_zero hN.zero _ _
    obtain ⟨st₀, H₀, m₀, hk₀⟩ := visitConstructor_zero_inv (ps := ps) hN hcfg H (g + 2)
    refine ⟨st₀, ?_, H₀, m₀, trivial⟩
    have hk : 0 ≤ machineMaxLiteral := Nat.zero_le _
    simp only [MExp.toExpr, MExp.toN, NExp.toLB]
    rw [visitExpr_const_step he, visitApp_const, visitConstApp_zero hN.zero hT, hk₀,
      visitLiteral_machine_le hcfg hk, enc_small hk]

theorem natInv_empty : NatInv ({} : ErasureState) :=
  ⟨axSt_empty, fun n kn h => by simp at h, .inl (by simp), .inl (by simp)⟩

/-- **The pure eraser on `MExp`**: it emits `e.toN.toLB` (each `Nat.succ a` as `Nat.add a' 1`),
which evaluates under `LBEvalP RNat` to `enc` of the value and realises the value at `anat` in
`asmModelR ρ RNat` over the emitted environment. -/
theorem erasePure_mexp_realises {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (hD : OracleDecls decls) (hN : NatCtorDecls ⟨decls, view⟩) (hcfg : cfg.nat = .machine)
    (hAdd : OpEmit ⟨decls, view⟩ cfg ``Nat.add ∧ view.inlineAttr? ``Nat.add = none)
    (e : MExp) (hf : e.toN.Frag) (hax : e.OpsAx decls) (hem : e.Emit ⟨decls, view⟩ cfg)
    (hfuel : e.need ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls e.toExpr = .ok (.untyped lenv (some e.toN.toLB), inl) ∧
      (∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv e.toN.toLB (enc e.toN.den)) ∧
      ∀ ρ : NaturalModel.SetModel.Real.RParams, ρ.lenv = lenv →
        CompR.{u} ρ RNat anat (natEl e.toN.den) e.toN.toLB := by
  obtain ⟨st', hrun, H, _, hr⟩ := run_mexp (pc := ⟨decls, view⟩) (tc := { «config» := cfg })
    (ps := {}) hD hN hcfg rfl hAdd e (NExp.Frag.lits hf) hax hem travFuel hfuel {} natInv_empty
  have hax' := NExp.Reg.axs H.ax hr
  refine ⟨st'.gdecls, st'.inlinings, ?_, fun fl => e.toN.evalP hf hax', fun ρ hρ => ?_⟩
  · unfold erasePure
    rw [hrun]
    rfl
  · exact e.toN.realises hf (hρ ▸ hax')

/-! ## Non-vacuity: `Nat.succ` inside an operation, above the machine range -/

namespace NonVacuity

/-- `Nat.mul (Nat.succ (2 ^ 100)) (Nat.succ (Nat.succ 3))`. -/
def m1 : MExp :=
  .app2 ``Nat.mul Nat.mul (.succ (.app2 ``Nat.pow Nat.pow (.lit 2) (.lit 100))) (.succ (.succ (.lit 3)))

theorem m1_den : m1.toN.den = (2 ^ 100 + 1) * 5 := rfl

theorem m1_realises : ∃ lenv inl,
    erasePure viewN cfgM DN m1.toExpr = .ok (.untyped lenv (some m1.toN.toLB), inl) ∧
      (∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv m1.toN.toLB (enc ((2 ^ 100 + 1) * 5))) ∧
      ∀ ρ : NaturalModel.SetModel.Real.RParams, ρ.lenv = lenv →
        CompR.{0} ρ RNat anat (natEl ((2 ^ 100 + 1) * 5)) m1.toN.toLB :=
  erasePure_mexp_realises oracleDecls_DN natCtorDecls_DN rfl ⟨.inl ⟨_, rfl⟩, rfl⟩ m1
    ⟨rfl, ⟨rfl, ⟨rfl, frag_lit (by decide), frag_lit (by decide)⟩, frag_lit (by decide)⟩,
      ⟨rfl, ⟨rfl, frag_lit (by decide), frag_lit (by decide)⟩, frag_lit (by decide)⟩⟩
    ⟨OpTy.ax rfl rfl rfl, ⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩, trivial⟩
    ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, trivial, trivial⟩, trivial⟩
    (by decide)

/-- `Nat.add (Nat.succ Nat.zero) (2 ^ 100)`. -/
def m2 : MExp := .app2 ``Nat.add Nat.add (.succ .zero) (.app2 ``Nat.pow Nat.pow (.lit 2) (.lit 100))

theorem m2_realises : ∃ lenv inl,
    erasePure viewN cfgM DN m2.toExpr = .ok (.untyped lenv (some m2.toN.toLB), inl) ∧
      (∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv m2.toN.toLB (enc (1 + 2 ^ 100))) ∧
      ∀ ρ : NaturalModel.SetModel.Real.RParams, ρ.lenv = lenv →
        CompR.{0} ρ RNat anat (natEl (1 + 2 ^ 100)) m2.toN.toLB :=
  erasePure_mexp_realises oracleDecls_DN natCtorDecls_DN rfl ⟨.inl ⟨_, rfl⟩, rfl⟩ m2
    ⟨rfl, ⟨rfl, frag_lit (by decide), frag_lit (by decide)⟩,
      ⟨rfl, frag_lit (by decide), frag_lit (by decide)⟩⟩
    ⟨OpTy.ax rfl rfl rfl, trivial, ⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩⟩
    ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, trivial, ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, trivial, trivial⟩⟩
    (by decide)

/-- The λ□ body of `Nat` that `register_inductive` emits. -/
def bodyNat : OneInductiveBody :=
  { name := "Nat", propositional := false, ctors := ([⟨"Nat.zero", 0⟩, ⟨"Nat.succ", 1⟩]),
    projs := List.nil }

/-- The λ□ environment the eraser emits for `m1`: the operations and the block `Nat`. -/
def LM1 : GlobalDeclarations :=
  [(kN "pow", .constantDecl ⟨none⟩), (kN "add", .constantDecl ⟨none⟩),
    (NB, .inductiveDecl ⟨.finite, 0, ([bodyNat])⟩), (kN "mul", .constantDecl ⟨none⟩)]

/-- The eraser's run on `m1` (kernel evaluation) agrees with `erasePure_mexp_realises`. -/
theorem hpureM1 : erasePure viewN cfgM DN m1.toExpr = .ok (.untyped LM1 (some m1.toN.toLB), List.nil) := by
  krfl

/-- The evaluator's run on the emitted program (kernel evaluation). -/
theorem hrunM1 : evalD RNat 10 LM1 m1.toN.toLB = some (enc ((2 ^ 100 + 1) * 5)) := by krfl

end NonVacuity

end AsmNat
