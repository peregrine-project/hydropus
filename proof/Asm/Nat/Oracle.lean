import Asm.Nat.Erase

/-!
# The erasability oracle on the `.machine` fragment

A step towards the field `run` of `MachineEraseHyp`: the pure backend's erasability oracle (`Pure.isErasable`,
`LeanToLambdaBox/Erasure/Pure.lean`) answers `false` on every expression of the fragment `NExp`,
at every fuel from `4`, when the declarations hold `Nat` as Lean declares it (an inductive of
type `Type`, no universe parameter) and each operation as a declaration (not a theorem) of type `Nat → Nat` or
`Nat → Nat → Nat` (`isErasable_nexp`). The type the oracle infers for such an expression is `Nat`
(`inferType_nexp`), whatever the arguments are: the oracle does not inspect arguments.
-/

open Lean Erasure EraseProof

namespace AsmNat

/-- `Nat → Nat`. -/
def nat1Ty : Expr := .forallE `a (.const ``Nat List.nil) (.const ``Nat List.nil) .default

/-- `Nat → Nat → Nat`. -/
def nat2Ty : Expr :=
  .forallE `a (.const ``Nat List.nil) (.forallE `b (.const ``Nat List.nil) (.const ``Nat List.nil) .default) .default

/-- What the oracle needs of the declarations: `Nat` is an inductive of type `Type` without
universe parameters, and each operation of the expression is an axiom of its arity's type. -/
structure OracleDecls (decls : List ConstantInfo) : Prop where
  nat : ∃ iv : InductiveVal, findConst decls ``Nat = some (.inductInfo iv) ∧
    iv.levelParams = [] ∧ iv.type = .sort (.succ .zero)

/-- A declaration of `decls` of type `ty`, without universe parameters, not a theorem. -/
def OpTy (decls : List ConstantInfo) (n : Name) (ty : Expr) : Prop :=
  ∃ ci : ConstantInfo, findConst decls n = some ci ∧ ci.levelParams = [] ∧ ci.type = ty ∧
    ∀ tv, ci ≠ .thmInfo tv

theorem OpTy.ax {decls : List ConstantInfo} {n : Name} {ty : Expr} {av : AxiomVal}
    (h : findConst decls n = some (.axiomInfo av)) (hl : av.levelParams = []) (ht : av.type = ty) :
    OpTy decls n ty :=
  ⟨_, h, hl, ht, fun _ h' => by cases h'⟩

/-- The operations of an expression are declarations of `decls` of their arity's type (axioms,
or definitions such as Lean's `Nat.add`). -/
def NExp.OpsAx (decls : List ConstantInfo) : NExp → Prop
  | .lit _ => True
  | .app1 n _ a => OpTy decls n nat1Ty ∧ a.OpsAx decls
  | .app2 n _ a b => OpTy decls n nat2Ty ∧ a.OpsAx decls ∧ b.OpsAx decls

variable {decls : List ConstantInfo}

theorem whnf_const_ind {iv : InductiveVal} (hN : findConst decls ``Nat = some (.inductInfo iv))
    (f : Nat) (ls : List Local) :
    Pure.whnf ⟨decls⟩ (f + 1) ls (.const ``Nat List.nil) = .ok (.const ``Nat List.nil) := by
  simp [Pure.whnf, hN]; rfl

theorem whnf_forallE (f : Nat) (ls : List Local) (n : Name) (t b : Expr) (bi : BinderInfo) :
    Pure.whnf ⟨decls⟩ (f + 1) ls (.forallE n t b bi) = .ok (.forallE n t b bi) := rfl

theorem whnf_sort (f : Nat) (ls : List Local) (u : Level) :
    Pure.whnf ⟨decls⟩ (f + 1) ls (.sort u) = .ok (.sort u) := rfl

/-- **The type the oracle infers** for an expression of the fragment is `Nat`. -/
theorem inferType_nexp (e : NExp) (hax : e.OpsAx decls) (f : Nat) (ls : List Local) :
    Pure.inferType ⟨decls⟩ (f + 3) ls List.nil e.toExpr = .ok (.const ``Nat List.nil) := by
  cases e with
  | lit k => simp [NExp.toExpr, Pure.inferType]; rfl
  | app1 n F a =>
    obtain ⟨⟨ci, hf, hl, ht, _⟩, _⟩ := hax
    simp [NExp.toExpr, Pure.inferType, hf, hl, ht, nat1Ty, Pure.instLevels, Pure.whnf,
      Expr.instantiate1']
    rfl
  | app2 n F a b =>
    obtain ⟨⟨ci, hf, hl, ht, _⟩, _, _⟩ := hax
    simp [NExp.toExpr, Pure.inferType, hf, hl, ht, nat2Ty, Pure.instLevels, Pure.whnf,
      Expr.instantiate1']
    rfl

/-- **The oracle on the fragment**: no expression of `NExp` is erasable. -/
theorem isErasable_nexp (hD : OracleDecls decls) (e : NExp) (hax : e.OpsAx decls) (f : Nat)
    (ls : List Local) : Pure.isErasable ⟨decls⟩ (f + 3) ls e.toExpr = .ok false := by
  obtain ⟨iv, hN, hlp, hty⟩ := hD.nat
  have hT := inferType_nexp e hax f ls
  have hA : Pure.isArity ⟨decls⟩ (f + 3) ls (.const ``Nat List.nil) = .ok false := by
    simp [Pure.isArity, hN, Pure.whnf]; rfl
  have hS : Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.const ``Nat List.nil) =
      .ok (.sort (.succ .zero)) := by
    have hlp' : (ConstantInfo.inductInfo iv).levelParams = [] := hlp
    have hty' : (ConstantInfo.inductInfo iv).type = .sort (.succ .zero) := hty
    simp [Pure.inferType, hN, hlp', hty', Pure.instLevels, Pure.instLevel]; rfl
  cases e with
  | lit k =>
    simp only [NExp.toExpr] at hT ⊢
    simp [Pure.isErasable, Erasure.spine, hT, hA, hS, Pure.whnf, Pure.alwaysZero, bind, Except.bind, pure, Except.pure]
  | app1 n F a =>
    obtain ⟨⟨ci, hf, _, _, hnt⟩, _⟩ := hax
    simp only [NExp.toExpr] at hT ⊢
    cases ci with
    | thmInfo tv => exact absurd rfl (hnt tv)
    | _ =>
      simp [Pure.isErasable, Erasure.spine, hf, hT, hA, hS, Pure.whnf, Pure.alwaysZero, bind,
        Except.bind, pure, Except.pure]
  | app2 n F a b =>
    obtain ⟨⟨ci, hf, _, _, hnt⟩, _, _⟩ := hax
    simp only [NExp.toExpr] at hT ⊢
    cases ci with
    | thmInfo tv => exact absurd rfl (hnt tv)
    | _ =>
      simp [Pure.isErasable, Erasure.spine, hf, hT, hA, hS, Pure.whnf, Pure.alwaysZero, bind,
        Except.bind, pure, Except.pure]

end AsmNat
