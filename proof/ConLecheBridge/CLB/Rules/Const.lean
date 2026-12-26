import CLB.Rules.Lam

open Metalean.OldSet

/-!
# Rules: constants and δ

`valid_const` (`constDF`): a constant's two values are related at its type, given that the two
models' values of the constant are (`hconst`, the displayed model's interpretation of the
signature). `valid_delta` (`delta`), at a small type: a definition's value in each model is the
value of its body (Metalean: `Env.Sound.defEq`; con-leche: the definition clause of `IsModel`).
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u v

attribute [local instance 2000] Classical.allZFSetDefinable

variable {V : Type v} [ConLeche.SetTheory V] {ζ : Sigs}
  (ε : Atom ζ 0 → ZFSet.{u}) (A : CAtoms V ζ) (D : DAtoms.{u} V ζ)
  (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop)

/-- The relation of a closed type does not read the environment. -/
theorem rel_wkClosed {n : Nat} (δ : Fin n → Slot.{u} V) (e : Expr ζ 0 0) :
    rel ε A D δ (e.wkClosed (n := n)) = rel ε A D (Fin.elim0 : Fin 0 → Slot.{u} V) e := by
  induction n with
  | zero => exact congrArg (rel ε A D · e) (funext fun v => v.elim0)
  | succ n ih =>
    rw [Expr.wkClosed, ← Fin.snoc_init_self δ, rel_wk]
    exact ih _

theorem cden_wkClosed {n : Nat} (γ : Fin n → V) (e : Expr ζ 0 0) :
    cden A γ (e.wkClosed (n := n)) = cden A (Fin.elim0 : Fin 0 → V) e := by
  induction n with
  | zero => exact congrArg (cden A · e) (funext fun v => v.elim0)
  | succ n ih =>
    rw [Expr.wkClosed, ← Fin.snoc_init_self γ, cden_wk]
    exact ih _

/-- **const**: given the related values of the constant (the signature's interpretation). -/
theorem valid_const {n : Nat} {Γ : Ctx ζ 0 0 n} {kind : ConstKind} {nlevels : Nat}
    {E : Env ζ} (η : Head ζ (.const kind nlevels)) (ls : Fin nlevels → Level 0)
    (hconst : rel ε A D (Fin.elim0 : Fin 0 → Slot.{u} V) ((E.get η).constType{ls})
      (ε (.const η ls)) (A.const η fun i => lev (ls i))) :
    Valid ε A D si Γ (.const η ls) (.const η ls) ((E.get η).constType{ls}.wkClosed) := by
  intro δ _
  refine ⟨rfl, rfl, ?_, fun _ _ => ⟨rfl, False.elim⟩⟩
  rw [rel_wkClosed]
  exact hconst

/-- **δ**, at a small type: the two models interpret the definition by its body. -/
theorem valid_delta {n : Nat} {Γ : Ctx ζ 0 0 n} {nlevels : Nat} {E : Env ζ}
    (η : Head ζ (.const .def nlevels)) (ls : Fin nlevels → Level 0)
    (hsm : Small si ((E.get η).constType{ls}.wkClosed (n := n)))
    (hdefm : ε (.const η ls) = Expr.denote ε ν₀ ![] ((E.get η).defValue{ls}))
    (hdefc : A.const η (fun i => lev (ls i)) = cden A ![] ((E.get η).defValue{ls}))
    (hv : Valid ε A D si Γ ((E.get η).defValue{ls}.wkClosed) ((E.get η).defValue{ls}.wkClosed)
      ((E.get η).constType{ls}.wkClosed))
    {u : Level 0} (hT : Valid ε A D si Γ ((E.get η).constType{ls}.wkClosed)
      ((E.get η).constType{ls}.wkClosed) (.sort u)) :
    Valid ε A D si Γ (.const η ls) ((E.get η).defValue{ls}.wkClosed)
      ((E.get η).constType{ls}.wkClosed) := by
  intro δ hδ
  have hml : dml ε δ (.const η ls) = dml ε δ ((E.get η).defValue{ls}.wkClosed) := by
    show ε (.const η ls) = Expr.denote ε ν₀ (mlEnv δ) _
    rw [Expr.denote_wkClosed, hdefm]
  have hcl : dcl A δ (.const η ls) = dcl A δ ((E.get η).defValue{ls}.wkClosed) := by
    show A.const η _ = cden A (clEnv δ) _
    rw [cden_wkClosed, hdefc]
    exact congrArg (cden A · _) (funext fun v => v.elim0)
  have hC := ((hT δ hδ).2.2.2 (lev u) rfl).2 hsm
  refine ⟨hml, hcl, hml ▸ hcl ▸ (hv δ hδ).2.2.1, fun k hk => ?_⟩
  exact absurd (hk ▸ hC) (not_corr_univRel k)

end CLB
