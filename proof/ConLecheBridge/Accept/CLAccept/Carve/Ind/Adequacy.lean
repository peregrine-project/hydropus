import CLAccept.Carve.LeanAccept
import CLAccept.Carve.Ind.Formers
import CLAccept.Carve.Ind.AppCongr
import CLAccept.Carve.Compat
import CLAccept.Carve.MathlibBase

/-!
# Substitutions up to definitional equality

`SubstConv` (two substitutions are pointwise definitionally equal in a context), its preservation
under lifting and extension (`SubstConv.lift`, `SubstConv.extend`), the predicate `ConvTo`, and a
list lemma (`exists_list`). `Ind/Adequacy.lean` uses them to compare lean-to-lambdabox's
translation `TrM` with `TrX ∘ conv` at inductive-type heads.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType TypeEq EnvWF Subst)

variable {ζ : Sigs}

/-! ## The fragment and the bindings -/

/-! ## Spines -/

/-- Two substitutions are pointwise definitionally equal in `Γ`. -/
def SubstConv (E : Env ζ) {ℓ m n : Nat} (Γ : Ctx ζ ℓ 0 n) (σ σ' : Subst ζ ℓ m n) : Prop :=
  ∀ i, ∃ A, E[Γ] ⊢ σ i ≡ σ' i : A

theorem SubstConv.lift {E : Env ζ} {ℓ m n : Nat} {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n}
    {σ σ' : Subst ζ ℓ m n} (hΓA : E[Γ.snoc A] ⊢ ok) (h : SubstConv E Γ σ σ') :
    SubstConv E (Γ.snoc A) σ.lift σ'.lift := by
  intro i
  cases i using Fin.lastCases with
  | last => rw [Subst.lift_last, Subst.lift_last]; exact ⟨_, hΓA.var (Fin.last n)⟩
  | cast j =>
    rw [Subst.lift_castSucc, Subst.lift_castSucc]
    obtain ⟨A', h'⟩ := h j
    exact ⟨_, h'.wk A⟩

theorem SubstConv.extend {E : Env ζ} {ℓ m n : Nat} {Γ : Ctx ζ ℓ 0 n} {σ σ' : Subst ζ ℓ m n}
    {v v' A : Expr ζ ℓ n} (h : SubstConv E Γ σ σ') (hv : E[Γ] ⊢ v ≡ v' : A) :
    SubstConv E Γ (σ.extend v) (σ'.extend v') := by
  intro i
  cases i using Fin.lastCases with
  | last => rw [Subst.extend_last, Subst.extend_last]; exact ⟨_, hv⟩
  | cast j => rw [Subst.extend_castSucc, Subst.extend_castSucc]; exact h j

/-- The `TrM` term `t` is definitionally equal to the `TrX` term `x` under every substitution
pointwise equal to `σ`, at every type of the latter. -/
def ConvTo (E : Env ζ) {ℓ m n : Nat} (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) (x : Expr ζ ℓ m)
    (σ : Subst ζ ℓ m n) : Prop :=
  ∀ σ', E[Γ] ⊢ ok → SubstConv E Γ σ σ' → ∀ T, E[Γ] ⊢ x.subst σ' : T → E[Γ] ⊢ t ≡ x.subst σ' : T

theorem exists_list {α β : Type} {P : Nat → α → β → Prop} :
    ∀ (l : List α), (∀ (i : Nat) a, l[i]? = some a → ∃ b, P i a b) →
      ∃ L : List β, L.length = l.length ∧ ∀ (i : Nat) a b, l[i]? = some a → L[i]? = some b → P i a b
  | [], _ => ⟨[], rfl, fun _ _ _ h => by simp at h⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h 0 a rfl
    obtain ⟨L, hL, hP⟩ := exists_list (P := fun i => P (i + 1)) l (fun i a' ha => h (i + 1) a' ha)
    refine ⟨b :: L, by simp [hL], fun i a' b' ha hb' => ?_⟩
    cases i with
    | zero => simp at ha hb'; subst ha hb'; exact hb
    | succ i => exact hP i a' b' ha hb'

/-! ## The saturated heads -/

/-! ## The translation -/

end CLAccept
