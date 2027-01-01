import NaturalModel.Er.FundEr
import NaturalModel.Struct3.OracleLvl
import EraseProof.Spec

/-!
# The oracle for arities

* `arityC_of_isArity`: a type that is convertible to `Π Δ, Sort u` (`EraseProof.IsArity`) denotes an
  arity of the model (`ArityC`).
* `canonTy E`: the oracle that says "yes" at the terms that have such a type. `canonTy_ok`: it is
  correct (`TyOK`) over every model of the environment. `canonTy_iff_of_typed`: it is also complete.
* `erasable_oracles`: `canonPf E` and `canonTy E` together say "yes" exactly at the terms that are
  erasable in the sense of MetaRocq (`EraseProof.IsErasable`).
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3

universe u

variable {ζ : Sigs}

/-- `Sort u` under `Π`s. -/
inductive SynArity {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Prop
  | sort {n : Nat} (u : Level ℓ) : SynArity (n := n) (.sort u)
  | forallE {n : Nat} (A : Expr ζ ℓ n) {B : Expr ζ ℓ (n + 1)} : SynArity B → SynArity (.forallE A B)

theorem synArity_pi {ℓ n m : Nat} (Δ : Ctx ζ ℓ n m) {b : Expr ζ ℓ m} (h : SynArity b) :
    SynArity (Ctx.pi b Δ) := by
  induction Δ with
  | nil => exact h
  | snoc Δ t ih => exact ih (.forallE t h)

variable {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M}

/-- A typed `Π … , Sort u` is no proposition. -/
theorem level_of_syn (hE : EnvWF E) {n : Nat} {T : Expr ζ 0 n} (h : SynArity T) :
    ∀ {Γ : Ctx ζ 0 0 n} {l : Level 0}, E[Γ] ⊢ ok → E[Γ] ⊢ T : .sort l → l.eval ν0 ≠ 0 := by
  induction h with
  | sort u =>
    intro Γ l hΓ hT
    rw [TypeEq.sort_inj hE hΓ (Defeq.sort_inv hT), Level.eval_succ]
    exact Nat.succ_ne_zero _
  | @forallE n A B _ ih =>
    intro Γ l hΓ hT
    obtain ⟨l₁, l₂, hA, hB, hl⟩ := hT.forallE_ty_inv
    have h2 := ih (hΓ.snoc ⟨_, hA⟩) hB
    rw [TypeEq.sort_inj hE hΓ hl, Level.eval_imax, Nat.imax_eq_max h2]
    unfold Nat.max
    omega

/-- A typed `Π … , Sort u` denotes an arity of the model. -/
theorem arityC_of_syn (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {T : Expr ζ 0 n}
    (h : SynArity T) : ∀ {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ok → (E[Γ] ⊢ T typ) →
      ∀ γ, CtxVal E M H ν0 Γ γ → ArityC (M.decode (den E M H ν0 Γ T γ)).2 := by
  induction h with
  | sort u =>
    intro Γ _ _ γ _
    rw [den_sort, decode_sortVal]
    exact .univ _
  | @forallE n A B hB ih =>
    intro Γ hΓ hT γ hγ
    obtain ⟨l, hT⟩ := hT
    obtain ⟨l₁, l₂, hA, hB', -⟩ := hT.forallE_ty_inv
    have hΓA : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨_, hA⟩
    rw [den_forallE_eq hE hΓA hB', M.decode_tyVal]
    refine .pi _ _ (level_of_syn hE hB hΓA hB') fun x => ?_
    have := ih hΓA ⟨_, hB'⟩ _ (ctxVal_snoc hγ x)
    rw [decode_of_typ hE HS hΓA hB' (ctxVal_snoc hγ x)] at this
    exact this

/-- **A type that is an arity up to conversion denotes an arity.** -/
theorem arityC_of_isArity (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {T : Expr ζ 0 n} (h : IsArity E Γ T) (γ : Fin n → M.Obj)
    (hγ : CtxVal E M H ν0 Γ γ) : ArityC (M.decode (den E M H ν0 Γ T γ)).2 := by
  obtain ⟨k, Δ, u, hT⟩ := h
  rw [den_of_typeEq hE HS hΓ hT hγ]
  exact arityC_of_syn hE HS (synArity_pi Δ (.sort u)) hΓ hT.right γ hγ

/-! ## The oracle -/

open Classical in
variable (E) in
/-- **The oracle for arities**: "yes" at the terms that have an arity as a type, in a well-formed
context. -/
noncomputable def canonTy : ProofOracle ζ :=
  fun Γ e => decide ((E[Γ] ⊢ ok) ∧ ∃ T, E[Γ] ⊢ e : T ∧ IsArity E Γ T)

theorem canonTy_iff {n : Nat} {Γ : Ctx ζ 0 0 n} {e : Expr ζ 0 n} :
    canonTy E Γ e = true ↔ (E[Γ] ⊢ ok) ∧ ∃ T, E[Γ] ⊢ e : T ∧ IsArity E Γ T := by simp [canonTy]

theorem isArity_typeEq {n : Nat} {Γ : Ctx ζ 0 0 n} {T T' : Expr ζ 0 n}
    (h : E[Γ] ⊢ T' ≡ T typ) (hT : IsArity E Γ T) : IsArity E Γ T' := by
  obtain ⟨k, Δ, u, hT⟩ := hT
  exact ⟨k, Δ, u, h.trans hT⟩

/-- The answer at one type of the term is the answer at every type. -/
theorem canonTy_iff_of_typed (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {e T : Expr ζ 0 n} (he : E[Γ] ⊢ e : T) : canonTy E Γ e = true ↔ IsArity E Γ T :=
  canonTy_iff.trans
    ⟨fun ⟨_, _, h, hA⟩ => isArity_typeEq (Defeq.uniqTy hE hΓ he h) hA, fun h => ⟨hΓ, T, he, h⟩⟩

/-- **`canonTy E` is correct.** -/
theorem canonTy_ok (hE : EnvWF E) (HS : HeadSound E M H ν0) : TyOK E H (canonTy E) := by
  intro n Γ e T hy he γ hγ
  have hΓ := (canonTy_iff.1 hy).1
  exact arityC_of_isArity hE HS hΓ ((canonTy_iff_of_typed hE hΓ he).1 hy) γ hγ

/-- A level without parameters that is `0` is the level `zero`. -/
theorem level_eq_zero {l : Level 0} (h : l.eval ν0 = 0) : l = .zero := by
  refine Level.ext fun ν => ?_
  rw [Subsingleton.elim ν ν0, h]
  simp

/-- **`canonPf` and `canonTy` say "yes" exactly at the erasable terms.** -/
theorem erasable_oracles (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {e : Expr ζ 0 n} (he : ∃ T, E[Γ] ⊢ e : T) :
    (canonPf E Γ e || canonTy E Γ e) = true ↔ IsErasable E Γ e := by
  rw [Bool.or_eq_true, canonTy_iff]
  constructor
  · rintro (h | ⟨-, T, h, hA⟩)
    · obtain ⟨T, he⟩ := he
      obtain ⟨l, hT⟩ := he.regular
      have h0 := (canonPf_ok hE _ _ _ _ hΓ he hT).1 h
      rw [level_eq_zero h0] at hT
      exact ⟨T, he, .inr hT⟩
    · exact ⟨T, h, .inl hA⟩
  · rintro ⟨T, h, hA | hP⟩
    · exact .inr ⟨hΓ, T, h, hA⟩
    · exact .inl ((canonPf_ok hE _ _ _ _ hΓ h hP).2 (by simp))

end NaturalModel.E4
