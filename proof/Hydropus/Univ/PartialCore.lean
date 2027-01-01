import Hydropus.Univ.PartialTransport
import MetaleanExt.StructSemantics.Model

/-!
# Structural set models with universes at some levels only

`Pm.….StructModel` is `StructModel` with a predicate `Good` on levels: the code `univ ℓ` decodes to the codes of level `ℓ` only if `ℓ` is good, and
is empty otherwise.

A type of level `ℓ` still has a value, for each `ℓ`: an element of the universe if `ℓ` is good, and else the type itself. So
* a value determines its type at each level (`tyVal_inj`);
* a member of a sort is the value of a type at each level (`mem_univ_iff.mp`);
* the value of a type is a member of its sort **at the good levels** (`tyVal_mem_univ`). This is the only law with a condition.

The names are those of the original with the prefix `Pm`, so that `partial_transport` finds them. The laws that need no new proof are copied.
-/

set_option autoImplicit false

universe w

open Metalean.StructSemantics (PiData)

namespace Pm

namespace Metalean.StructSemantics

/-- **A structural model with universes at the levels `Good`.** -/
structure ModelCore : Type (w + 1) where
  U : Nat → Type w
  El : {ℓ : Nat} → U ℓ → Type w
  Good : Nat → Prop
  good_zero : Good 0
  univ : (ℓ : Nat) → U (ℓ + 1)
  univEquiv : (ℓ : Nat) → Good ℓ → (El (univ ℓ) ≃ U ℓ)
  univ_empty : (ℓ : Nat) → ¬ Good ℓ → IsEmpty (El (univ ℓ))
  pi : {ℓ ℓ' : Nat} → (A : U ℓ) → (El A → U ℓ') → U (Nat.imax ℓ ℓ')
  piEquiv : {ℓ ℓ' : Nat} → (A : U ℓ) → (B : El A → U ℓ') → El (pi A B) ≃ ∀ x, El (B x)
  prop_subsingleton : ∀ p : U 0, Subsingleton (El p)
  propEquiv : U 0 ≃ ULift.{w} Prop
  prop_nonempty_iff : ∀ p : U 0, Nonempty (El p) ↔ (propEquiv p).down
  pi_inj : ∀ d₁ d₂ : PiData U El, d₁.l₂ ≠ 0 → d₂.l₂ ≠ 0 →
    (⟨_, pi d₁.A d₁.B⟩ : Σ n, U n) = ⟨_, pi d₂.A d₂.B⟩ → d₁ = d₂

@[reducible] def StructModel : Type (w + 1) := ModelCore.{w}

namespace StructModel
variable (M : StructModel.{w})

@[reducible] def toModelCore : ModelCore.{w} := M
@[reducible] def propEquiv : M.U 0 ≃ ULift.{w} Prop := ModelCore.propEquiv M
theorem prop_nonempty_iff (p : M.U 0) : Nonempty (M.El p) ↔ (M.propEquiv p).down := ModelCore.prop_nonempty_iff M p
theorem pi_inj (d₁ d₂ : PiData M.U M.El) (h₁ : d₁.l₂ ≠ 0) (h₂ : d₂.l₂ ≠ 0)
    (h : (⟨_, M.pi d₁.A d₁.B⟩ : Σ n, M.U n) = ⟨_, M.pi d₂.A d₂.B⟩) : d₁ = d₂ := ModelCore.pi_inj M d₁ d₂ h₁ h₂ h

end StructModel
end Metalean.StructSemantics

open Pm.Metalean.StructSemantics

/-- The data of a value: an element of a type, or a type of a level without a universe. -/
abbrev Pay (M : ModelCore.{w}) : Type w := (Σ ℓ : Nat, Σ c : M.U ℓ, M.El c) ⊕ Σ ℓ : Nat, M.U ℓ
@[reducible] def Pay.mk (M : ModelCore.{w}) (ℓ : Nat) (x : Σ c : M.U ℓ, M.El c) : Pay M := .inl ⟨ℓ, x⟩

end Pm

partial_transport Metalean.StructSemantics.ModelCore.Ty Metalean.StructSemantics.ModelCore.Elt
  Metalean.StructSemantics.ModelCore.Obj Metalean.StructSemantics.ModelCore.enc Metalean.StructSemantics.ModelCore.Mem
  Metalean.StructSemantics.ModelCore.enc_zero Metalean.StructSemantics.ModelCore.enc_ne_zero

namespace Pm.Metalean.StructSemantics.ModelCore

variable (M : ModelCore.{w})

theorem enc_inj (A : M.Ty) {x y : M.Elt A} (h : M.enc A x = M.enc A y) : x = y := by
  obtain ⟨l, c⟩ := A
  by_cases hl : l = 0
  · subst hl
    exact (M.prop_subsingleton c).elim x y
  · rw [M.enc_ne_zero hl, M.enc_ne_zero hl] at h
    exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (Option.some.inj h))).2)).2

open Classical in
/-- The value of a semantic type. -/
noncomputable def tyVal (A : M.Ty) : M.Obj :=
  if h : M.Good A.1 then M.enc ⟨A.1 + 1, M.univ A.1⟩ ((M.univEquiv A.1 h).symm A.2) else some (.inr A)

/-- **A value determines its type, at every level.** -/
theorem tyVal_inj {A B : M.Ty} (h : M.tyVal A = M.tyVal B) : A = B := by
  obtain ⟨l, c⟩ := A
  obtain ⟨l', c'⟩ := B
  unfold tyVal at h
  split at h <;> split at h
  · rename_i h1 h2
    have h3 := Sigma.mk.inj_iff.1 (Sum.inl.inj (Option.some.inj h))
    obtain rfl : l = l' := Nat.succ.inj h3.1
    exact congrArg (Sigma.mk l) ((M.univEquiv l h1).symm.injective (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h3.2)).2))
  · cases Option.some.inj h
  · cases Option.some.inj h
  · exact Sum.inr.inj (Option.some.inj h)

/-- **A member of a sort is the value of a type, at every level.** -/
theorem mem_univ_iff.mp {o : M.Obj} {l : Nat} (h : M.Mem o ⟨l + 1, M.univ l⟩) : ∃ c, o = M.tyVal ⟨l, c⟩ := by
  obtain ⟨x, rfl⟩ := h
  by_cases hg : M.Good l
  · exact ⟨M.univEquiv l hg x, by simp [tyVal, hg]⟩
  · exact ((M.univ_empty l hg).false x).elim

/-- **The value of a type is a member of its sort, at the good levels.** -/
theorem tyVal_mem_univ {l : Nat} (hg : M.Good l) (c : M.U l) : M.Mem (M.tyVal ⟨l, c⟩) ⟨l + 1, M.univ l⟩ :=
  ⟨(M.univEquiv l hg).symm c, by simp [tyVal, hg]⟩

/-- At the other levels no type is in its sort. -/
theorem not_mem_univ {l : Nat} (hg : ¬ M.Good l) (o : M.Obj) : ¬ M.Mem o ⟨l + 1, M.univ l⟩ :=
  fun ⟨x, _⟩ => (M.univ_empty l hg).false x

end Pm.Metalean.StructSemantics.ModelCore

partial_transport Metalean.StructSemantics.ModelCore.piTy_ne_zero Metalean.StructSemantics.ModelCore.app
  Metalean.StructSemantics.ModelCore.lam Metalean.StructSemantics.ModelCore.piTy_zero

namespace Pm.Metalean.StructSemantics

theorem ModelCore.lam_eq (M : ModelCore.{w}) (A : M.Ty) {l : Nat} (hl : l ≠ 0) {body : M.Obj → M.Obj} (B : M.Elt A → M.U l)
    (g : ∀ x, M.El (B x)) (h : ∀ x, body (M.enc A x) = M.enc ⟨l, B x⟩ (g x)) :
    M.lam A l body = M.enc (M.piTy A l B) (M.piElt A l B g) := by
  have he : ∃ p : Σ B : M.Elt A → M.U l, ∀ x, M.El (B x),
      ∀ x, body (M.enc A x) = M.enc ⟨l, p.1 x⟩ (p.2 x) := ⟨⟨B, g⟩, h⟩
  have hp : he.choose = ⟨B, g⟩ := by
    have hc := he.choose_spec
    generalize he.choose = p at hc
    obtain ⟨b, k⟩ := p
    have hs := fun x => (hc x).symm.trans (h x)
    have hs' : ∀ x, (⟨b x, k x⟩ : Σ c : M.U l, M.El c) = ⟨B x, g x⟩ := fun x => by
      have := hs x
      rw [M.enc_ne_zero (A := ⟨l, b x⟩) hl, M.enc_ne_zero (A := ⟨l, B x⟩) hl] at this
      exact eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (Option.some.inj this))).2
    obtain rfl : b = B := funext fun x => congrArg Sigma.fst (hs' x)
    obtain rfl : k = g := funext fun x => eq_of_heq (Sigma.mk.inj_iff.1 (hs' x)).2
    rfl
  rw [lam, lamAux, ite_eq_right hl, dite_eq_left he, hp]

theorem StructModel.pi_enc_inj (M : ModelCore.{w}) {A A' : M.Ty} {l l' : Nat} (hl : l ≠ 0) (hl' : l' ≠ 0)
    {B : M.Elt A → M.U l} {B' : M.Elt A' → M.U l'} {g : ∀ x, M.El (B x)} {g' : ∀ x, M.El (B' x)}
    (h : M.enc (M.piTy A l B) (M.piElt A l B g) = M.enc (M.piTy A' l' B') (M.piElt A' l' B' g')) :
    A = A' ∧ l = l' ∧ HEq B B' ∧ HEq g g' := by
  rw [ModelCore.enc_ne_zero M (M.piTy_ne_zero A hl B), ModelCore.enc_ne_zero M (M.piTy_ne_zero A' hl' B')] at h
  have h1 := Sum.inl.inj (Option.some.inj h)
  have hs : (⟨_, M.pi A.2 B⟩ : Σ n, M.U n) = ⟨_, M.pi A'.2 B'⟩ := by
    have := congrArg (fun p : Σ ℓ : Nat, Σ c : M.U ℓ, M.El c => (⟨p.1, p.2.1⟩ : Σ n, M.U n)) h1
    simpa [ModelCore.piTy] using this
  have hd := M.pi_inj ⟨A.1, l, A.2, B⟩ ⟨A'.1, l', A'.2, B'⟩ hl hl' hs
  obtain ⟨a, c⟩ := A
  obtain ⟨a', c'⟩ := A'
  cases hd
  refine ⟨rfl, rfl, HEq.rfl, ?_⟩
  have h2 := Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)
  have h3 : M.piElt ⟨a, c⟩ l B g = M.piElt ⟨a, c⟩ l B g' := eq_of_heq h2.2
  exact heq_of_eq ((M.piEquiv c B).symm.injective h3)

end Pm.Metalean.StructSemantics

partial_transport Metalean.StructSemantics.StructModel.prop_ext Metalean.StructSemantics.StructModel.decode_tyVal
  Metalean.StructSemantics.StructModel.decodeAt_tyVal' Metalean.StructSemantics.StructModel.app_mem Metalean.StructSemantics.StructModel.beta
  Metalean.StructSemantics.StructModel.eta Metalean.StructSemantics.ModelCore.lam_mem Metalean.StructSemantics.ModelCore.lam_congr
  Metalean.StructSemantics.ModelCore.mem_piTy_zero Metalean.StructSemantics.ModelCore.proof_irrel
  Metalean.StructSemantics.ModelCore.piTy_ne_prop Metalean.StructSemantics.ModelCore.piTy_congr
