module

public import MetaleanExt.StructSemantics.Constants
public import Metalean.Typing.Inversion

/-!
# Quotients

`QuotModel M` adds quotient codes to a structural model: for a code `A` of level `ℓ` and a
relation `r` on its elements, a code `quot A r` of level `ℓ` (the level of Lean's kernel, used by
`LeanModel`) and a code `quotM A r` of level `max 1 ℓ`, both decoding to `Quot r`. The values of
the quotient heads use `quotM`: Metalean's rule `Defeq.quotDF` types `Quot α r` with
`α : Sort l` in `Sort (max 1 l)`. The values of the quotient
heads (`quotSem`) are defined from it on values: `Quot.mk` through the decoding, `Quot.lift` by
`Quot.lift` in the metatheory when the function is compatible with the relation, and `Quot.ind`
has the value `none` (it is a proof).
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

/-- Quotient codes. -/
structure QuotModel (M : StructModel.{w}) where
  quot : {ℓ : Nat} → (A : M.U ℓ) → (M.El A → M.El A → Prop) → M.U ℓ
  quotEquiv : ∀ {ℓ : Nat} (A : M.U ℓ) (r : M.El A → M.El A → Prop), M.El (quot A r) ≃ Quot r
  quotM : {ℓ : Nat} → (A : M.U ℓ) → (M.El A → M.El A → Prop) → M.U (max 1 ℓ)
  quotEquivM : ∀ {ℓ : Nat} (A : M.U ℓ) (r : M.El A → M.El A → Prop), M.El (quotM A r) ≃ Quot r

namespace StructModel

variable (M : StructModel.{w})

/-- The relation on the elements of `A` that a value `r` of type `A → A → Prop` denotes. -/
def relOf (A : M.Ty) (r : M.Obj) (x y : M.Elt A) : Prop :=
  Nonempty (M.El (M.decodeAt 0 (M.app (M.app r (M.enc A x)) (M.enc A y))))

/-- An element of `A` that a member of `A` encodes. -/
noncomputable def toElt {o : M.Obj} {A : M.Ty} (h : M.Mem o A) : M.Elt A := Classical.choose h

theorem enc_toElt {o : M.Obj} {A : M.Ty} (h : M.Mem o A) : M.enc A (M.toElt h) = o :=
  Classical.choose_spec h

theorem toElt_enc {A : M.Ty} (x : M.Elt A) (h : M.Mem (M.enc A x) A) : M.toElt h = x :=
  M.enc_inj A (M.enc_toElt h)

end StructModel

variable {M : StructModel.{w}} (Q : QuotModel M)

namespace QuotModel

/-- The code of level `l` denoted by `α`. -/
noncomputable abbrev tyAt (l : Nat) (α : M.Obj) : M.Ty := ⟨l, M.decodeAt l α⟩

/-- The semantic quotient type. -/
noncomputable def quotTy (l : Nat) (α r : M.Obj) : M.Ty :=
  ⟨max 1 l, Q.quotM (M.decodeAt l α) (M.relOf (tyAt l α) r)⟩

open Classical in
/-- The values of the quotient heads. -/
noncomputable def quotSem : QuotSem M where
  quot l α r := M.tyVal (Q.quotTy l α r)
  quotMk l α r a :=
    if h : M.Mem a (tyAt l α) then
      M.enc (Q.quotTy l α r) ((Q.quotEquivM _ _).symm (Quot.mk _ (M.toElt h)))
    else none
  quotLift l₁ _ α r _ f _ q :=
    if hq : M.Mem q (Q.quotTy l₁ α r) then
      M.app f (M.enc (tyAt l₁ α) ((Q.quotEquivM _ _) (M.toElt hq)).out)
    else none
  quotInd _ _ _ _ _ _ := none

variable {Q}

theorem quotMk_mem {l : Nat} {α r a : M.Obj} (ha : M.Mem a (tyAt l α)) :
    M.Mem (Q.quotSem.quotMk l α r a) (Q.quotTy l α r) := by
  simp only [quotSem, dif_pos ha]
  exact ⟨_, rfl⟩

theorem quotMk_eq {l : Nat} {α r a : M.Obj} (ha : M.Mem a (tyAt l α)) :
    Q.quotSem.quotMk l α r a =
      M.enc (Q.quotTy l α r) ((Q.quotEquivM _ _).symm (Quot.mk _ (M.toElt ha))) := by
  simp only [quotSem, dif_pos ha]

/-- Every member of a quotient type is the class of a member. -/
theorem exists_quotMk {l : Nat} {α r q : M.Obj} (hq : M.Mem q (Q.quotTy l α r)) :
    ∃ a, ∃ ha : M.Mem a (tyAt l α), q = Q.quotSem.quotMk l α r a := by
  obtain ⟨x, hx⟩ := Quot.exists_rep ((Q.quotEquivM _ _) (M.toElt hq))
  have ha : M.Mem (M.enc (tyAt l α) x) (tyAt l α) := ⟨x, rfl⟩
  refine ⟨_, ha, ?_⟩
  rw [quotMk_eq ha, M.toElt_enc (A := tyAt l α) x ha, hx]
  erw [Equiv.symm_apply_apply, M.enc_toElt]

theorem quotLift_eq {l₁ l₂ : Nat} {α r β f h q : M.Obj} (hq : M.Mem q (Q.quotTy l₁ α r)) :
    Q.quotSem.quotLift l₁ l₂ α r β f h q =
      M.app f (M.enc (tyAt l₁ α) ((Q.quotEquivM _ _) (M.toElt hq)).out) := by
  simp only [quotSem, dif_pos hq]

/-- `Quot.lift` computes on classes when the function is compatible with the relation. -/
theorem quotLift_mk {l₁ l₂ : Nat} {α r β f h a : M.Obj} (ha : M.Mem a (tyAt l₁ α))
    (hc : ∀ x y, M.relOf (tyAt l₁ α) r x y →
      M.app f (M.enc (tyAt l₁ α) x) = M.app f (M.enc (tyAt l₁ α) y)) :
    Q.quotSem.quotLift l₁ l₂ α r β f h (Q.quotSem.quotMk l₁ α r a) = M.app f a := by
  have hq := quotMk_mem (Q := Q) (r := r) ha
  rw [quotLift_eq hq]
  have e : (Q.quotEquivM _ _) (M.toElt hq) = Quot.mk _ (M.toElt ha) := by
    have h1 : M.toElt hq = (Q.quotEquivM _ _).symm (Quot.mk _ (M.toElt ha)) :=
      M.enc_inj _ ((M.enc_toElt hq).trans (quotMk_eq ha))
    rw [h1]
    exact Equiv.apply_symm_apply _ _
  have hrel : Relation.EqvGen (M.relOf (tyAt l₁ α) r)
      ((Q.quotEquivM _ _) (M.toElt hq)).out (M.toElt ha) := by
    have := Quot.eqvGen_exact ((Quot.out_eq ((Q.quotEquivM _ _) (M.toElt hq))).trans e)
    exact this
  have key : ∀ x y, Relation.EqvGen (M.relOf (tyAt l₁ α) r) x y →
      M.app f (M.enc (tyAt l₁ α) x) = M.app f (M.enc (tyAt l₁ α) y) := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact hc x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [key _ _ hrel, M.enc_toElt ha]

end QuotModel

end Metalean.StructSemantics
