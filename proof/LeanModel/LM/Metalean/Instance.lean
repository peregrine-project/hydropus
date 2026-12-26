import LM.Interface
import NaturalModel.SetModel
import MetaleanExt.StructSemantics.IWBound

/-!
# Metalean's set model as an instance of `LM.LeanModel`

Metalean interprets `Sort ℓ` by the set `S_ ℓ` (`S_ 0 = {falsum, verum}`, `S_ (k + 1) = U_ k`,
the von Neumann stage `V_ κ_k` at the `k`-th inaccessible `κ_k` of Metalean's tower
`Cardinal.inaccessible`). `NaturalModel.SetModel.setModel` provides the fields of
`NaturalModel.LeanModel` (`Π`, `Σ`, truncation, equality, quotients, `Fin`, W-types). This file
provides the rest of `LM.LeanModel`:

* `somega`: `Ω`. A code of level `0` is `falsum` or `verum`, and is sent to whether it is
  inhabited; the inverse sends a proposition to `verum` or `falsum`.
* `SetChain`: a universe chain over the set model, the parameter of the instance. Its predicate
  `Small k` and the closure properties are those of the interface; its codes are members of
  `S_ (k + 1) = U_ k`.
* `metaleanModel C : LM.LeanModel` for every chain `C`.
* `cardChain`: one chain, `Small k X := #X < κ_k` (lifted), with codes the von Neumann ordinals
  (`Ordinal.toZFSet`) of the cardinal; its closure under indexed W-types at any index type is
  Metalean's `iwBound` at the lifted cardinal (`isInaccessible_lift`).
* `SetChain.small_iff`: in every chain over the set model, `Small k X ↔ #X < κ_k` (lifted). The
  chain's predicate is therefore determined by Metalean's tower; the codes are the parameter.

The encodings of Metalean (proofs as members of `verum`, Aczel's function sets, squash) stay in
the fields of `setModel`; no field of the interface mentions them.
-/

namespace LM.SetInst

open ZFSet NaturalModel.SetModel Cardinal
open Metalean.StructSemantics (IW IWBound iwBound)

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-! ## `Ω` -/

open Classical in
/-- The code of a proposition: `verum` or `falsum`. -/
noncomputable def propCode (p : Prop) : SU.{u} 0 :=
  ⟨if p then verum else falsum, by
    by_cases hp : p
    · simp only [hp, ite_true]; exact verum_mem_sort
    · simp only [hp, ite_false]; exact falsum_mem_truth⟩

theorem propCode_val_pos {p : Prop} (hp : p) : (propCode.{u} p).1 = verum := by
  simp [propCode, hp]

theorem propCode_val_neg {p : Prop} (hp : ¬ p) : (propCode.{u} p).1 = falsum := by
  simp [propCode, hp]

theorem nonempty_iff_eq_verum (A : SU.{u} 0) : Nonempty (SEl A) ↔ A.1 = verum := by
  constructor
  · rintro ⟨z, hz⟩
    exact eq_verum_of_mem A.2 hz
  · intro h
    exact ⟨⟨proof, h ▸ proof_mem_verum⟩⟩

theorem nonempty_propCode (p : Prop) : Nonempty (SEl (propCode.{u} p)) ↔ p := by
  rw [nonempty_iff_eq_verum]
  by_cases hp : p
  · rw [propCode_val_pos hp]
    exact iff_of_true rfl hp
  · rw [propCode_val_neg hp]
    exact iff_of_false falsum_ne_verum hp

/-- **`Ω` of the set model**: a code of level `0` is determined by whether it is inhabited. -/
noncomputable def somega : SU.{u} 0 ≃ ULift.{u + 1} Prop where
  toFun A := ⟨Nonempty (SEl A)⟩
  invFun p := propCode p.down
  left_inv A := by
    apply Subtype.ext
    change (propCode (Nonempty (SEl A))).1 = A.1
    rcases mem_truth.mp A.2 with h | h
    · have hn : ¬ Nonempty (SEl A) := by
        rw [nonempty_iff_eq_verum, h]
        exact falsum_ne_verum
      rw [propCode_val_neg hn, h]
    · rw [propCode_val_pos ((nonempty_iff_eq_verum A).mpr h), h]
  right_inv p := by
    cases p with
    | up p => exact congrArg ULift.up (propext (nonempty_propCode p))

theorem somega_spec (p : SU.{u} 0) : Nonempty (SEl p) ↔ (somega p).down := Iff.rfl

/-! ## Universe chains over the set model -/

/-- **A universe chain over Metalean's set model**: the parameter of the instance. The fields
are those of `LM.LeanModel` that concern the chain; the codes of level `k + 1` are members of
`S_ (k + 1) = U_ k`. -/
structure SetChain where
  Small : Nat → Type (u + 1) → Prop
  small_el : ∀ {ℓ k : Nat}, ℓ ≤ k + 1 → ∀ A : SU.{u} ℓ, Small k (SEl A)
  small_ofInjective : ∀ {k : Nat} {X Y : Type (u + 1)} (f : X → Y), Function.Injective f →
    Small k Y → Small k X
  small_sigma : ∀ {k : Nat} {X : Type (u + 1)} {Y : X → Type (u + 1)}, Small k X →
    (∀ x, Small k (Y x)) → Small k (Σ x, Y x)
  small_punit : ∀ k : Nat, Small k PUnit
  small_fin : ∀ k n : Nat, Small k (ULift (Fin n))
  small_iw : ∀ {k : Nat} {X : Type (u + 1)} {A : X → Type (u + 1)}
    {B : (x : X) → A x → Type (u + 1)} {src : (x : X) → (a : A x) → B x a → X},
    (∀ x, Small k (A x)) → (∀ x a, Small k (B x a)) → ∀ x, Small k (IW A B src x)
  code : ∀ {k : Nat} {X : Type (u + 1)}, Small k X → SU.{u} (k + 1)
  codeEquiv : ∀ {k : Nat} {X : Type (u + 1)} (h : Small k X), SEl (code h) ≃ X

/-! ## The instance -/

/-- **Metalean's set model as an `LM.LeanModel`**, at the universe chain `C`. -/
noncomputable def metaleanModel (C : SetChain.{u}) : LM.LeanModel.{u + 1} where
  toLeanModel := setModel.{u}
  omega := somega
  omega_spec := somega_spec
  Small := C.Small
  small_el := C.small_el
  small_ofInjective := C.small_ofInjective
  small_sigma := C.small_sigma
  small_punit := C.small_punit
  small_fin := C.small_fin
  small_iw := C.small_iw
  code := C.code
  codeEquiv := C.codeEquiv

theorem metaleanModel_toLeanModel (C : SetChain.{u}) :
    (metaleanModel C).toLeanModel = setModel.{u} := rfl

theorem metaleanModel_U (C : SetChain.{u}) (ℓ : Nat) :
    (metaleanModel C).U ℓ = {A : ZFSet.{u} // A ∈ S_ ℓ} := rfl

theorem metaleanModel_El (C : SetChain.{u}) {ℓ : Nat} (A : (metaleanModel C).U ℓ) :
    (metaleanModel C).El A = ↥A.1 := rfl

/-! ## Cardinals of the stages -/

/-- The cardinal of the stage `U_ k`, lifted to the universe of the decodings. -/
noncomputable abbrev kappa (k : Nat) : Cardinal.{u + 1} := lift.{u + 1} (inaccessible.{u} k)

/-- The lift of an inaccessible cardinal is inaccessible. -/
theorem isInaccessible_lift {κ : Cardinal.{u}} (h : κ.IsInaccessible) :
    (lift.{u + 1} κ).IsInaccessible := by
  rw [isInaccessible_def] at h ⊢
  obtain ⟨h0, hr, hs⟩ := h
  refine ⟨by simpa using h0, isRegular_lift_iff.mpr hr, ⟨?_, ?_⟩⟩
  · simpa using hs.ne_zero
  · intro x hx
    obtain ⟨y, rfl⟩ := mem_range_lift_of_le hx.le
    rw [← lift_two_power]
    exact lift_lt.mpr (hs.isStrongPrelimit (lift_lt.mp hx))

theorem kappa_isInaccessible (k : Nat) : (kappa.{u} k).IsInaccessible :=
  isInaccessible_lift (inaccessible_isInaccessible k)

/-- A member of `U_ k` has fewer than `κ_k` members. -/
theorem mk_lt_of_mem_type {k : Nat} {x : ZFSet.{u}} (hx : x ∈ U_ k) : #↥x < kappa k := by
  rw [cardinalMk_coe_sort]
  exact lift_lt.mpr (card_lt_of_mem_vonNeumann (inaccessible_isInaccessible k) hx)

/-- A type with fewer than `κ_k` elements is the type of members of a von Neumann ordinal
in `U_ k`. -/
theorem exists_mem_type_equiv {k : Nat} {X : Type (u + 1)} (hX : #X < kappa k) :
    ∃ A : ZFSet.{u}, A ∈ U_ k ∧ Nonempty (↥A ≃ X) := by
  obtain ⟨c, hc⟩ := mem_range_lift_of_le hX.le
  have hck : c < inaccessible k := by
    rw [← hc] at hX
    exact lift_lt.mp hX
  refine ⟨c.ord.toZFSet, ?_, ?_⟩
  · rw [type, mem_vonNeumann, Ordinal.rank_toZFSet]
    exact ord_lt_ord.mpr hck
  · apply Cardinal.eq.mp
    rw [cardinalMk_coe_sort, Ordinal.card_toZFSet, card_ord, hc]

/-! ## Every chain is the cardinal chain -/

/-- **In every chain over the set model, `Small k X` is `#X < κ_k`**: the codes of level
`k + 1` are the members of `U_ k`. -/
theorem SetChain.small_iff (C : SetChain.{u}) (k : Nat) (X : Type (u + 1)) :
    C.Small k X ↔ #X < kappa k := by
  constructor
  · intro h
    have e := C.codeEquiv h
    rw [← Cardinal.mk_congr e]
    exact mk_lt_of_mem_type (C.code h).2
  · intro h
    obtain ⟨A, hA, ⟨e⟩⟩ := exists_mem_type_equiv h
    have hs : C.Small k (SEl (⟨A, hA⟩ : SU.{u} (k + 1))) := C.small_el le_rfl _
    exact C.small_ofInjective e.symm e.symm.injective hs

/-! ## The cardinal chain -/

/-- `IWBound` at `κ_k`, from Metalean's `iwBound`. -/
theorem iwBound_kappa (k : Nat) : IWBound (kappa.{u} k) := iwBound (kappa_isInaccessible k)

/-- **The cardinal chain**: `Small k X := #X < κ_k`, coded by von Neumann ordinals. -/
noncomputable def cardChain : SetChain.{u} where
  Small k X := #X < kappa k
  small_el {ℓ k} h A := mk_lt_of_mem_type (mem_type_of_sort h A.2)
  small_ofInjective _ hf hY := (Cardinal.mk_le_of_injective hf).trans_lt hY
  small_sigma {k} {X} {Y} hX hY := by
    rw [Cardinal.mk_sigma]
    exact Cardinal.sum_lt_lift_of_isRegular (kappa_isInaccessible k).isRegular
      (by rw [Cardinal.lift_id]; exact hX) hY
  small_punit k := (lt_aleph0_of_finite _).trans (kappa_isInaccessible k).aleph0_lt
  small_fin k _ := (lt_aleph0_of_finite _).trans (kappa_isInaccessible k).aleph0_lt
  small_iw hA hB x := iwBound_kappa _ hA hB x
  code {k} {X} h := ⟨Classical.choose (exists_mem_type_equiv h),
    (Classical.choose_spec (exists_mem_type_equiv h)).1⟩
  codeEquiv {k} {X} h := (Classical.choose_spec (exists_mem_type_equiv h)).2.some

/-- **Metalean's set model at the cardinal chain.** -/
noncomputable abbrev metaleanModel' : LM.LeanModel.{u + 1} := metaleanModel cardChain.{u}

theorem metaleanModel'_small (k : Nat) (X : Type (u + 1)) :
    metaleanModel'.{u}.Small k X ↔ #X < lift.{u + 1} (inaccessible.{u} k) := Iff.rfl

end LM.SetInst
