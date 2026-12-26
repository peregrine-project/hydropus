import NaturalModel.SetCodes
import Metalean.SetTheory.Cardinal.Inaccessible
import Metalean.SetTheory.ZFC.VonNeumann

/-!
# W-types in Metalean's set model

For an indexed polynomial `P` whose codes lie in Metalean's universes `S_ ℓ` (its notation
for `ZFSet.sort ℓ`) for levels `ℓ ≤ k + 1`, a tree of
PolyFun's indexed W-type `IPFunctor.W P.toIPF i` is encoded as a set: the tree `mk a f` is the
pair of the shape `a` and Aczel's function `λ b ∈ B i a. enc (f b)` (`enc`). The encoding is
injective (`enc_injective`) and lands in `U_ k` (`enc_mem`). There are fewer trees at
index `i` than the `k`-th inaccessible cardinal, since they embed into a W-type of small shapes
and arities (`card_lt`, Metalean's `IsInaccessible.wType_lt`), so the range of the encoding is
an element of `U_ k = S_ (k + 1)` (`wset_mem`). It is the code of the W-type, and its members
are the trees (`wsetEquiv`).
-/

namespace NaturalModel.SetModel

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

instance smallSEl {ℓ : Nat} (A : SU.{u} ℓ) : Small.{u} (SEl A) := ZFSet.small_coe A.1

variable {k : Nat} (P : IPoly (fun ℓ (A : SU.{u} ℓ) => SEl A) k)

theorem I_mem : P.I.1 ∈ U_ k := mem_type_of_sort P.hI P.I.2

theorem A_mem (i : SEl P.I) : (P.A i).1 ∈ U_ k := mem_type_of_sort P.hA (P.A i).2

theorem B_mem (i : SEl P.I) (a : SEl (P.A i)) : (P.B i a).1 ∈ U_ k :=
  mem_type_of_sort P.hB (P.B i a).2

/-! ## The encoding of trees -/

/-- The encoding of a tree as a set. -/
noncomputable def enc : {i : SEl P.I} → IPFunctor.W P.toIPF i → ZFSet.{u}
  | _, .mk (i := i) a f => pair a.1 (Aczel.lam (P.B i a).1 (ext (P.B i a) fun b => enc (f b)))

theorem enc_mk {i : SEl P.I} (a : P.toIPF.A i)
    (f : (b : P.toIPF.B i a) → IPFunctor.W P.toIPF (P.toIPF.src i a b)) :
    enc P (.mk (P := P.toIPF) a f) =
      pair a.1 (Aczel.lam (P.B i a).1 (ext (P.B i a) fun b => enc P (f b))) := rfl

theorem enc_mem {i : SEl P.I} (w : IPFunctor.W P.toIPF i) : enc P w ∈ U_ k := by
  induction w with
  | @mk i a f ih =>
    rw [enc_mk]
    refine pair_mem_type (mem_type_of_mem (A_mem P i) a.2) (lam_mem_type (B_mem P i a) ?_)
    intro x hx
    rw [ext_mem _ _ hx]
    exact ih _

theorem enc_injective {i : SEl P.I} : Function.Injective (enc P (i := i)) := by
  intro w
  induction w with
  | @mk i a f ih =>
    intro w' h
    cases w' with
    | mk a' f' =>
      rw [enc_mk, enc_mk] at h
      obtain ⟨ha, hl⟩ := pair_inj.mp h
      have : a = a' := Subtype.ext ha
      subst this
      congr 1
      funext b
      apply ih b
      have hb := congrArg (fun F => Aczel.app F b.1) hl
      simp only [Aczel.app_lam b.2, ext_mem _ _ b.2] at hb
      exact hb

/-! ## Cardinality -/

/-- Shapes with their index. -/
abbrev Shape : Type (u + 1) := Σ j : SEl P.I, SEl (P.A j)

/-- The arities of a shape. -/
abbrev Arity (s : Shape P) : Type (u + 1) := SEl (P.B s.1 s.2)

/-- Arities over the shrunk shapes. -/
abbrev Arity₀ (s : Shrink.{u} (Shape P)) : Type u :=
  Shrink.{u} (Arity P ((equivShrink (Shape P)).symm s))

theorem arity_cast (s : Shape P) :
    Arity P ((equivShrink (Shape P)).symm (equivShrink (Shape P) s)) = Arity P s :=
  congrArg (Arity P) ((equivShrink (Shape P)).symm_apply_apply s)

/-- The trees as trees of a W-type in `Type u`. -/
noncomputable def toW : {i : SEl P.I} → IPFunctor.W P.toIPF i → WType (Arity₀ P)
  | _, .mk (i := i) a f => WType.mk (equivShrink (Shape P) ⟨i, a⟩) fun b' =>
      toW (f (cast (arity_cast P ⟨i, a⟩) ((equivShrink _).symm b')))

theorem castShrink {X Y : Type (u + 1)} [Small.{u} X] (h : X = Y) (y : Y) :
    cast h ((equivShrink X).symm (equivShrink X (cast h.symm y))) = y := by
  subst h
  simp

theorem toW_injective {i : SEl P.I} : Function.Injective (toW P (i := i)) := by
  intro w
  induction w with
  | @mk i a f ih =>
    intro w' h
    cases w' with
    | mk a' f' =>
      simp only [toW] at h
      injection h with h1 h2
      have hs := (equivShrink (Shape P)).injective h1
      have ha : a = a' := eq_of_heq (Sigma.mk.inj hs).2
      subst ha
      have h2' := eq_of_heq h2
      congr 1
      funext b
      apply ih b
      have hb := congrFun h2' (equivShrink _ (cast (arity_cast P ⟨i, a⟩).symm b))
      have hE := castShrink (arity_cast P ⟨i, a⟩) b
      exact (congrArg (fun x => toW P (f x)) hE).symm.trans
        (hb.trans (congrArg (fun x => toW P (f' x)) hE))

instance smallW (i : SEl P.I) : Small.{u} (IPFunctor.W P.toIPF i) :=
  small_of_injective (toW_injective P)

theorem card_shape_lt :
    Cardinal.mk (Shrink.{u} (Shape P)) < Cardinal.inaccessible.{u} k := by
  have hS : (ssig P.I P.A).1 ∈ U_ k :=
    mem_type_of_sort (by have := P.hI; have := P.hA; omega) (ssig P.I P.A).2
  have hc := card_lt_of_mem_vonNeumann (Cardinal.inaccessible_isInaccessible k) hS
  refine lt_of_eq_of_lt ?_ hc
  exact Cardinal.mk_congr ((equivShrink _).symm.trans ((ssigEquiv P.I P.A).symm.trans
    (equivShrink _)))

theorem card_arity_lt (s : Shrink.{u} (Shape P)) :
    Cardinal.mk (Arity₀ P s) < Cardinal.inaccessible.{u} k :=
  card_lt_of_mem_vonNeumann (Cardinal.inaccessible_isInaccessible k) (B_mem P _ _)

theorem card_lt (i : SEl P.I) :
    Cardinal.mk (Shrink.{u} (IPFunctor.W P.toIPF i)) < Cardinal.inaccessible.{u} k := by
  refine lt_of_le_of_lt ?_ ((Cardinal.inaccessible_isInaccessible k).wType_lt
    (card_shape_lt P) (card_arity_lt P))
  exact Cardinal.mk_le_of_injective (f := fun x => toW P ((equivShrink _).symm x))
    fun x y h => (equivShrink _).symm.injective (toW_injective P h)

/-! ## The W-set -/

/-- The set of encoded trees at index `i`. -/
noncomputable def wset (i : SEl P.I) : ZFSet.{u} := range (enc P (i := i))

theorem wset_mem (i : SEl P.I) : wset P i ∈ U_ k :=
  range_mem_type (card_lt P i) (enc_mem P)

/-- The members of the W-set are the trees. -/
noncomputable def wsetEquiv (i : SEl P.I) : ↥(wset P i) ≃ IPFunctor.W P.toIPF i where
  toFun x := Classical.choose (mem_range.mp x.2)
  invFun w := ⟨enc P w, mem_range_self w⟩
  left_inv x := Subtype.ext (Classical.choose_spec (mem_range.mp x.2))
  right_inv w := enc_injective P (Classical.choose_spec (mem_range.mp (mem_range_self w)))

end NaturalModel.SetModel
