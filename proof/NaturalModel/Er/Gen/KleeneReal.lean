import NaturalModel.Er.Gen.CtorFree

/-!
# Kleene realizability of Lean elements, and the model

* `STy`, `STy.El`: finite types over types of data, and the Lean type of each.
* `Rz`: the λ□ values that realize a Lean element. The model does not occur in it.
* `DataM`: a Lean type of data in a structured model with realizers. `Den`: an object of the model is a Lean element, on realised arguments.
* `facts`, `lean_of_model`: a term that computes a realizer of an object computes one of each Lean element that the object is.

**Limits.** A type of data has an element (`DataM.dflt`), so `Empty` is none (`no_empty_data`). The Lean element of a term is unique at first
order only: a functional has other values at functions without a realizer (`rz_not_unique` in `Middle/E2E/RealUnique.lean`).
-/

set_option autoImplicit false

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev Final)
open NaturalModel.Struct3 NaturalModel.E4

namespace KleeneReal
universe u

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ))

/-- **A Lean type of data `X` in a model**, at the semantic type `A`: each `x : X` has a value, and `re x w` says that `w` is one of its
realizers. There are no other realised elements and no other realizers, and a realizer has one element. For a type without parameters `re x` holds
at one term. For `List Nat` it does not: the model leaves the parameters of a constructor open (`RGtG`, `Er/Gen/Blocks.lean`).
`dflt` excludes empty types; the functions of the model need a value at arguments without a realizer. -/
structure DataM (A : M.Ty) (X : Type) where
  re : X → LBTerm → Prop
  val : X → M.Obj
  dflt : X
  lvl : A.1 ≠ 0
  mem : ∀ x, M.Mem (val x) A
  real : ∀ x w, Val ρ w → re x w → S.RelO A (val x) w
  canon : ∀ o w, Val ρ w → S.RelO A o w → ∃ x, re x w ∧ o = val x
  val_inj : ∀ x y, val x = val y → x = y
  has : ∀ x, ∃ w, Val ρ w ∧ re x w
  re_inj : ∀ x y w, re x w → re y w → x = y

/-- The limit of `DataM`: an empty type is no type of data. -/
theorem no_empty_data (A : M.Ty) (D : DataM S A Empty) : False := D.dflt.elim

/-- Finite types over base types. -/
inductive STy (ι : Type) where
  | data (i : ι)
  | arr (σ τ : STy ι)

variable {ι : Type}

/-- **The Lean type.** -/
@[reducible] def STy.El (X : ι → Type) : STy ι → Type
  | .data i => X i
  | .arr σ τ => El X σ → El X τ

/-- **The realizers of a Lean element**: Kleene realizability over the realizers `re` of data. The model does not occur in it. -/
def Rz (ρ : RParams) {X : ι → Type} (re : ∀ i, X i → LBTerm → Prop) : (σ : STy ι) → σ.El X → LBTerm → Prop
  | .data i, x, w => re i x w
  | .arr σ τ, f, w => Val ρ w ∧ ∀ x v, Val ρ v → Rz ρ re σ x v → CompR ρ (Rz ρ re τ (f x)) (.app w v)

section model
variable {S} {X : ι → Type} {A : ι → M.Ty} (D : ∀ i, DataM S (A i) (X i))

/-- The semantic type. -/
def ty (A : ι → M.Ty) : STy ι → M.Ty
  | .data i => A i
  | .arr σ τ => M.piTy (ty A σ) (ty A τ).1 fun _ => (ty A τ).2

abbrev RzD (σ : STy ι) : σ.El X → LBTerm → Prop := Rz ρ (fun i => (D i).re) σ

/-- The element has a realizer. -/
def Has (σ : STy ι) (x : σ.El X) : Prop := ∃ v, Val ρ v ∧ RzD D σ x v

/-- **The object `o` of the model is the Lean element `x`**, on realised arguments. -/
def Den : (σ : STy ι) → σ.El X → M.Obj → Prop
  | .data i, x, o => o = (D i).val x
  | .arr σ τ, f, o => M.Mem o (ty A (.arr σ τ)) ∧ ∀ x a, Den σ x a → Has D σ x → Den τ (f x) (M.app o a)

include D in
theorem ty_lvl : ∀ σ : STy ι, (ty A σ).1 ≠ 0
  | .data i => (D i).lvl
  | .arr σ τ => M.piTy_ne_zero (ty A σ) (ty_lvl τ) _

theorem Den.mem : ∀ {σ : STy ι} {x : σ.El X} {o : M.Obj}, Den D σ x o → M.Mem o (ty A σ)
  | .data i, x, _, rfl => (D i).mem x
  | .arr _ _, _, _, h => h.1

/-- The relation of a function type, on objects. -/
theorem relO_arr {σ τ : STy ι} {o : M.Obj} {w : LBTerm} (hl : (ty A τ).1 ≠ 0) :
    S.RelO (ty A (.arr σ τ)) o w ↔ M.Mem o (ty A (.arr σ τ)) ∧ Val ρ w ∧
      ∀ a v, Val ρ v → S.RelO (ty A σ) a v → CompR ρ (S.RelO (ty A τ) (M.app o a)) (.app w v) := by
  have key : ∀ y : M.Elt (ty A (.arr σ τ)), ∀ x : M.Elt (ty A σ),
      M.app (M.enc (ty A (.arr σ τ)) y) (M.enc (ty A σ) x) = M.enc (ty A τ) (M.piEquiv _ _ y x) := by
    intro y x
    have hy : M.piElt (ty A σ) (ty A τ).1 (fun _ => (ty A τ).2) (M.piEquiv _ _ y) = y := (M.piEquiv _ _).symm_apply_apply y
    conv_lhs => rw [← hy]
    exact M.app_enc _ hl _ _ x
  constructor
  · intro h
    obtain ⟨y, rfl, hr⟩ := h
    obtain ⟨hv, hk⟩ := (S.rel_pi _ _ hl y w).1 hr
    refine ⟨⟨y, rfl⟩, hv, ?_⟩
    rintro _ v hvv ⟨x, rfl, hx⟩
    refine compR_mono ρ (fun r hr => ?_) (hk x v hvv hx)
    rw [key]
    exact S.relO_enc.2 hr
  · rintro ⟨⟨y, rfl⟩, hv, hk⟩
    refine ⟨y, rfl, (S.rel_pi _ _ hl y w).2 ⟨hv, fun x v hvv hx => ?_⟩⟩
    refine compR_mono ρ (fun r hr => ?_) (hk _ v hvv ⟨x, rfl, hx⟩)
    rw [key] at hr
    exact S.relO_enc.1 hr

/-- A computation with two properties. -/
theorem CompR.get {R : LBTerm → Prop} {t : LBTerm} (h : CompR ρ R t) : ∃ w, Ev ρ t w ∧ Val ρ w ∧ R w :=
  let ⟨w, hw⟩ := h.1; ⟨w, hw, h.2 w hw⟩

/-- **Four facts by one induction** on the type.
1. An object that is the element `x` has the realizers of `x`.
2. Two elements with a common realizer are the same object.
3. Two objects with a common realizer are the same element.
4. A realised element is an object; a realised object is an element. -/
theorem facts : ∀ σ : STy ι,
    (∀ x o w, Den D σ x o → Val ρ w → (S.RelO (ty A σ) o w ↔ RzD D σ x w)) ∧
    (∀ x x' w o, Val ρ w → RzD D σ x w → RzD D σ x' w → Den D σ x o → Den D σ x' o) ∧
    (∀ x o o' w, Val ρ w → S.RelO (ty A σ) o w → S.RelO (ty A σ) o' w → Den D σ x o → Den D σ x o') ∧
    (∀ x, Has D σ x → ∃ o, Den D σ x o) ∧ (∀ o w, Val ρ w → S.RelO (ty A σ) o w → ∃ x, Den D σ x o) ∧ ∃ o, M.Mem o (ty A σ)
  | .data i => by
    refine ⟨?_, ?_, ?_, fun x _ => ⟨_, rfl⟩, ?_, ⟨_, (D i).mem (D i).dflt⟩⟩
    · rintro x o w rfl hw
      constructor
      · intro h
        obtain ⟨x', h1, h'⟩ := (D i).canon _ _ hw h
        rw [(D i).val_inj _ _ h']; exact h1
      · exact (D i).real x w hw
    · rintro x x' w o - h1 h2 rfl
      rw [(D i).re_inj _ _ _ h1 h2]; rfl
    · rintro x o o' w hw h h' rfl
      obtain ⟨y, h1, e⟩ := (D i).canon _ _ hw h
      obtain ⟨y', h2, rfl⟩ := (D i).canon _ _ hw h'
      rw [(D i).val_inj _ _ e, (D i).re_inj _ _ _ h1 h2]; rfl
    · intro o w hw h
      obtain ⟨x, -, rfl⟩ := (D i).canon _ _ hw h
      exact ⟨x, rfl⟩
  | .arr σ τ => by
    obtain ⟨s1, s2, s3, s4, s5, -⟩ := facts σ
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := facts τ
    have hl := ty_lvl D τ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f o w hD hw
      rw [relO_arr hl]
      constructor
      · rintro ⟨-, -, hk⟩
        refine ⟨hw, fun x v hv hx => ?_⟩
        obtain ⟨a, ha⟩ := s4 x ⟨v, hv, hx⟩
        have C := hk a v hv ((s1 x a v ha hv).2 hx)
        exact ⟨C.1, fun r hr => ⟨(C.2 r hr).1, (t1 _ _ _ (hD.2 x a ha ⟨v, hv, hx⟩) (C.2 r hr).1).1 (C.2 r hr).2⟩⟩
      · rintro ⟨-, hk⟩
        refine ⟨hD.1, hw, fun a v hv ha => ?_⟩
        obtain ⟨x, hx⟩ := s5 a v hv ha
        have hxv := (s1 x a v hx hv).1 ha
        have C := hk x v hv hxv
        exact ⟨C.1, fun r hr => ⟨(C.2 r hr).1, (t1 _ _ _ (hD.2 x a hx ⟨v, hv, hxv⟩) (C.2 r hr).1).2 (C.2 r hr).2⟩⟩
    · rintro f f' w o hw ⟨-, hf⟩ ⟨-, hf'⟩ hD
      refine ⟨hD.1, fun x a hx hH => ?_⟩
      obtain ⟨v, hv, hxv⟩ := id hH
      obtain ⟨r, hr, hrv, h1⟩ := CompR.get (hf x v hv hxv)
      exact t2 _ _ r _ hrv h1 ((hf' x v hv hxv).2 r hr).2 (hD.2 x a hx hH)
    · intro f o o' w hw h h' hD
      rw [relO_arr hl] at h h'
      refine ⟨h'.1, fun x a hx hH => ?_⟩
      obtain ⟨v, hv, hxv⟩ := id hH
      have ha := (s1 x a v hx hv).2 hxv
      obtain ⟨r, hr, hrv, h1⟩ := CompR.get (h.2.2 a v hv ha)
      exact t3 _ _ _ r hrv h1 ((h'.2.2 a v hv ha).2 r hr).2 (hD.2 x a hx hH)
    · rintro f ⟨w, hw, -, hk⟩
      have hF : ∀ x, Has D σ x → Has D τ (f x) := by
        rintro x ⟨v, hv, hx⟩
        obtain ⟨r, -, hr⟩ := CompR.get (hk x v hv hx)
        exact ⟨r, hr⟩
      classical
      let g : M.Obj → M.Obj := fun a =>
        if h : ∃ x, Has D σ x ∧ Den D σ x a then (t4 _ (hF _ h.choose_spec.1)).choose else t6.choose
      have hg : ∀ a : M.Elt (ty A σ), ∃ b : M.Elt (ty A τ), M.enc _ b = g (M.enc _ a) := by
        intro a
        show M.Mem _ _
        simp only [g]
        split
        · rename_i h
          exact (t4 _ (hF _ h.choose_spec.1)).choose_spec.mem
        · exact t6.choose_spec
      choose b hb using hg
      refine ⟨M.enc (ty A (.arr σ τ)) (M.piElt (ty A σ) (ty A τ).1 (fun _ => (ty A τ).2) b), ⟨_, rfl⟩, fun x a hx hH => ?_⟩
      obtain ⟨a', rfl⟩ := hx.mem
      rw [show M.app (M.enc (ty A (.arr σ τ)) (M.piElt (ty A σ) (ty A τ).1 (fun _ => (ty A τ).2) b)) (M.enc (ty A σ) a') = _ from
        M.app_enc _ hl _ _ a']
      have e : M.enc ⟨(ty A τ).1, (ty A τ).2⟩ (b a') = g (M.enc _ a') := hb a'
      rw [e]
      have h : ∃ x, Has D σ x ∧ Den D σ x (M.enc _ a') := ⟨x, hH, hx⟩
      have hv := (t4 _ (hF _ h.choose_spec.1)).choose_spec
      simp only [g]
      rw [dite_eq_left h]
      -- the element that is chosen has the realizers of `x`
      obtain ⟨v, hv1, hv2⟩ := hH
      have hc := (s1 _ _ v h.choose_spec.2 hv1).1 ((s1 _ _ v hx hv1).2 hv2)
      obtain ⟨r, hr, hrv, h1⟩ := CompR.get (hk _ v hv1 hc)
      exact t2 _ _ r _ hrv h1 ((hk _ v hv1 hv2).2 r hr).2 hv
    · intro o w hw h
      have h0 := h
      rw [relO_arr hl] at h
      classical
      have hy : ∀ x, Has D σ x → ∃ y, ∀ a, Den D σ x a → Den D τ y (M.app o a) := by
        rintro x ⟨v, hv, hx⟩
        obtain ⟨a, ha⟩ := s4 x ⟨v, hv, hx⟩
        have har := (s1 x a v ha hv).2 hx
        obtain ⟨r, hr, hrv, h1⟩ := CompR.get (h.2.2 a v hv har)
        obtain ⟨y, hy⟩ := t5 _ r hrv h1
        refine ⟨y, fun a' ha' => ?_⟩
        exact t3 _ _ _ r hrv h1 ((h.2.2 a' v hv ((s1 x a' v ha' hv).2 hx)).2 r hr).2 hy
      let rec dfl : (σ : STy ι) → σ.El X
        | .data i => (D i).dflt
        | .arr _ τ => fun _ => dfl τ
      refine ⟨fun x => if hx : Has D σ x then (hy x hx).choose else dfl τ, h.1, fun x a hx hH => ?_⟩
      show Den D τ (dite _ _ _) _
      rw [dite_eq_left hH]
      exact (hy x hH).choose_spec a hx
    · obtain ⟨o, y, -⟩ := t6
      exact ⟨M.enc (ty A (.arr σ τ)) (M.piElt (ty A σ) (ty A τ).1 (fun _ => (ty A τ).2) fun _ => y), _, rfl⟩

/-- **From the model to Lean.** A term that computes a realizer of the object `o` computes one of each Lean element that `o` is; and there is one. -/
theorem lean_of_model {σ : STy ι} {o : M.Obj} {t : LBTerm} (h : NaturalModel.Struct3.Comp S (ty A σ) o t) :
    (∃ x, Den D σ x o) ∧ ∀ x, Den D σ x o → CompR ρ (RzD D σ x) t := by
  obtain ⟨w, hw, hv, hr⟩ := CompR.get h
  refine ⟨(facts D σ).2.2.2.2.1 o w hv hr, fun x hx => ⟨h.1, fun r hr => ⟨(h.2 r hr).1, ?_⟩⟩⟩
  exact ((facts D σ).1 x o r hx (h.2 r hr).1).1 (h.2 r hr).2

end model
end KleeneReal
