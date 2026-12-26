import NaturalModel.AsmModel
import NaturalModel.ZSem

/-!
# The assembly model as a ZF-presented model

`asmZ ρ : ZModel`: a type denotes the set `encode (A, R) = (A, {(x, ⌜v⌝) | R x v})` of an
assembly code (`AsmModel.lean`); its carrier is the first component (`car = fst`), its realizer
relation is read off the second (`RelZ`). `Sort ℓ` denotes the code of the universe (`V ℓ`,
realised by `□`), `∀` the `Π`-code with Kleene realizability (`piRel`). Both are given by
`mkCode C P`, the code with carrier `C` and relation `P`; `mkCode_encode` computes the encoding
of an assembly code as such a `mkCode`.

The relation is defined on sets, without a level: `RelZ T z v` is `(z, ⌜v⌝) ∈ snd T`.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real (RParams Ev Final)

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- The realizer relation of the denotation `T` of a type. -/
def RelZ (T z : ZFSet.{u}) (v : LBTerm) : Prop := pair z (tset v) ∈ snd T

/-- The code with carrier `C` and relation `P`. -/
noncomputable def mkCode (C : ZFSet.{u}) (P : ZFSet.{u} → LBTerm → Prop) : ZFSet.{u} :=
  pair C ((prod C Lam).sep fun p => ∃ x v, p = pair x (tset v) ∧ P x v)

theorem fst_mkCode (C : ZFSet.{u}) (P : ZFSet.{u} → LBTerm → Prop) : fst (mkCode C P) = C :=
  fst_pair _ _

theorem relZ_mkCode {C z : ZFSet.{u}} {P : ZFSet.{u} → LBTerm → Prop} {v : LBTerm} :
    RelZ (mkCode C P) z v ↔ z ∈ C ∧ P z v := by
  unfold RelZ mkCode
  rw [snd_pair, mem_sep, pair_mem_prod]
  constructor
  · rintro ⟨⟨hz, _⟩, x, w, he, hP⟩
    obtain ⟨h1, h2⟩ := pair_inj.mp he
    rw [h1, tset_injective h2]
    exact ⟨h1 ▸ hz, hP⟩
  · rintro ⟨hz, hP⟩
    exact ⟨⟨hz, tset_mem_Lam v⟩, z, v, rfl, hP⟩

theorem mkCode_congr {C : ZFSet.{u}} {P Q : ZFSet.{u} → LBTerm → Prop}
    (h : ∀ x ∈ C, ∀ v, P x v ↔ Q x v) : mkCode C P = mkCode C Q := by
  unfold mkCode
  congr 1
  ext p
  simp only [mem_sep]
  constructor
  · rintro ⟨hp, x, v, rfl, hP⟩
    exact ⟨hp, x, v, rfl, (h x (pair_mem_prod.mp hp).1 v).mp hP⟩
  · rintro ⟨hp, x, v, rfl, hP⟩
    exact ⟨hp, x, v, rfl, (h x (pair_mem_prod.mp hp).1 v).mpr hP⟩

/-- `mkCode C P` is the encoding of the code `(C, P)`. -/
theorem mkCode_encode {ℓ : Nat} (C : SU.{u} ℓ) (P : ZFSet.{u} → LBTerm → Prop) :
    mkCode C.1 P = encode (⟨C, fun x v => P x.1 v⟩ : AU.{u} ℓ) := by
  unfold mkCode encode relSet
  congr 1
  ext p
  simp only [mem_sep]
  constructor
  · rintro ⟨hp, x, v, rfl, hP⟩
    exact ⟨hp, ⟨x, (pair_mem_prod.mp hp).1⟩, v, hP, rfl⟩
  · rintro ⟨hp, x, v, hP, rfl⟩
    exact ⟨hp, x.1, v, rfl, hP⟩

theorem mkCode_mem {ℓ : Nat} {C : ZFSet.{u}} (hC : C ∈ S_ ℓ) (P : ZFSet.{u} → LBTerm → Prop) :
    mkCode C P ∈ V.{u} ℓ := by
  rw [mkCode_encode ⟨C, hC⟩ P]
  exact encode_mem _

theorem fst_mem_of_mem_V {ℓ : Nat} {T : ZFSet.{u}} (h : T ∈ V.{u} ℓ) : fst T ∈ S_ ℓ := by
  obtain ⟨_, a, rfl⟩ := mem_sep.mp h
  rw [encode, fst_pair]
  exact a.car.2

theorem mem_of_relZ {T z : ZFSet.{u}} {v : LBTerm} (hT : T ∈ V.{u} ℓ) (h : RelZ T z v) :
    z ∈ fst T := by
  obtain ⟨_, a, rfl⟩ := mem_sep.mp hT
  unfold RelZ encode at h
  rw [snd_pair] at h
  rw [encode, fst_pair]
  exact (pair_mem_prod.mp (sep_subset h)).1

variable (ρ : RParams)

/-- `t` evaluates, and every result is a closed final value realising `z` in `T`. -/
def CompF (T z : ZFSet.{u}) (t : LBTerm) : Prop :=
  (∃ w, Ev ρ t w) ∧ ∀ w, Ev ρ t w → Final ρ w ∧ closedn 0 w = true ∧ RelZ T z w

/-- Kleene realizability for `∀`. -/
def piRel (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) (f : ZFSet.{u}) (v : LBTerm) : Prop :=
  Final ρ v ∧ closedn 0 v = true ∧ ∀ x ∈ fst A, ∀ vx, Final ρ vx → closedn 0 vx = true →
    RelZ A x vx → CompF ρ (F x) (Aczel.app f x) (.app v vx)

/-- The denotation of `Sort ℓ`. -/
noncomputable def zsort (ℓ : Nat) : ZFSet.{u} := mkCode (V ℓ) fun _ v => v = .box

/-- The denotation of `∀`. -/
noncomputable def zpi (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  mkCode (Aczel.pi (fst A) fun x => fst (F x)) (piRel ρ A F)

/-- **The assembly model, presented in ZF.** -/
noncomputable def asmZ : ZModel.{u} where
  car := fst
  sort := zsort
  pi := zpi ρ
  sort_mem l := by
    show zsort l ∈ fst (zsort (l + 1))
    rw [zsort, fst_mkCode]
    exact mkCode_mem (V_mem l) _
  pi_congr A F G h := by
    unfold zpi
    rw [Aczel.pi_congr (fun x hx => congrArg fst (h x hx))]
    refine mkCode_congr fun f _ v => ?_
    unfold piRel
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [h x hx]
  car_pi _ _ A F _ _ := fst_mkCode _ _
  pi_mem l₁ l₂ A F hA hF := by
    show zpi ρ A F ∈ fst (zsort _)
    rw [zsort, fst_mkCode]
    refine mkCode_mem (pi_mem_sort_imax (fst_mem_of_mem_V (by rwa [zsort, fst_mkCode] at hA))
      fun x hx => ?_) _
    exact fst_mem_of_mem_V (by have := hF x hx; rwa [zsort, fst_mkCode] at this)
  prop_irrel p hp a ha b hb := by
    have hp' : p ∈ V.{u} 0 := by
      have := hp
      simp only [zsort, fst_mkCode] at this
      exact this
    exact eq_of_mem_truth (fst_mem_of_mem_V hp') ha hb

end NaturalModel.Asm
