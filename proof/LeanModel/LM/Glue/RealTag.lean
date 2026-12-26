import LM.Glue.Tag
import NaturalModel.Struct3.QuotReal

/-!
# Every `LeanModel` is an assembly model over λ□

The codes of `ctagged M` record how a type was built. So a realizer relation on the elements of all
types can be defined by recursion on the tag of a code (`RealT`):

* propositions: every λ□ term; the other inductive types: the parameter `NB`;
* universes: `□`;
* `Π`-types: closed values that send realizers of an argument to computations of realizers of the
  value (Kleene realizability over λ□);
* quotients: the realizers of the representatives.

`asmT` is the resulting `AsmStruct (ctagged M) (kleene ρ)`, for every `LeanModel M`, and `quotRelT`
is the condition of `QuotReal.lean` on quotients. STRUCT's fundamental theorem `real_fundamental`
therefore speaks about every `LeanModel`, not only about the assembly tower.
-/

namespace LM.Glue

open Metalean Metalean.StructSemantics EraseProof LM LM.LeanModel
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 (AsmStruct kleene Val CompR QuotRel)

universe w

variable {M : LeanModel.{w}} (ρ : RParams)

/-- An element with its code and level. -/
abbrev RawE (M : LeanModel.{w}) : Type w := Σ l : Nat, Σ c : M.U l, M.El c

/-- The realizers of an element of a code, by recursion on the tag of the code. -/
def RealT (NB : RawE M → LBTerm → Prop) : CTag M → RawE M → LBTerm → Prop
  | .base => fun o v => o.1 = 0 ∨ NB o v
  | .univ => fun _ v => v = .box
  | .pi l₁ l₂ A B tA tB => fun o v =>
    ∃ g : ∀ x, M.El (B x), o = ⟨_, M.pi A B, (M.piEquiv A B).symm g⟩ ∧ Val ρ v ∧
      ∀ x vx, Val ρ vx → RealT NB tA ⟨l₁, A, x⟩ vx →
        CompR ρ (RealT NB (tB x) ⟨l₂, B x, g x⟩) (.app v vx)
  | .quot l A r tA => fun o v =>
    ∃ x : M.El A, o = ⟨_, M.quotCodeM A r, (M.quotCodeME A r).symm (Quot.mk r x)⟩ ∧
      RealT NB tA ⟨l, A, x⟩ v

theorem realT_pi {NB : RawE M → LBTerm → Prop} {l₁ l₂ : Nat} {A : M.U l₁} {B : M.El A → M.U l₂}
    {tA : CTag M} {tB : M.El A → CTag M} {o : RawE M} {v : LBTerm} :
    RealT ρ NB (.pi l₁ l₂ A B tA tB) o v ↔
      ∃ g : ∀ x, M.El (B x), o = ⟨_, M.pi A B, (M.piEquiv A B).symm g⟩ ∧ Val ρ v ∧
        ∀ x vx, Val ρ vx → RealT ρ NB tA ⟨l₁, A, x⟩ vx →
          CompR ρ (RealT ρ NB (tB x) ⟨l₂, B x, g x⟩) (.app v vx) := by
  rw [RealT]

theorem realT_quot {NB : RawE M → LBTerm → Prop} {l : Nat} {A : M.U l}
    {r : M.El A → M.El A → Prop} {tA : CTag M} {o : RawE M} {v : LBTerm} :
    RealT ρ NB (.quot l A r tA) o v ↔
      ∃ x : M.El A, o = ⟨_, M.quotCodeM A r, (M.quotCodeME A r).symm (Quot.mk r x)⟩ ∧
        RealT ρ NB tA ⟨l, A, x⟩ v := by
  rw [RealT]

variable (M) in
/-- **The assembly structure of a `LeanModel`** with the codes of `Tag.lean`. -/
noncomputable def asmT (NB : RawE M → LBTerm → Prop) : AsmStruct (ctagged M) (kleene.{w} ρ) where
  Rel {ℓ} c x v := RealT ρ NB c.2.1 ⟨ℓ, c.1, x⟩ v
  rel_zero p x v := by
    rw [p.2.2.2 rfl]
    exact Or.inl rfl
  rel_univ _ _ _ := Iff.rfl
  rel_pi {ℓ ℓ'} A B hl f v := by
    refine (iff_of_eq (congrArg (fun t => RealT ρ NB t _ v) (cpiTag_val M hl A B))).trans ?_
    refine (realT_pi ρ).trans ?_
    constructor
    · rintro ⟨g, e, hv, h⟩
      have ef : f = (M.piEquiv A.1 fun a => (B a).1).symm g :=
        eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).2
      have eg : (ctagged M).piEquiv A B f = g := by
        rw [ef]; exact (M.piEquiv A.1 fun a => (B a).1).apply_symm_apply g
      rw [eg]
      exact ⟨hv, h⟩
    · rintro ⟨hv, h⟩
      refine ⟨(ctagged M).piEquiv A B f, ?_, hv, h⟩
      have e : (M.piEquiv A.1 fun a => (B a).1).symm ((ctagged M).piEquiv A B f) = f :=
        (M.piEquiv A.1 fun a => (B a).1).symm_apply_apply f
      rw [e]
      rfl

/-- **Quotients are realised by the realizers of representatives.** -/
theorem quotRelT (NB : RawE M → LBTerm → Prop) : QuotRel (asmT M ρ NB) (ctaggedQuot M) := by
  intro ℓ A r x v
  refine (realT_quot ρ (A := A.1) (r := r) (tA := A.2.1)).trans ?_
  constructor
  · rintro ⟨y, e, h⟩
    refine ⟨y, ?_, h⟩
    have ex : x = (M.quotCodeME A.1 r).symm (Quot.mk r y) :=
      eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).2
    rw [ex]
    exact (M.quotCodeME A.1 r).apply_symm_apply _
  · rintro ⟨y, e, h⟩
    refine ⟨y, ?_, h⟩
    have ex : (M.quotCodeME A.1 r).symm (Quot.mk r y) = x := by
      rw [← e]; exact (M.quotCodeME A.1 r).symm_apply_apply x
    exact congrArg (fun z => (⟨_, M.quotCodeM A.1 r, z⟩ : RawE M)) ex.symm

end LM.Glue
