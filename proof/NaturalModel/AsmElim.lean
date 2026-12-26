import NaturalModel.AsmModel

/-!
# The eliminator of the assembly model's W-types is realised by a λ□ fixpoint

`wrel_rec` and `fix_realises_fold` for the W-types of `asmModel` (`WRel`): induction
on realised trees (`awrel_rec`), and a λ□ fixpoint whose unfolding realises one step of the fold
(`AHMinor`) terminates on every realised tree and computes a realizer of the fold
(`afix_realises_fold`). The index carries no realizer here (`asmModel`'s W-types are indexed by
elements of the index carrier).
-/

namespace NaturalModel.Asm

open ZFSet NaturalModel.SetModel EraseProof
open NaturalModel.SetModel.Real (RParams Ev Final fix_app fix_app_inv)

universe u

variable (ρ : RParams) {k : Nat} (P : APoly.{u} k)

/-- **Recursion on realised trees.** -/
theorem awrel_rec (t : LBTerm → LBTerm)
    (F : ∀ i : AEl P.I, SEl (sW (carP P) i) → LBTerm → Prop)
    (step : ∀ (i : AEl P.I) (a : AEl (P.A i))
      (f : (b : AEl (P.B i a)) → SEl (sW (carP P) (P.src i a b))) (va vk : LBTerm),
      (P.A i).rel a va →
      (∀ b vb, (P.B i a).rel b vb → ∃ w, Ev ρ (.app vk vb) w) →
      (∀ b vb, (P.B i a).rel b vb → ∀ w, Ev ρ (.app vk vb) w → WRel ρ P (P.src i a b) (f b) w) →
      (∀ b vb, (P.B i a).rel b vb → ∀ w, Ev ρ (.app vk vb) w →
        (∃ r, Ev ρ (t w) r) ∧ ∀ r, Ev ρ (t w) r → F _ (f b) r) →
      (∃ r, Ev ρ (t (ρ.nodeV va vk)) r) ∧
        ∀ r, Ev ρ (t (ρ.nodeV va vk)) r → F i (ssup (carP P) a f) r) :
    ∀ i x v, WRel ρ P i x v → (∃ r, Ev ρ (t v) r) ∧ ∀ r, Ev ρ (t v) r → F i x r := by
  intro i x v h
  induction h with
  | sup f va vk ha hex hk ih => exact step _ _ f va vk ha hex hk ih

/-- The obligation for the minor premises: one unfolding of the fixpoint, applied to the value of
a realised node, computes a realizer of the fold at the node, given that the fixpoint computes
realizers of the fold at the children. -/
def AHMinor (rec fn : LBTerm) (F : ∀ i : AEl P.I, SEl (sW (carP P) i) → LBTerm → Prop) : Prop :=
  ∀ (i : AEl P.I) (a : AEl (P.A i)) (f : (b : AEl (P.B i a)) → SEl (sW (carP P) (P.src i a b)))
    (va vk : LBTerm), (P.A i).rel a va →
    (∀ b vb, (P.B i a).rel b vb → ∀ w, Ev ρ (.app vk vb) w →
      (∃ r, Ev ρ (.app rec w) r) ∧ ∀ r, Ev ρ (.app rec w) r → F _ (f b) r) →
    (∃ av, Ev ρ (ρ.nodeV va vk) av) ∧
    ∀ av, Ev ρ (ρ.nodeV va vk) av →
      (∃ r, Ev ρ (.app fn av) r) ∧ ∀ r, Ev ρ (.app fn av) r → F i (ssup (carP P) a f) r

/-- **The erased recursor realises the fold** on the W-types of the assembly model. -/
theorem afix_realises_fold {mfix : List (@FixDef LBTerm)} {idx : Nat} {fn : LBTerm}
    (hg : ρ.fl.with_guarded_fix = true) (hu : cunfoldFix mfix idx = some (0, fn))
    (F : ∀ i : AEl P.I, SEl (sW (carP P) i) → LBTerm → Prop)
    (hmin : AHMinor ρ P (.fix mfix idx) fn F) :
    ∀ i x v, WRel ρ P i x v →
      (∃ r, Ev ρ (.app (.fix mfix idx) v) r) ∧ ∀ r, Ev ρ (.app (.fix mfix idx) v) r → F i x r := by
  refine awrel_rec ρ P (fun v => .app (.fix mfix idx) v) F ?_
  intro i a f va vk ha _ _ ih
  obtain ⟨⟨av, hav⟩, hall⟩ := hmin i a f va vk ha ih
  obtain ⟨⟨r, hr⟩, _⟩ := hall av hav
  refine ⟨⟨r, fix_app ρ hg hu hav hr⟩, fun r' h' => ?_⟩
  obtain ⟨av', hav', hr'⟩ := fix_app_inv ρ hg hu h'
  exact (hall av' hav').2 r' hr'

end NaturalModel.Asm
