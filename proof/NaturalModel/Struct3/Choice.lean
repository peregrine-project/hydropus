import NaturalModel.Struct3.VDecideB

/-!
# `Classical.choice` has no realizer where it is not erased

`no_choice_realizer_struct`: in any assembly structure with Kleene realizability, let `F α` be a
function type `P α → α` (with `P α` a proposition) over the universe of level `1`, and let two
types `α₁ α₂` of that universe have disjoint realizers. Then no λ□ term realises any element of
`∀ α, P α → α`: the realizer is applied to `□` (the realizer of a type) and to `□` (a realizer
of a proof), and the results of that one term realise elements of `α₁` and of `α₂`.

In the assembly tower with the informative relation of `B` (`VDecideB.lean`), `B` and `Prop`
have disjoint realizers (`construct …` and `□`), so `Classical.choice` at `Type` has no realizer
(`no_choice_realizer_MI`). `real_fundamental` therefore cannot allow `Classical.choice` outside
proofs; inside proofs (`Uses`) it needs nothing.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev final_box)

universe u

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ))

/-- **No realizer of a uniform choice function.** -/
theorem no_choice_realizer_struct (P : M.El (M.univ 1) → M.U 0)
    (f : M.El (M.pi (M.univ 1) fun α => M.pi (P α) fun _ => (M.univEquiv 1) α))
    (α₁ α₂ : M.El (M.univ 1)) (h₁ : M.El (P α₁)) (h₂ : M.El (P α₂))
    (hdisj : ∀ (x₁ : M.El ((M.univEquiv 1) α₁)) (x₂ : M.El ((M.univEquiv 1) α₂)) w,
      ¬ (S.Rel _ x₁ w ∧ S.Rel _ x₂ w))
    (v : LBTerm) : ¬ S.Rel _ f v := by
  intro hv
  have hk := (S.rel_pi _ _ (by decide) f v).1 hv
  have step : ∀ (α : M.El (M.univ 1)) (h : M.El (P α)),
      CompR ρ (S.Rel ((M.univEquiv 1) α)
        ((M.piEquiv _ _ ((M.piEquiv _ _ f) α)) h)) (.app (.app v .box) .box) := by
    intro α h
    have C := hk.2 α .box (val_box ρ) ((S.rel_univ 1 α .box).2 rfl)
    refine compR_app ρ C.1 ⟨_, (val_box ρ).1.1⟩ fun w b hw hb => ?_
    obtain ⟨hvw, hrw⟩ := C.2 w hw
    have hb' : b = .box := (val_box ρ).1.2 b hb
    subst hb'
    have hk' := (S.rel_pi _ _ (by decide) _ w).1 hrw
    exact hk'.2 h .box (val_box ρ) (S.rel_zero _ h .box)
  obtain ⟨w, hw⟩ := (step α₁ h₁).1
  exact hdisj _ _ w ⟨((step α₁ h₁).2 w hw).2, ((step α₂ h₂).2 w hw).2⟩

namespace VDecideB

open EraseProof.Test.NV1
open NaturalModel.Struct3.NV0 (ρB)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **`Classical.choice` at `Type` has no realizer** in the assembly tower with the informative
relation of `B`, for every family of propositions `P`. -/
theorem no_choice_realizer_MI (P : (MI hm hi).El ((MI hm hi).univ 1) → (MI hm hi).U 0)
    (hP : ∀ α, Nonempty ((MI hm hi).El (P α)))
    (f : (MI hm hi).El ((MI hm hi).pi ((MI hm hi).univ 1) fun α =>
      (MI hm hi).pi (P α) fun _ => ((MI hm hi).univEquiv 1) α)) (v : LBTerm) :
    ¬ (SI hm hi).Rel _ f v := by
  have hΓ0 : ER[(Ctx.nil : Ctx ζR 0 0 0)] ⊢ ok := .nil
  obtain ⟨xi, hs, -, -, -, -⟩ := ctor_value hm hi hΓ0 (s := 0) (c := 1) (ls := Fin.elim0)
    (ps := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0) (is := Fin.elim0)
    (γ := Fin.elim0) trivial
  have kB : ∀ (c : (MI hm hi).U 1) (_ : c = (SmI hm hi).code hs) (x : (MI hm hi).El c) w,
      (SI hm hi).Rel c x w → ∃ k, w = .construct iidB k List.nil := by
    rintro c rfl x w h
    exact ⟨_, ((rel_codeF hm hi _ (kleene.{u} ρB) (relBI hm hi) hs _ _).1 h).2 _ _ _ rfl⟩
  have kP : ∀ (c : (MI hm hi).U 1) (_ : c = (MI hm hi).univ 0) (x : (MI hm hi).El c) w,
      (SI hm hi).Rel c x w → w = .box := by
    rintro c rfl x w h
    exact ((SI hm hi).rel_univ 0 x w).1 h
  refine no_choice_realizer_struct (SI hm hi) P f (((MI hm hi).univEquiv 1).symm
    ((SmI hm hi).code hs)) (((MI hm hi).univEquiv 1).symm ((MI hm hi).univ 0))
    (Classical.choice (hP _)) (Classical.choice (hP _)) ?_ v
  rintro x₁ x₂ w ⟨r₁, r₂⟩
  obtain ⟨k, rfl⟩ := kB _ (Equiv.apply_symm_apply _ _) x₁ w r₁
  exact absurd (kP _ (Equiv.apply_symm_apply _ _) x₂ _ r₂) (fun h => LBTerm.noConfusion h)

end VDecideB

end NaturalModel.Struct3
