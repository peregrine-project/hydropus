
import NaturalModel.Struct3.SK.IndBlock
import MetaleanExt.StructSemantics.IndBlock
import Metalean.Typing.Inductive
import Metalean.Typing.Telescope

/-!
# Semantic well-formedness of a block

In a sound environment, the telescopes of a well-formed block denote types of the levels that
typing gives them (`levelsLE_of_teleWF`); for a block of level `k + 1` the fields and the
telescopes of the recursive fields are therefore small, and so are its trees (`small_tree_of_wf`).
-/


namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat} {k : Nat}

/-- Typed telescopes of a sound environment denote types of the levels of their typings. -/
theorem levelsLE_of_teleWF (hE : EnvWF E) (HS : HeadSound E M H ν) {P : Level ℓ → Prop}
    (hP : ∀ u, P u → u.eval ν ≤ k + 1) {a : Nat} {Γ₀ : Ctx ζ ℓ 0 a} (hΓ₀ : E[Γ₀] ⊢ ok) :
    ∀ {b : Nat} {Δ : Ctx ζ ℓ a b}, TeleWF E P Γ₀ Δ → LevelsLE E M H ν k Γ₀ Δ := by
  intro b Δ hWF
  induction hWF with
  | nil => trivial
  | snoc hΔ ht ih =>
    refine ⟨ih, fun δ hδ => ?_⟩
    obtain ⟨u, hu, ht⟩ := ht
    have hm := (soundness_env M H ν hE HS ht (TeleWF.appendCtxWF hΔ hΓ₀) δ hδ).2
    rw [den_sort] at hm
    obtain ⟨c, hc⟩ := mem_sortVal_iff.1 hm
    exact ⟨_, hP u hu, c, hc⟩

variable {ι : IndSig} {I : Inductive ζ ι}

/-- The trees of a well-formed block of level `k + 1` in a sound environment are small. -/
theorem small_tree_of_wf (S : SmallModelK M) (hE : EnvWF E) (hI : InductiveWF E I)
    {us : Fin ι.nlevels → Nat} (HS : HeadSound E M H us) (hL : I.level.eval us = k + 1)
    (pv : Fin ι.nparams → M.Obj) (x : IdxSet M ι) :
    S.Small k (Block.Tree E M H I us pv x) := by
  have hP' : ∀ u, Level.imax u I.level ≤ I.level → u.eval us ≤ k + 1 := fun u hu => by
    have := Level.eval_le_of_imax_le (ν := us) hu (by omega)
    omega
  have hP : ∀ u, I.LevelOK u → u.eval us ≤ k + 1 := fun u hu => by
    rcases hu with hz | hu
    · rw [hz] at hL
      simp at hL
    · have := hu us
      omega
  have hpar : E[I.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI.params .nil
  refine Block.small_tree (fun s c => ?_) (fun s c f => ?_) x
  · exact levelsLE_of_teleWF hE HS hP hpar ((hI.ctors s c).ordinaryTeleAux _ _)
  · have hord : E[I.params ++ (I.ctors s c).ordinaryTele] ⊢ ok :=
      TeleWF.appendCtxWF ((hI.ctors s c).ordinaryTeleAux _ _) hpar
    exact levelsLE_of_teleWF hE HS hP' hord ((hI.ctors s c).recursive f).tele

end NaturalModel.Struct3.SK
