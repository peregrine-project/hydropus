import Middle.Inline.Hyd.CutSel
import Middle.Inline.Pass.Basic

/-!
# The pass `cut`

Selected calls leave the tail position (`Hyd/Cut.lean`; the selection is `Hyd/CutSel.lean`), so that the back end does not have to make jumps of them. The pass has a simulation of its own, for
every selection. No pass that changes functions may come after it, since a call that `cut` has moved would go back.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (natPrimsB_num PB)
open LcnfProof.PassB (mainName)

namespace Middle.Inline.Passes

/-- The calls that leave the tail position, for every selection. -/
theorem keeps_cut (s : Name → Name → Bool) (ds : Ds) : Keeps ds (Hyd.Cut.cutDs s ds) :=
  SimBy.keeps (R := Hyd.Cut.VC s) {
    main := fun k _ h => ⟨k, Middle.LPure.entry_step (Hyd.Cut.declSim (Hyd.Cut.stmt_all natPrimsB_num k)) h⟩
    app := fun k _ _ _ _ _ hf hx h => ⟨k, (Hyd.Cut.stmt_all natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h⟩
    num := .num
    only := fun _ _ h => by cases h; rfl }

theorem keeps_cutTails (K : Keep) (root : Name) (ds : Ds) : Keeps ds (Hyd.Cut.cutTails K root ds) := by
  unfold Hyd.Cut.cutTails Hyd.Cut.cutW
  dsimp only
  split
  · exact keeps_cut _ ds
  · exact .refl ds

theorem cutTails_size (K : Keep) (root : Name) (ds : Ds) : (Hyd.Cut.cutTails K root ds).size = ds.size := by
  unfold Hyd.Cut.cutTails Hyd.Cut.cutW
  dsimp only
  split
  · simp [Hyd.Cut.cutDs]
  · rfl

/-! ## The names in the code -/

mutual
theorem namesC_cut (p s : Name → Bool) : ∀ (c : Code .impure) (rj : List FVarId), namesC p c = true → namesC p (Hyd.Cut.cutC s rj c) = true
  | .let d k, rj, h => by
    simp only [namesC, Bool.and_eq_true] at h
    simp only [Hyd.Cut.cutC, namesC, h.1, Bool.true_and]
    split
    · rfl
    · exact namesC_cut p s k _ h.2
  | .jp (.mk x n ps t v) k, rj, h => by
    simp only [namesC, Bool.and_eq_true] at h
    simp only [Hyd.Cut.cutC, namesC, namesC_cut p s v _ h.1, namesC_cut p s k _ h.2, Bool.and_true]
  | .cases (.mk tn rt d ⟨l⟩), rj, h => by
    simp only [namesC, namesAs] at h
    simp only [Hyd.Cut.cutC, Hyd.Cut.cutAs, namesC, namesAs, namesAl_cut p s l rj h]
  | .uset _ _ _ k _, rj, h => by simp only [namesC] at h; simp only [Hyd.Cut.cutC, namesC, namesC_cut p s k _ h]
  | .sset _ _ _ _ _ k _, rj, h => by simp only [namesC] at h; simp only [Hyd.Cut.cutC, namesC, namesC_cut p s k _ h]
  | .inc .., _, h => by simpa only [Hyd.Cut.cutC] using h
  | .dec .., _, h => by simpa only [Hyd.Cut.cutC] using h
  | .jmp .., _, _ => by simp only [Hyd.Cut.cutC, namesC]
  | .return _, _, _ => by simp only [Hyd.Cut.cutC, namesC]
  | .unreach _, _, _ => by simp only [Hyd.Cut.cutC, namesC]
  | .oset .., _, _ => by simp only [Hyd.Cut.cutC, namesC]
  | .setTag .., _, _ => by simp only [Hyd.Cut.cutC, namesC]
  | .del .., _, _ => by simp only [Hyd.Cut.cutC, namesC]

theorem namesAl_cut (p s : Name → Bool) : ∀ (l : List (Alt .impure)) (rj : List FVarId), namesAl p l = true → namesAl p (Hyd.Cut.cutAl s rj l) = true
  | [], _, _ => by simp only [Hyd.Cut.cutAl, namesAl]
  | a :: l, rj, h => by
    simp only [namesAl, Bool.and_eq_true] at h
    simp only [Hyd.Cut.cutAl, namesAl, namesA_cut p s a rj h.1, namesAl_cut p s l rj h.2, Bool.and_true]

theorem namesA_cut (p s : Name → Bool) : ∀ (a : Alt .impure) (rj : List FVarId), namesA p a = true → namesA p (Hyd.Cut.cutA s rj a) = true
  | .alt _ _ c _, rj, h => by simp only [namesA] at h; simp only [Hyd.Cut.cutA, namesA, namesC_cut p s c rj h]
  | .ctorAlt _ c _, rj, h => by simp only [namesA] at h; simp only [Hyd.Cut.cutA, namesA, namesC_cut p s c rj h]
  | .default c, rj, h => by simp only [namesA] at h; simp only [Hyd.Cut.cutA, namesA, namesC_cut p s c rj h]
end

theorem cutTails_free (K : Keep) (root : Name) (ds : Ds) (h : freeDs ds = true) : freeDs (Hyd.Cut.cutTails K root ds) = true := by
  unfold Hyd.Cut.cutTails Hyd.Cut.cutW
  dsimp only
  split
  · refine freeDs_map (fun d hd => ?_) h
    cases hv : d.value with
    | code b => simp only [namesD, hv] at hd; simp only [namesD, Hyd.Cut.cutDecl, hv, namesC_cut _ _ b _ hd]
    | extern _ => simp only [namesD, Hyd.Cut.cutDecl, hv]
  · exact h

/-- **The pass `cut`.** -/
def cut : Pass where
  name := "cut"
  doc := "Selected calls between functions leave the tail position, so that they need no jump."
  run K s ds := (Hyd.Cut.cutTails K mainName ds, s)
  keeps K _ := keeps_cutTails K mainName
  wcheck _ _ _ := Hyd.Cut.cutW_wcheck
  free K _ := cutTails_free K mainName
  size _ _ ds := by simp [cutTails_size, Grow.at]

end Middle.Inline.Passes
