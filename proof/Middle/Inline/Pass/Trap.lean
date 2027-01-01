import Middle.Inline.Hyd.Trap
import Middle.Inline.Pass.Basic

/-!
# The pass `trap`

A branch that cannot return a value becomes `unreach` (`Hyd/Trap.lean`), so its code goes. The pass has a simulation of its own.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (natPrimsB_num PB)

namespace Middle.Inline.Passes

theorem keeps_trap (K : Keep) (ds : Ds) : Keeps ds (Hyd.Trap.trapDs K ds) :=
  SimBy.keeps (R := Hyd.Trap.VT) {
    main := fun k _ h => ⟨k, Middle.LPure.entry_step (Hyd.Trap.declSim (Hyd.Trap.stmt_all natPrimsB_num k)) h⟩
    app := fun k _ _ _ _ _ hf hx h => ⟨k, (Hyd.Trap.stmt_all natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h⟩
    num := .num
    only := fun _ _ h => by cases h; rfl }

theorem keeps_trapW (K : Keep) (ds : Ds) : Keeps ds (Hyd.Trap.trapW ds K) := by
  unfold Hyd.Trap.trapW
  dsimp only
  split
  · split
    · exact keeps_trap K ds
    · exact .refl ds
  · exact .refl ds

theorem trapW_size (K : Keep) (ds : Ds) : (Hyd.Trap.trapW ds K).size = ds.size := by
  unfold Hyd.Trap.trapW
  dsimp only
  split
  · split
    · simp [Hyd.Trap.trapDs]
    · rfl
  · rfl

/-! ## The names in the code -/

mutual
theorem namesC_trap (p : Name → Bool) (on : Bool) : ∀ c : Code .impure, namesC p c = true → namesC p (Hyd.Trap.trapC on c) = true
  | .let d k, h => by
    simp only [namesC, Bool.and_eq_true] at h
    simp only [Hyd.Trap.trapC, namesC, h.1, namesC_trap p on k h.2, Bool.and_true]
  | .jp (.mk x n ps t v) k, h => by
    simp only [namesC, Bool.and_eq_true] at h
    simp only [Hyd.Trap.trapC, namesC, namesC_trap p on v h.1, namesC_trap p on k h.2, Bool.and_true]
  | .cases (.mk tn rt d ⟨l⟩), h => by
    simp only [namesC, namesAs] at h
    simp only [Hyd.Trap.trapC, Hyd.Trap.trapAs, namesC, namesAs, namesAl_trap p on l h]
  | .uset _ _ _ k _, h => by simp only [namesC] at h; simp only [Hyd.Trap.trapC, namesC, namesC_trap p on k h]
  | .sset _ _ _ _ _ k _, h => by simp only [namesC] at h; simp only [Hyd.Trap.trapC, namesC, namesC_trap p on k h]
  | .unreach _, _ => by cases on <;> rfl
  | .inc .., h => h
  | .dec .., h => h
  | .jmp .., _ => rfl
  | .return _, _ => rfl
  | .oset .., _ => rfl
  | .setTag .., _ => rfl
  | .del .., _ => rfl

theorem namesAl_trap (p : Name → Bool) (on : Bool) : ∀ l : List (Alt .impure), namesAl p l = true → namesAl p (Hyd.Trap.trapAl on l) = true
  | [], _ => rfl
  | a :: l, h => by
    simp only [namesAl, Bool.and_eq_true] at h
    simp only [Hyd.Trap.trapAl, namesAl, namesA_trap p on a h.1, namesAl_trap p on l h.2, Bool.and_true]

theorem namesA_trap (p : Name → Bool) (on : Bool) : ∀ a : Alt .impure, namesA p a = true → namesA p (Hyd.Trap.trapA on a) = true
  | .alt _ _ c _, h => by simp only [namesA] at h; simp only [Hyd.Trap.trapA, namesA, namesC_trap p on c h]
  | .ctorAlt _ c _, h => by simp only [namesA] at h; simp only [Hyd.Trap.trapA, namesA, namesC_trap p on c h]
  | .default c, h => by simp only [namesA] at h; simp only [Hyd.Trap.trapA, namesA, namesC_trap p on c h]
end

theorem trapW_free (K : Keep) (ds : Ds) (h : freeDs ds = true) : freeDs (Hyd.Trap.trapW ds K) = true := by
  unfold Hyd.Trap.trapW
  dsimp only
  split
  · split
    · refine freeDs_map (fun d hd => ?_) h
      cases hv : d.value with
      | code b => simp only [namesD, hv] at hd; simp only [namesD, Hyd.Trap.trapDecl, hv, namesC_trap _ _ b hd]
      | extern _ => simp only [namesD, Hyd.Trap.trapDecl, hv]
    · exact h
  · exact h

/-- **The pass `trap`.** -/
def trap : Pass where
  name := "trap"
  doc := "A branch that cannot return a value is marked as unreachable, and its code goes."
  run K s ds := (Hyd.Trap.trapW ds K, s)
  keeps K _ := keeps_trapW K
  wcheck _ _ _ := Hyd.Trap.trapW_wcheck
  free K _ := trapW_free K
  size _ _ ds := by simp [trapW_size, Grow.at]

end Middle.Inline.Passes
