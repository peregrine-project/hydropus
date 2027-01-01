import Middle.Inline.Unread.Sim
import Middle.Inline.Pass.Basic

/-!
# The pass `unread`

A function of the set `K` keeps its parameters, also one that it does not read. The other functions pass `◾` for such a parameter, so no object is made for it. For a program without
built-in data the set is empty and the pass does nothing (`unread_empty`). It has a simulation of its own (`Unread.sim`), for every table and every set.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (progP natPrimsB_num PB)

namespace Middle.Inline.Passes

/-- `◾` for the arguments that are not read, for every set and every table. -/
theorem keeps_unWith (K : Keep) (M : Std.HashMap Name (List Bool)) (ds : Ds) : Keeps ds (Unread.unWith K M ds) := by
  unfold Unread.unWith
  split
  · rename_i hok
    have hT := Unread.tab_ok hok
    refine SimBy.keeps (R := Unread.V (Unread.tab M ds)) ⟨fun k v h => ?_, fun k _ _ _ _ _ hf hx h => ?_, .num, fun _ _ h => by cases h; rfl⟩
    · unfold evalDecl at h
      split at h
      · rename_i d hd
        have hd' : (progP PB (ds.map (Unread.unDecl K (Unread.tab M ds)))).decl? LcnfProof.PassB.mainName = some (Unread.unDecl K (Unread.tab M ds) d) := by
          rw [Unread.decl?_un, hd]; rfl
        obtain ⟨-, hlen, hcode⟩ := hT.decl hd
        split at h
        · rename_i b hb
          have hb' : (Unread.unDecl K (Unread.tab M ds) d).value = .code (Unread.unC (!K.contains d.name) (Unread.tab M ds) b) := by
            simp [Unread.unDecl, hb]
          split at h
          · rename_i hp
            have hp' : (Unread.unDecl K (Unread.tab M ds) d).params.isEmpty = true := hp
            obtain ⟨v', h1, h2⟩ := (Unread.sim hT natPrimsB_num k).1 _ _ _ _ _ _ .nil (hcode b hb) h
            exact ⟨k, v', by simp only [evalDecl, hd', hb', hp', ite_true]; exact h1, h2⟩
          · rename_i hp
            have hp' : ¬ (Unread.unDecl K (Unread.tab M ds) d).params.isEmpty = true := hp
            cases h
            exact ⟨1, _, by simp only [evalDecl, hd', hb']; rw [ite_eq_right hp'], .pap .nil⟩
        · cases h
      · cases h
    · obtain ⟨v', h1, h2⟩ := (Unread.sim hT natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h
      exact ⟨k, v', h1, h2⟩
  · exact .refl ds

theorem keeps_unread (K : Keep) (ds : Ds) : Keeps ds (Unread.unreadDs K ds) := by
  unfold Unread.unreadDs
  split
  · exact .refl ds
  · exact keeps_unWith K _ ds

theorem unreadDs_size (K : Keep) (ds : Ds) : (Unread.unreadDs K ds).size = ds.size := by
  unfold Unread.unreadDs Unread.unWith
  split
  · rfl
  · split
    · exact Array.size_map
    · rfl

/-- **The pass `unread`.** -/
def unread : Pass :=
  .pure "unread" "An argument that a function with a fixed interface does not read is no object." Unread.unreadDs keeps_unread
    (size := fun K ds => Nat.le_trans (Nat.le_of_eq (unreadDs_size K ds)) (Grow.le_at _ _))

/-- Without functions that stay, the pass does nothing. -/
theorem unread_empty (s : Mem) (ds : Ds) : unread.run {} s ds = (ds, s) := by
  have h : Unread.unreadDs {} ds = ds := by
    unfold Unread.unreadDs
    rw [ite_eq_left (by simp)]
  show (if E2E.NatW.wcheck (Unread.unreadDs {} ds) && (freeDs (Unread.unreadDs {} ds) || !freeDs ds) then (Unread.unreadDs {} ds, s) else (ds, s)) = (ds, s)
  rw [h, ite_self]

end Middle.Inline.Passes
