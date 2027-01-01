import Middle.Inline.Hyd.SameSim
import Middle.Inline.Pass.Basic

/-!
# The pass `known`

A constructor of all fields of an object that is known to have this constructor is the object itself (`Hyd/SameDefs.lean`), so nothing is allocated. The pass has a simulation of its
own (`Same.sm_all`), since the checker does not relate an object to its copy.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (progP natPrimsB_num PB)

namespace Middle.Inline.Passes

/-- An object instead of its copy: `Same.sm_all` relates the values of `main`, and the calls of related closures. -/
theorem keeps_same (K : Keep) (ds : Ds) : Keeps ds (Hyd.Same.sameDs K ds) := by
  refine SimBy.keeps (R := Hyd.Same.W) ⟨fun k v h => ?_, fun k _ _ _ _ _ hf hx h => ?_, .num, fun _ _ h => by cases h; rfl⟩
  · unfold evalDecl at h
    split at h
    · rename_i d hd
      have hd' : (progP PB (Hyd.Same.sameDs K ds)).decl? LcnfProof.PassB.mainName = some (Hyd.Same.smDecl K d) := by
        rw [Hyd.Same.decl?_sm, hd]; rfl
      split at h
      · rename_i b hb
        have hb' : (Hyd.Same.smDecl K d).value = .code (Hyd.Same.smC (!K.contains d.name) List.nil b) := by
          simp [Hyd.Same.smDecl, hb]
        split at h
        · rename_i hp
          have hp' : (Hyd.Same.smDecl K d).params.isEmpty = true := hp
          obtain ⟨v', ⟨m, h1⟩, h2⟩ := (Hyd.Same.sm_all natPrimsB_num k).1 List.nil b _ _ _ h Hyd.Same.WE.nil
            (Hyd.Same.FOK.nil _)
          exact ⟨m, v', by simp only [evalDecl, hd', hb', hp', ite_true]; exact h1, h2⟩
        · rename_i hp
          have hp' : ¬ (Hyd.Same.smDecl K d).params.isEmpty = true := hp
          cases h
          exact ⟨1, _, by simp only [evalDecl, hd', hb']; rw [ite_eq_right hp'], .pap .nil⟩
      · cases h
    · cases h
  · obtain ⟨v', ⟨m, h1⟩, h2⟩ := (Hyd.Same.sm_all natPrimsB_num k).2.2.2 _ _ _ _ _ h hf (.cons hx .nil)
    exact ⟨m, v', h1, h2⟩

/-- **The pass `known`.** -/
def known : Pass :=
  .pure "known" "A constructor of all fields of an object that has this constructor is the object itself." Hyd.Same.sameDs keeps_same
    (size := fun K ds => by simp [Hyd.Same.sameDs, Grow.at])

end Middle.Inline.Passes
