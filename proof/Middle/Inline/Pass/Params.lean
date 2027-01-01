import Middle.Inline.Dpe.Pass
import Middle.Inline.Hyd.Fast.Passes
import Middle.Inline.Pass.Accept

/-!
# The passes `params` and `merge`

* `params`: a function with parameters that nothing needs gets a version without them (`Dpe.dpeDs`).
* `merge`: equal functions become one (`Dpe.dupDs`), after all passes that change functions. No check of the back end depends on the types that the merged functions had.

Both are justified by the checker of `Middle/Inline/Dpe` with its simulation (`Dpe.sim`), for every table and every target.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (progP natPrimsB_num PB)
open LcnfProof.PassB (mainName)

namespace Middle.Inline.Passes

/-- Without dead parameters, or with one function for equal ones, for every table and every target. -/
theorem keeps_dpeWith (T : Dpe.Table) (ds ds' : Ds) : Keeps ds (Dpe.dpeWith T PB ds ds') := by
  unfold Dpe.dpeWith
  split
  · rename_i hok
    have hP := Dpe.okProg_ok hok
    refine SimBy.keeps (R := Dpe.V T) ⟨fun k v h => ?_, fun k _ _ _ _ _ hf hx h =>
      (Dpe.sim hP natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h, .num, fun _ _ h => h.num_inv Dpe.dr_onlyPap⟩
    unfold evalDecl at h
    split at h
    · rename_i d hd
      obtain ⟨d', hd', hk⟩ := hP.old _ d hd
      have hsz : d'.params.size = d.params.size := by simpa [Dpe.gone] using (Dpe.chkDecl_params hk).2
      split at h
      · rename_i b hb
        unfold Dpe.chkDecl at hk
        split at hk
        · rename_i b₁ b' hb₁ hb'
          rw [hb] at hb₁; cases hb₁
          simp only [Bool.and_eq_true] at hk
          split at h
          · rename_i he
            have he' : d'.params.isEmpty = true := by
              simp only [Array.isEmpty_iff_size_eq_zero] at he ⊢; omega
            obtain ⟨m, w', e, hw⟩ := (Dpe.sim hP natPrimsB_num k).1 _ List.nil List.nil _ _ _ (Arity.EnvW.nil _) hk.2 h
            exact ⟨m, w', by simp only [evalDecl, hd', hb', he', ite_true]; exact e, hw⟩
          · rename_i he
            have he' : ¬ d'.params.isEmpty = true := by
              simp only [Array.isEmpty_iff_size_eq_zero] at he ⊢; omega
            cases h
            exact ⟨1, _, by simp only [evalDecl, hd', hb']; rw [ite_eq_right he'], .pap .nil ⟨_, _, rfl, .inl ⟨rfl, rfl⟩⟩⟩
        · rename_i hb₁ _; rw [hb] at hb₁; cases hb₁
        · cases hk
      · cases h
    · cases h
  · exact .refl ds

theorem keeps_dpe (K : Keep) (root : Name) (ds : Ds) : Keeps ds (Dpe.dpeDs K root PB ds) := by
  unfold Dpe.dpeDs
  dsimp only
  split
  · exact .refl ds
  · exact keeps_dpeWith _ ds _

theorem keeps_dup (K : Keep) (good : Ds → Bool) (root : Name) (ds : Ds) : Keeps ds (Dpe.dupDs K good root PB ds) := by
  unfold Dpe.dupDs
  dsimp only
  split
  · exact .refl ds
  · split
    · exact (keeps_accept _ _ ds).trans (keeps_dpeWith _ _ _)
    · exact .refl ds

/-! ## The number of declarations -/

theorem dpeWith_size (T : Dpe.Table) (ds ds' : Ds) : (Dpe.dpeWith T PB ds ds').size ≤ max ds.size ds'.size := by
  unfold Dpe.dpeWith
  split
  · exact Nat.le_max_right _ _
  · exact Nat.le_max_left _ _

/-- At most one version for each function. -/
theorem dpeDs_size (K : Keep) (root : Name) (ds : Ds) : (Dpe.dpeDs K root PB ds).size ≤ ds.size + 1 * ds.size := by
  unfold Dpe.dpeDs
  dsimp only
  split
  · omega
  · refine Nat.le_trans (dpeWith_size _ _ _) (Nat.max_le.mpr ⟨by omega, ?_⟩)
    rw [Nat.one_mul]
    unfold Dpe.dpeOf
    dsimp only
    rw [Array.size_append]
    refine Nat.add_le_add (Nat.le_of_eq Array.size_map) (Nat.le_trans Array.size_filterMap_le ?_)
    exact Nat.le_of_eq Array.size_map

theorem dupDs_size (K : Keep) (good : Ds → Bool) (root : Name) (ds : Ds) : (Dpe.dupDs K good root PB ds).size ≤ ds.size := by
  unfold Dpe.dupDs
  dsimp only
  split
  · exact Nat.le_refl _
  · split
    · refine Nat.le_trans (dpeWith_size _ _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
      · exact Nat.le_of_eq (accept_size _ _ _ _)
      · rw [Array.size_map]; exact Nat.le_of_eq (accept_size _ _ _ _)
    · exact Nat.le_refl _

/-- **The pass `params`.** -/
def params : Pass :=
  .pure "params" "A function with parameters that nothing needs gets a version without them." (fun K => Dpe.dpeDs K mainName PB) (fun K => keeps_dpe K mainName)
    (grow := { times := 1 }) (size := fun K ds => dpeDs_size K mainName ds)

/-- **The pass `merge`.** -/
def merge : Pass :=
  .pure "merge" "Equal functions become one." (fun K => Dpe.dupDs K (fun _ => true) mainName PB) (fun K => keeps_dup K _ mainName)
    (size := fun K ds => Nat.le_trans (dupDs_size K _ mainName ds) (Grow.le_at _ _))

end Middle.Inline.Passes
