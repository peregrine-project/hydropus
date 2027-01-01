import EraseProof.TargetFacts
import EraseProof.Bridge.Basic

/-!
# λ□ terms under the traversal's abstraction

Binding a free variable raises the closedness level by one (`Steps.closedn_toBvar`) and leaves the other free variables
(`Steps.hasFVar_toBvar`).
-/

open Lean Erasure

namespace EraseProof

namespace Steps

theorem length_toBvarDefs (x : FVarId) (k : Nat) :
    ∀ ds : List (@FixDef LBTerm), (toBvarDefs x k ds).length = ds.length
  | [] => rfl
  | _ :: ds => by simp only [toBvarDefs, List.length_cons, length_toBvarDefs x k ds]

mutual
/-- Turning a free variable into the bound variable `k` keeps a term closed one level up. -/
theorem closedn_toBvar (x : FVarId) : ∀ (t : LBTerm) (k : Nat), closedn k t = true →
    closedn (k + 1) (toBvar x k t) = true
  | .box, _, _ => rfl
  | .bvar i, k, h => by simp only [toBvar, closedn, decide_eq_true_eq] at h ⊢; omega
  | .fvar y, k, _ => by
    simp only [toBvar]
    split
    · simp [closedn]
    · rfl
  | .lambda _ b, k, h => closedn_toBvar x b (k + 1) h
  | .letIn _ v b, k, h => by
    simp only [toBvar, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_toBvar x v k h.1, closedn_toBvar x b (k + 1) h.2⟩
  | .app a b, k, h => by
    simp only [toBvar, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_toBvar x a k h.1, closedn_toBvar x b k h.2⟩
  | .const _, _, _ => rfl
  | .construct _ _ args, k, h => closednL_toBvarList x args k h
  | .case (_, _) d alts, k, h => by
    simp only [toBvar, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_toBvar x d k h.1, closednB_toBvarAlts x alts k h.2⟩
  | .proj _ e, k, h => closedn_toBvar x e k h
  | .fix defs _, k, h => by
    simp only [toBvar, closedn] at h ⊢
    rw [length_toBvarDefs, show k + 1 + defs.length = k + defs.length + 1 by omega]
    exact closednD_toBvarDefs x defs (k + defs.length) h
  | .prim _, _, _ => rfl

theorem closednL_toBvarList (x : FVarId) : ∀ (as : List LBTerm) (k : Nat),
    closednL k as = true → closednL (k + 1) (toBvarList x k as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [toBvarList, closednL, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_toBvar x a k h.1, closednL_toBvarList x as k h.2⟩

theorem closednB_toBvarAlts (x : FVarId) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    closednB k bs = true → closednB (k + 1) (toBvarAlts x k bs) = true
  | [], _, _ => rfl
  | (ns, b) :: bs, k, h => by
    simp only [toBvarAlts, closednB, Bool.and_eq_true] at h ⊢
    refine ⟨?_, closednB_toBvarAlts x bs k h.2⟩
    rw [show k + 1 + ns.length = k + ns.length + 1 by omega]
    exact closedn_toBvar x b (k + ns.length) h.1

theorem closednD_toBvarDefs (x : FVarId) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    closednD k ds = true → closednD (k + 1) (toBvarDefs x k ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [toBvarDefs, closednD, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_toBvar x b k h.1, closednD_toBvarDefs x ds k h.2⟩
end

mutual
/-- A free variable of a term in which `x` is turned into a bound variable is a free variable of
the term other than `x`. -/
theorem hasFVar_toBvar (x y : FVarId) : ∀ (t : LBTerm) (k : Nat),
    hasFVar y (toBvar x k t) = true → hasFVar y t = true ∧ y ≠ x
  | .box, _, h | .bvar _, _, h | .const _, _, h | .prim _, _, h => by
    simp [toBvar, hasFVar] at h
  | .fvar z, k, h => by
    simp only [toBvar] at h
    split at h
    · simp [hasFVar] at h
    · rename_i hz
      refine ⟨h, fun hyx => hz ?_⟩
      have hyz := (fvarId_beq_iff y z).mp (by simpa [hasFVar] using h)
      subst hyz hyx
      exact (fvarId_beq_iff _ _).mpr rfl
  | .lambda _ b, k, h => hasFVar_toBvar x y b (k + 1) h
  | .letIn _ v b, k, h => by
    simp only [toBvar, hasFVar, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact ⟨.inl (hasFVar_toBvar x y v k h).1, (hasFVar_toBvar x y v k h).2⟩
    · exact ⟨.inr (hasFVar_toBvar x y b (k + 1) h).1, (hasFVar_toBvar x y b (k + 1) h).2⟩
  | .app a b, k, h => by
    simp only [toBvar, hasFVar, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact ⟨.inl (hasFVar_toBvar x y a k h).1, (hasFVar_toBvar x y a k h).2⟩
    · exact ⟨.inr (hasFVar_toBvar x y b k h).1, (hasFVar_toBvar x y b k h).2⟩
  | .construct _ _ args, k, h => hasFVarL_toBvarList x y args k h
  | .case (_, _) d alts, k, h => by
    simp only [toBvar, hasFVar, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact ⟨.inl (hasFVar_toBvar x y d k h).1, (hasFVar_toBvar x y d k h).2⟩
    · exact ⟨.inr (hasFVarB_toBvarAlts x y alts k h).1, (hasFVarB_toBvarAlts x y alts k h).2⟩
  | .proj _ e, k, h => hasFVar_toBvar x y e k h
  | .fix defs _, k, h => by
    simp only [toBvar, hasFVar] at h ⊢
    exact hasFVarD_toBvarDefs x y defs _ h

theorem hasFVarL_toBvarList (x y : FVarId) : ∀ (as : List LBTerm) (k : Nat),
    hasFVarL y (toBvarList x k as) = true → hasFVarL y as = true ∧ y ≠ x
  | [], _, h => by simp [toBvarList, hasFVarL] at h
  | a :: as, k, h => by
    simp only [toBvarList, hasFVarL, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact ⟨.inl (hasFVar_toBvar x y a k h).1, (hasFVar_toBvar x y a k h).2⟩
    · exact ⟨.inr (hasFVarL_toBvarList x y as k h).1, (hasFVarL_toBvarList x y as k h).2⟩

theorem hasFVarB_toBvarAlts (x y : FVarId) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    hasFVarB y (toBvarAlts x k bs) = true → hasFVarB y bs = true ∧ y ≠ x
  | [], _, h => by simp [toBvarAlts, hasFVarB] at h
  | (ns, b) :: bs, k, h => by
    simp only [toBvarAlts, hasFVarB, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact ⟨.inl (hasFVar_toBvar x y b _ h).1, (hasFVar_toBvar x y b _ h).2⟩
    · exact ⟨.inr (hasFVarB_toBvarAlts x y bs k h).1, (hasFVarB_toBvarAlts x y bs k h).2⟩

theorem hasFVarD_toBvarDefs (x y : FVarId) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    hasFVarD y (toBvarDefs x k ds) = true → hasFVarD y ds = true ∧ y ≠ x
  | [], _, h => by simp [toBvarDefs, hasFVarD] at h
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [toBvarDefs, hasFVarD, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact ⟨.inl (hasFVar_toBvar x y b k h).1, (hasFVar_toBvar x y b k h).2⟩
    · exact ⟨.inr (hasFVarD_toBvarDefs x y ds k h).1, (hasFVarD_toBvarDefs x y ds k h).2⟩
end

end Steps

end EraseProof
