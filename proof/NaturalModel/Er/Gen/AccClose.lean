import NaturalModel.Er.Gen.Walk
import NaturalModel.Struct3.EmitDefK
import EraseProof.TargetLift
import EraseProof.Core.Steps

/-!
# The output of the traversal, closed under a scope

The traversal leaves the variables of the scope free in the output of a node; the walk reads indices. `closeAt d zs t` replaces
the variables of the scope `zs` (the innermost first) by the indices `d, d + 1, …`. An entry `none` is an index of λ□ for which
the source has no variable: a `let` around a recursor. So the output below such a `let` is closed under the scope `none :: zs`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open NaturalModel.Struct3.EmitDefK (noFV noFVL noFVB noFVD)
open NaturalModel.Struct3.Anon (an anL anB anD length_anD)

/-- **The output closed under the scope.** -/
def closeAt : Nat → List (Option FVarId) → LBTerm → LBTerm
  | _, .nil, t => t
  | d, none :: zs, t => closeAt (d + 1) zs t
  | d, some y :: zs, t => closeAt (d + 1) zs (toBvar y d t)

/-- The same for the branches of a match. -/
def closeB : Nat → List (Option FVarId) → List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | _, .nil, t => t
  | d, none :: zs, t => closeB (d + 1) zs t
  | d, some y :: zs, t => closeB (d + 1) zs (toBvarAlts y d t)

section

variable (zs : List (Option FVarId))

theorem closeAt_box (d : Nat) : closeAt d zs .box = .box := by
  induction zs generalizing d with
  | nil => rfl
  | cons z zs ih => cases z <;> exact ih _

theorem closeAt_const (d : Nat) (kn : Kername) : closeAt d zs (.const kn) = .const kn := by
  induction zs generalizing d with
  | nil => rfl
  | cons z zs ih => cases z <;> exact ih _

theorem closeAt_bvar (d i : Nat) : closeAt d zs (.bvar i) = .bvar i := by
  induction zs generalizing d with
  | nil => rfl
  | cons z zs ih => cases z <;> exact ih _

theorem closeAt_lambda (d : Nat) (x : BinderName) (b : LBTerm) :
    closeAt d zs (.lambda x b) = .lambda x (closeAt (d + 1) zs b) := by
  induction zs generalizing d b with
  | nil => rfl
  | cons z zs ih => cases z <;> exact ih _ _

theorem closeAt_letIn (d : Nat) (x : BinderName) (v b : LBTerm) :
    closeAt d zs (.letIn x v b) = .letIn x (closeAt d zs v) (closeAt (d + 1) zs b) := by
  induction zs generalizing d v b with
  | nil => rfl
  | cons z zs ih => cases z <;> exact ih _ _ _

theorem closeAt_app (d : Nat) (f a : LBTerm) : closeAt d zs (.app f a) = .app (closeAt d zs f) (closeAt d zs a) := by
  induction zs generalizing d f a with
  | nil => rfl
  | cons z zs ih => cases z <;> exact ih _ _ _

theorem closeAt_proj (d : Nat) (p : ProjectionInfo) (e : LBTerm) : closeAt d zs (.proj p e) = .proj p (closeAt d zs e) := by
  induction zs generalizing d e with
  | nil => rfl
  | cons z zs ih => cases z <;> exact ih _ _

theorem closeAt_ctor (d : Nat) (i : InductiveId) (c : Nat) :
    closeAt d zs (.construct i c .nil) = .construct i c .nil := by
  induction zs generalizing d with
  | nil => rfl
  | cons z zs ih => cases z <;> exact ih _

theorem closeAt_case (d : Nat) (p : InductiveId × Nat) (m : LBTerm) (bs : List (List BinderName × LBTerm)) :
    closeAt d zs (.case p m bs) = .case p (closeAt d zs m) (closeB d zs bs) := by
  induction zs generalizing d m bs with
  | nil => rfl
  | cons z zs ih => cases z <;> exact ih _ _ _

theorem closeB_nil (d : Nat) : closeB d zs .nil = .nil := by
  induction zs generalizing d with
  | nil => rfl
  | cons z zs ih => cases z <;> exact ih _

theorem closeB_cons (d : Nat) (ns : List BinderName) (b : LBTerm) (bs : List (List BinderName × LBTerm)) :
    closeB d zs ((ns, b) :: bs) = (ns, closeAt (d + ns.length) zs b) :: closeB d zs bs := by
  induction zs generalizing d b bs with
  | nil => rfl
  | cons z zs ih =>
    have h : d + ns.length + 1 = d + 1 + ns.length := by omega
    cases z with
    | none => simp only [closeB, closeAt]; rw [ih, h]
    | some y => simp only [closeB, closeAt, toBvarAlts]; rw [ih, h]

theorem closeAt_mkApps (d : Nat) : ∀ (as : List LBTerm) (f : LBTerm),
    closeAt d zs (mkApps f as) = mkApps (closeAt d zs f) (as.map (closeAt d zs))
  | [], _ => rfl
  | a :: as, f => by simp only [mkApps, List.map_cons, closeAt_mkApps d as, closeAt_app]

/-- A term without free variables is closed already. -/
theorem closeAt_closed (d : Nat) {t : LBTerm} (h : ∀ x, hasFVar x t = false) : closeAt d zs t = t := by
  induction zs generalizing d with
  | nil => rfl
  | cons z zs ih => cases z with
    | none => exact ih _
    | some y => simp only [closeAt]; rw [TargetLift.toBvar_noFVar y t d (h y)]; exact ih _

/-- A variable of the scope becomes the index of its first entry. -/
theorem closeAt_fvar {y : FVarId} (d : Nat) : some y ∈ zs → ∃ i, zs[i]? = some (some y) ∧ closeAt d zs (.fvar y) = .bvar (d + i) := by
  induction zs generalizing d with
  | nil => intro h; cases h
  | cons z zs ih =>
    intro h
    cases z with
    | none =>
      rcases List.mem_cons.1 h with h | h
      · cases h
      · obtain ⟨i, h1, h2⟩ := ih (d + 1) h
        exact ⟨i + 1, h1, h2.trans (by rw [show d + 1 + i = d + (i + 1) by omega])⟩
    | some z =>
      simp only [closeAt, toBvar]
      split
      · rename_i hz
        obtain rfl := (fvarId_beq_iff _ _).1 hz
        exact ⟨0, rfl, closeAt_bvar _ _ _⟩
      · rename_i hz
        rcases List.mem_cons.1 h with h | h
        · cases h; exact absurd ((fvarId_beq_iff _ _).2 rfl) hz
        · obtain ⟨i, h1, h2⟩ := ih (d + 1) h
          exact ⟨i + 1, h1, h2.trans (by rw [show d + 1 + i = d + (i + 1) by omega])⟩

theorem closedn_closeAt (d : Nat) {t : LBTerm} (h : closedn d t = true) : closedn (d + zs.length) (closeAt d zs t) = true := by
  induction zs generalizing d t with
  | nil => exact h
  | cons z zs ih =>
    rw [List.length_cons, show d + (zs.length + 1) = d + 1 + zs.length by omega]
    cases z with
    | none => exact ih _ (TargetLift.closedn_mono t d (d + 1) h (by omega))
    | some y => exact ih _ (Steps.closedn_toBvar y t d h)

end

/-! ## Terms without names of binders -/

mutual
theorem closedn_an : ∀ (t : LBTerm) (k : Nat), closedn k (an t) = closedn k t
  | .box, _ | .bvar _, _ | .fvar _, _ | .const _, _ | .prim _, _ => rfl
  | .lambda _ b, k => by simp only [an, closedn, closedn_an b (k + 1)]
  | .letIn _ v b, k => by simp only [an, closedn, closedn_an v k, closedn_an b (k + 1)]
  | .app a b, k => by simp only [an, closedn, closedn_an a k, closedn_an b k]
  | .construct _ _ as, k => by simp only [an, closedn, closednL_an as k]
  | .case _ d bs, k => by simp only [an, closedn, closedn_an d k, closednB_an bs k]
  | .proj _ e, k => by simp only [an, closedn, closedn_an e k]
  | .fix ds _, k => by simp only [an, closedn, length_anD, closednD_an ds _]
theorem closednL_an : ∀ (as : List LBTerm) (k : Nat), closednL k (anL as) = closednL k as
  | [], _ => rfl
  | a :: as, k => by simp only [anL, closednL, closedn_an a k, closednL_an as k]
theorem closednB_an : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k (anB bs) = closednB k bs
  | [], _ => rfl
  | (ns, b) :: bs, k => by simp only [anB, closednB, List.length_replicate, closedn_an b _, closednB_an bs k]
theorem closednD_an : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k (anD ds) = closednD k ds
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, k => by simp only [anD, closednD, closedn_an b k, closednD_an ds k]
end

mutual
theorem noFV_an_of : ∀ (t : LBTerm), (∀ x, hasFVar x t = false) → noFV (an t) = true
  | .box, _ | .bvar _, _ | .const _, _ | .prim _, _ => rfl
  | .fvar y, h => by have := h y; simp [hasFVar] at this
  | .lambda _ b, h => noFV_an_of b h
  | .letIn _ v b, h => by
    simp only [an, noFV, Bool.and_eq_true]
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    exact ⟨noFV_an_of v fun x => (h x).1, noFV_an_of b fun x => (h x).2⟩
  | .app v b, h => by
    simp only [an, noFV, Bool.and_eq_true]
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    exact ⟨noFV_an_of v fun x => (h x).1, noFV_an_of b fun x => (h x).2⟩
  | .construct _ _ as, h => noFVL_an_of as h
  | .case _ d bs, h => by
    simp only [an, noFV, Bool.and_eq_true]
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    exact ⟨noFV_an_of d fun x => (h x).1, noFVB_an_of bs fun x => (h x).2⟩
  | .proj _ e, h => noFV_an_of e h
  | .fix ds _, h => noFVD_an_of ds h
theorem noFVL_an_of : ∀ (as : List LBTerm), (∀ x, hasFVarL x as = false) → noFVL (anL as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [anL, noFVL, Bool.and_eq_true]
    simp only [hasFVarL, Bool.or_eq_false_iff] at h
    exact ⟨noFV_an_of a fun x => (h x).1, noFVL_an_of as fun x => (h x).2⟩
theorem noFVB_an_of : ∀ (bs : List (List BinderName × LBTerm)), (∀ x, hasFVarB x bs = false) → noFVB (anB bs) = true
  | [], _ => rfl
  | (_, a) :: as, h => by
    simp only [anB, noFVB, Bool.and_eq_true]
    simp only [hasFVarB, Bool.or_eq_false_iff] at h
    exact ⟨noFV_an_of a fun x => (h x).1, noFVB_an_of as fun x => (h x).2⟩
theorem noFVD_an_of : ∀ (ds : List (@FixDef LBTerm)), (∀ x, hasFVarD x ds = false) → noFVD (anD ds) = true
  | [], _ => rfl
  | ⟨_, a, _⟩ :: as, h => by
    simp only [anD, noFVD, Bool.and_eq_true]
    simp only [hasFVarD, Bool.or_eq_false_iff] at h
    exact ⟨noFV_an_of a fun x => (h x).1, noFVD_an_of as fun x => (h x).2⟩
end

end NaturalModel.E4.Gen
