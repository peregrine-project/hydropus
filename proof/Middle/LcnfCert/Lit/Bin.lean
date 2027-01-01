import EraseProof.Target
import EraseProof.TargetFacts
import EraseProof.TargetLift
import LM.Init.Numeral

/-!
# A term of logarithmic size with the value of a numeral

`binT i k`: a closed λ□ term over the constructors of the inductive type `i`, made from the binary digits of `k`, whose value is the numeral of
`k` (`binT_eval`). The eraser's output has such a term, as the body of a constant, for a literal too large for a unary numeral.
-/

open Lean EraseProof

namespace LcnfGen.Lit

local notation "[]" => List.nil

/-- `fix f n. match n with 0 => 0 | m + 1 => f m + 2`. -/
def dblD (i : InductiveId) : List (@FixDef LBTerm) :=
  List.cons ⟨.anon, .lambda .anon (.case (i, 0) (.bvar 0) (List.cons ([], .construct i 0 []) (List.cons (List.cons .anon [],
    .app (.construct i 1 []) (.app (.construct i 1 []) (.app (.bvar 2) (.bvar 0)))) []))), 0⟩ []

/-- `2 * a`. -/
def dbl (i : InductiveId) (a : LBTerm) : LBTerm := .app (.fix (dblD i) 0) a

/-- `k` by its binary digits. -/
def binT (i : InductiveId) (k : Nat) : LBTerm :=
  if h : k = 0 then .construct i 0 []
  else if k % 2 = 0 then dbl i (binT i (k / 2)) else .app (.construct i 1 []) (dbl i (binT i (k / 2)))
termination_by k
decreasing_by all_goals omega

theorem binT_closed (i : InductiveId) (d k : Nat) : closedn d (binT i k) = true ∧ ∀ y, hasFVar y (binT i k) = false := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    have hd : closedn d (.fix (dblD i) 0) = true := by simp [dblD, closedn, closednD, closednB, closednL]
    have hf : ∀ y, hasFVar y (.fix (dblD i) 0) = false := fun y => by simp [dblD, hasFVar, hasFVarD, hasFVarB, hasFVarL]
    unfold binT
    split
    · exact ⟨rfl, fun _ => rfl⟩
    · rename_i h
      obtain ⟨h1, h2⟩ := ih (k / 2) (by omega)
      split
      · exact ⟨by rw [dbl, closedn, hd, h1]; rfl, fun y => by rw [dbl, hasFVar, hf y, h2 y]; rfl⟩
      · exact ⟨by rw [dbl, closedn, closedn, hd, h1]; rfl, fun y => by rw [dbl, hasFVar, hasFVar, hf y, h2 y]; rfl⟩

/-- The two constructors of `Nat`, as the environment declares them. -/
structure NatCtors (L : GlobalDeclarations) (i : InductiveId) : Prop where
  zero : ∃ m o c, lookupCtor L i 0 = some (m, o, c) ∧ m.npars = 0 ∧ c.nargs = 0 ∧ o.propositional = false
  succ : ∃ m o c, lookupCtor L i 1 = some (m, o, c) ∧ m.npars = 0 ∧ c.nargs = 1 ∧ o.propositional = false

variable {L : GlobalDeclarations} {i : InductiveId}

theorem NatCtors.app (h : NatCtors L i) {a v : LBTerm} (ha : LBEval defaultFlags L a v) :
    LBEval defaultFlags L (.app (.construct i 1 []) a) (.app (.construct i 1 []) v) := by
  obtain ⟨m, o, c, hl, h1, h2, -⟩ := h.succ
  exact .construct (args := []) rfl hl (.atom (by simp [lbAtom, defaultFlags, hl])) (by simp [h1, h2]) ha

theorem NatCtors.num (h : NatCtors L i) : ∀ k, LBEval defaultFlags L (LM.Init.numL i k) (LM.Init.numL i k)
  | 0 => by
    obtain ⟨m, o, c, hl, -⟩ := h.zero
    exact .atom (by simp [LM.Init.numL, lbAtom, defaultFlags, hl])
  | k + 1 => h.app (h.num k)

/-- `dbl` of a term with the value `k` has the value `2 * k`. -/
theorem NatCtors.dbl (h : NatCtors L i) : ∀ (k : Nat) {a : LBTerm}, LBEval defaultFlags L a (LM.Init.numL i k) →
    LBEval defaultFlags L (dbl i a) (LM.Init.numL i (2 * k)) := by
  intro k
  induction k with
  | zero =>
    intro a ha
    obtain ⟨m, o, c, hl, h1, h2, h3⟩ := h.zero
    refine .fix (argsv := []) rfl (.atom rfl) ha rfl (.beta (.atom rfl) (h.num 0) ?_)
    simp only [EraseProof.csubst, csubstB, csubstL]
    refine .iota (args := []) (cdecl := c) rfl (h.num 0) (by simp [ctorIsPropParsDecl, hl, h1, h3]) rfl (by simp [h2]) rfl ?_
    exact h.num 0
  | succ k ih =>
    intro a ha
    obtain ⟨m, o, c, hl, h1, h2, h3⟩ := h.succ
    refine .fix (argsv := []) rfl (.atom rfl) ha rfl (.beta (.atom rfl) (h.num (k + 1)) ?_)
    simp only [EraseProof.csubst, csubstB, csubstL]
    refine .iota (args := List.cons (LM.Init.numL i k) []) (cdecl := c) rfl (h.num (k + 1)) (by simp [ctorIsPropParsDecl, hl, h1, h3]) rfl
      (by simp [h2]) rfl ?_
    have e : LM.Init.numL i (2 * (k + 1)) = .app (.construct i 1 []) (.app (.construct i 1 []) (LM.Init.numL i (2 * k))) := rfl
    rw [e]
    exact h.app (h.app (ih (h.num k)))

/-- **The value of `binT i k` is the numeral of `k`.** -/
theorem binT_eval (h : NatCtors L i) (k : Nat) : LBEval defaultFlags L (binT i k) (LM.Init.numL i k) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    unfold binT
    split
    · rename_i h0; subst h0; exact h.num 0
    · rename_i h0
      have h1 := h.dbl (k / 2) (ih (k / 2) (by omega))
      split
      · rw [show 2 * (k / 2) = k by omega] at h1; exact h1
      · have := h.app h1
        rw [show LBTerm.app (.construct i 1 []) (LM.Init.numL i (2 * (k / 2))) = LM.Init.numL i (2 * (k / 2) + 1) from rfl,
          show 2 * (k / 2) + 1 = k by omega] at this
        exact this

end LcnfGen.Lit
