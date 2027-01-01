import LcnfProof.KlSim.Check

/-!
# The λ□ evaluator with a unary numeral as one step

`evalN` is `lbEvalFuel` with one more case: a unary numeral is a value and is not evaluated. `lbEvalFuel` needs a fuel above `n` for
the literal `n`, so with a fixed fuel a check refuses programs with larger literals. `evalN_sound`: a result is the value.
-/

open Lean Lean.Compiler.LCNF

set_option autoImplicit false

namespace LcnfProof.KlSim
open EraseProof

/-- The constructors `0` and `1` of `i` are those of a unary number: both exist, and the second takes an argument. -/
def numCtorsB (lenv : GlobalDeclarations) (i : InductiveId) : Bool :=
  (lookupCtor lenv i 0).isSome &&
    match lookupCtor lenv i 1 with
    | some (m, _, c) => decide (0 < m.npars + c.nargs)
    | none => false

open NaturalModel.LBEvalFuel in
theorem lbEvalFuel_numL {lenv : GlobalDeclarations} {i : InductiveId} (h : numCtorsB lenv i = true) :
    ∀ n, lbEvalFuel (n + 2) lenv (LM.Init.numL i n) = some (LM.Init.numL i n) := by
  simp only [numCtorsB, Bool.and_eq_true] at h
  obtain ⟨h0, h1⟩ := h
  intro n
  induction n with
  | zero => simp [lbEvalFuel, step, LM.Init.numL, h0]
  | succ n ih =>
    split at h1
    · rename_i m d c hc
      have h1 := of_decide_eq_true h1
      rw [show LM.Init.numL i (n + 1) = .app (.construct i 1 List.nil) (LM.Init.numL i n) from rfl, lbEvalFuel]
      have hS : lbEvalFuel (n + 2) lenv (.construct i 1 List.nil) = some (.construct i 1 List.nil) := by
        simp [lbEvalFuel, step, hc]
      simp only [step, ih, hS]
      simp [appStep, decompApps, hc, h1]
    · cases h1

/-- `t` is a unary numeral, which is a value. -/
def numValueB (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  match numVal? t with
  | some (i, _) => numCtorsB lenv i
  | none => false

/-- **The evaluator `lbEvalFuel`, with a unary numeral as one step.** -/
def evalN : Nat → GlobalDeclarations → LBTerm → Option LBTerm
  | 0, _, _ => none
  | n + 1, lenv, t => if numValueB lenv t then some t else NaturalModel.LBEvalFuel.step (evalN n lenv) lenv t

theorem evalN_sound {n : Nat} {lenv : GlobalDeclarations} {t v : LBTerm} (h : evalN n lenv t = some v) :
    LBEval defaultFlags lenv t v := by
  induction n generalizing t v with
  | zero => cases h
  | succ n ih =>
    unfold evalN at h
    split at h
    · rename_i hb
      cases h
      unfold numValueB at hb
      split at hb
      · rename_i i m hm
        rw [numVal?_sound hm]
        exact NaturalModel.LBEvalFuel.lbEvalFuel_sound (lbEvalFuel_numL hb m)
      · cases hb
    · exact NaturalModel.LBEvalFuel.step_sound (fun _ _ => ih) t v h

end LcnfProof.KlSim
