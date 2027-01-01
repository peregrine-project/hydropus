import Middle.Inline.Hyd.SinkSim

/-!
# The pass does not keep divergence: a counterexample

`main := let a := 0; let x := loop a; return a`, where `loop a := loop a`. The program runs forever, and the pass leaves out `x`, which no path
uses. So the statement for divergence that the optimiser has (`optRounds_div`) is false for this pass. It would hold with a check that the call which
moves ends. `sinkDs_num` (`SinkSim.lean`) is the statement that holds; the stage of the copies, where the pass is, had no other before.

The two runs are theorems (`cex_source`, `cex_target`). That the pass makes the second program from the first is a test (`#guard`) and not a theorem: the
heuristics of the pass are `partial`, so the kernel does not unfold them.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Sink

open LcnfProof.Impure
open Middle.M4 (Prims progP)

private def v (n : Nat) : FVarId := ⟨.num .anonymous n⟩
private def lt (n : Nat) (e : LetValue .impure) (k : C) : C := .let ⟨v n, .anonymous, .bvar 0, e⟩ k
private def dcl (f : Name) (ps : Array (Param .impure)) (b : C) : Decl .impure :=
  { name := f, levelParams := [], type := .bvar 0, params := ps, value := .code b, inlineAttr? := none }

/-- The body of `loop`. -/
def loopB : C := lt 1 (.fap `loop #[.fvar (v 0)]) (.return (v 1))
def mainB : C := lt 0 (.lit (.nat 0)) (lt 1 (.fap `loop #[.fvar (v 0)]) (.return (v 0)))
def cexDs : Array (Decl .impure) := #[dcl `main #[] mainB, dcl `loop #[⟨v 0, .anonymous, .bvar 0, false⟩] loopB]
def noPrims : Prims := fun _ => none

theorem loop_timeout : ∀ n vs, vs.length = 1 → callDecl (progP noPrims cexDs) n `loop vs = .timeout
  | 0, _, _ => by simp only [callDecl]
  | 1, [_], _ => rfl
  | 2, [_], _ => rfl
  | 3, [_], _ => rfl
  | n + 4, [u], _ => by
    have ih := loop_timeout (n + 1) [u] rfl
    have h : callDecl (progP noPrims cexDs) (n + 4) `loop [u] =
        (callDecl (progP noPrims cexDs) (n + 1) `loop [u]).bind fun w => evalCode (progP noPrims cexDs) (n + 2) [(v 1, w), (v 0, u)] (.return (v 1)) := rfl
    rw [h, ih]; rfl

/-- The program runs forever. -/
theorem cex_source : ∀ n, evalDecl (progP noPrims cexDs) n `main = .timeout
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
    have h : evalDecl (progP noPrims cexDs) (n + 3) `main =
        (callDecl (progP noPrims cexDs) n `loop [.num 0]).bind fun w =>
          evalCode (progP noPrims cexDs) (n + 1) [(v 1, w), (v 0, .num 0)] (.return (v 0)) := rfl
    rw [h, loop_timeout n _ rfl]; rfl

/-- The program after the pass. -/
def cexDs' : Array (Decl .impure) := #[dcl `main #[] (lt 0 (.lit (.nat 0)) (.return (v 0))), dcl `loop #[⟨v 0, .anonymous, .bvar 0, false⟩] loopB]

/-- It returns `0`. -/
theorem cex_target : evalDecl (progP noPrims cexDs') 3 `main = .ok (.num 0) := rfl

#guard (sinkDs {} 8 cexDs).size == 2 && (sinkDs {} 8 cexDs)[0]! == cexDs'[0]! && (sinkDs {} 8 cexDs)[1]! == cexDs'[1]!

end Middle.Inline.Hyd.Sink
