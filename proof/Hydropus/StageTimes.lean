import Hydropus.Compile
import Middle.Inline.Hyd.StatementTimes

/-!
# The time of each stage of `validate`

`stageTimes ms say e` runs the stages of `validate` for the term `e` with the front `.kernel`, in their order, with a line for each: the source (`sourceOf`), for a program with
primitive types its own source (`sourceP`), the choice of the proofs, the pass (`Statement.run`, with a line for each declaration that takes `ms` milliseconds), and the build of the typed
environment of the result. `sourceCheckedP` is the model for the rounds. `Hydropus/StatementNative.lean` copies it as machine code, as the shell tool has the compiler.

This is a tool for measurements: no theorem and no command uses it.
-/

open Lean Meta
open Middle.Inline.Hyd (envFuels Statement.runTimes Statement.State.result)
open Middle.Inline.Arr (sourceP bigP unreadProofs hideable envOf)

namespace Hydropus

/-- `x` with its time. -/
def staged {α : Type} (say : String → IO Unit) (n : String) (x : MetaM α) : MetaM α := do
  say s!"@{n}"
  let t ← EraseProof.MachineEnv.Lazy.threadMs
  let c ← IO.monoMsNow
  let a ← withCurrHeartbeats x
  say s!"{n}: {(← EraseProof.MachineEnv.Lazy.threadMs) - t} ms, {(← IO.monoMsNow) - c} ms by the clock"
  return a

/-- The pass and the build after it, for the source `s`. The declarations that are refused, if the program needs one. -/
def passStages (ms : Nat) (say : String → IO Unit) (s : RCBDriver.Source) (skip : NameSet) : MetaM (List Name) := do
  let u := s.toUserSource
  let r ← staged say "pass" (return (← Statement.runTimes ms say none u skip).result u)
  say s!"  axioms {r.axs}"
  if let some w := r.refused then
    say s!"  REFUSED {(w.take 300).toString}"
    return r.bad
  let ans ← staged say "second build (envOf)" (IO.lazyPure fun _ => envOf (envFuels none) r.source)
  say s!"  {match ans with | .ok _ => "accepted" | .error w => s!"REFUSED {(w.take 300).toString}"}"
  return List.nil

/-- The rounds of `sourceCheckedP`. -/
def primStages (ms : Nat) (say : String → IO Unit) (e : Lean.Expr) : (rounds : Nat) → (defs : List Name) → MetaM Unit
  | 0, _ => say "too many rounds"
  | rounds + 1, defs => do
    let s ← staged say s!"sourceP, {defs.length} definitions as axioms" (sourceP e defs)
    say s!"  {s.user.names.length} names, {s.replaced.length} replaced"
    let big ← staged say "bigP" (IO.lazyPure fun _ => (bigP s).filter (!defs.contains ·))
    if !big.isEmpty then return ← primStages ms say e rounds (defs ++ big)
    let skip ← staged say "unreadProofs" (IO.lazyPure fun _ => unreadProofs s)
    let bad ← passStages ms say s skip
    unless bad.isEmpty do
      let new := ((hideable s bad).map (Middle.Word.swapOf s.words)).filter (!defs.contains ·)
      if new.isEmpty then say "refused" else primStages ms say e rounds (defs ++ new)

/-- **The time of each stage of `validate`** for the term `e`. -/
def stageTimes (ms : Nat) (say : String → IO Unit) (e : Lean.Expr) : MetaM Unit := do
  let o ← staged say "sourceOf" (sourceOf {} e)
  say s!"  {o.user.names.length} names, {o.replaced.length} replaced"
  let prim ← staged say "hasPrims" (IO.lazyPure fun _ => hasPrims o)
  say s!"  primitive types: {prim}"
  if prim then primStages ms say e 8 List.nil else discard <| passStages ms say o {}
  say "end"

end Hydropus
