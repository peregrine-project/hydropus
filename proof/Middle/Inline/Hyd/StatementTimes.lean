import Middle.Inline.Hyd.Statement
import EraseProof.MachineEnv.EnvTimes

/-!
# The time of each declaration in the pass over a program

`runTimes` is `Statement.run` with a line for each step that takes `ms` milliseconds.

This is a tool for measurements (`Hydropus/StageTimes.lean`): no theorem mentions it.
-/

open Lean Erasure EraseProof
open EraseProof.MachineEnv.Lazy (threadMs)

namespace Middle.Inline.Hyd.Statement

/-- `f ()` with a line of its time, if that is at least `ms`. The line `@n` comes before it, for a script that stops by a limit. -/
def timedIO {α : Type} (ms : Nat) (say : String → IO Unit) (total : IO.Ref Nat) (n : Name) (f : Unit → α) : IO α := do
  say s!"@{n}, after {← total.get} ms"
  let t ← threadMs
  let r ← IO.lazyPure f
  let d := (← threadMs) - t
  total.modify (· + d)
  if d ≥ ms then say s!"  {n}: {d} ms"
  return r

/-- `run` with the time of each step. -/
def runTimes (ms : Nat) (say : String → IO Unit) (fuel : Option Nat) (u : Prep.UserSource) (skip : NameSet := {}) : IO State := do
  let total ← IO.mkRef 0
  let s ← run (m := IO) (timedIO ms say total) fuel u skip
  say s!"  the pass: {← total.get} ms in the checks, {s.axs.size} axioms, refused {s.bad.toList.map fun p => s!"{p.1}: {(p.2.take 200).toString}"}"
  return s

end Middle.Inline.Hyd.Statement
