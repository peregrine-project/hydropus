import Lean.CoreM

/-!
# A time limit around any check of the command

The checks of the premises are pure functions, and one step of them can take minutes: a conversion that unfolds a large numeral. A look at the clock between
two declarations (`Deadline`, `Hydropus/Guaranteed.lean`) does not end such a step. `within` runs an action in a thread of its own and stops to wait at the limit.

No theorem speaks about this file. Without an answer the command says that the premise is not proved, so a limit costs a program and never gives a wrong one.
-/

set_option autoImplicit false

open Lean

namespace Hydropus

/-- **`x` with a limit in seconds**: its result, or `none` if it has not ended by then. The state of `x` is taken over only if it ended, and an error of `x` is thrown.
A pure function cannot be stopped from outside: after the limit its thread goes on until it ends or the process does, and nobody reads its result. Parts of `x`
in `CoreM` stop at their next look at the token. An interruption of the caller interrupts `x`.

The clock is in a thread of its own too, and the caller waits for that thread with `IO.wait`: a caller that sleeps keeps its worker, and with `-j1` that is the only one, so the
tasks that `x` starts would never run. -/
def within {α : Type} (seconds : Nat) (x : CoreM α) : CoreM (Option α) := do
  let token ← IO.CancelToken.new
  let task ← EIO.asTask (prio := .dedicated) <| (withCurrHeartbeats x).run { ← read with cancelTk? := some token } (← get)
  let last := (← IO.monoMsNow) + 1000 * seconds
  let caller? := (← read).cancelTk?
  let clock ← BaseIO.asTask (prio := .dedicated) do
    let mut pause : UInt32 := 1
    while !(← IO.hasFinished task) do
      if (← IO.monoMsNow) ≥ last then return
      if let some tk := caller? then if ← tk.isSet then return
      IO.sleep pause
      pause := min 20 (2 * pause)
  IO.wait clock
  unless ← IO.hasFinished task do
    token.set
    Core.checkInterrupted
    return none
  match task.get with
  | .ok (a, s) =>
    set s
    return some a
  | .error ex => throw ex

/-- What the command says where the check `what` has not ended after the limit. -/
def limitMessage (seconds : Nat) (what : String) : String :=
  s!"{what} has not ended after {seconds} s (option `timeLimit`), so it is not known whether the premise holds"

end Hydropus
