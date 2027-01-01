import Hydropus.Backend
import Hydropus.IO.TestReview

/-!
# Test: what the command asks of a module for a driver

Run from `proof/Middle` after `lake build Hydropus.Backend Hydropus.IO.TestReview`: `lake env lean ../../tests/usage/IORefuse.lean`.

`checkIO` refuses a module without its own number functions, and nothing else. `r1` of `TestReview.lean` was refused by a check of the sizes, since the
emitted code was undefined when a driver applied its closure. It is accepted now, and `TestReview.lean` runs it.
-/

open Lean Hydropus Hydropus.IO.Test

/-- The message of `checkIO` for the option `io`, or nothing. -/
def refusal (io : InputMode) (big : Bool) : Option String :=
  match checkIO { io } { pure := r1, text := "", big } with
  | .ok () => none
  | .error r => some (toString r)

#eval show CoreM Unit from do
  let has (m : Option String) (w : String) := m.any fun s => (s.splitOn w).length > 1
  for io in List.cons InputMode.function (List.cons InputMode.program List.nil) do
    unless refusal io true == none do throwError "with its own number functions: {repr (refusal io true)}"
    unless has (refusal io false) "its own number functions" do throwError "small: {repr (refusal io false)}"
  unless refusal .none true == none && refusal .none false == none do throwError "without the option: {repr (refusal .none true)}"
  match reviewOne with
  | .ok _ => IO.println "ok: r1 is accepted and runs; a module without its own number functions is refused"
  | .error e => throwError e
