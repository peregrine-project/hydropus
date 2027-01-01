import Hydropus.IO.Test

/-!
# Tests: functions `Nat → Nat` at small and large inputs

The modules of the compiler run in VeIR's interpreter. The result is a tagged word below `2^63` and a number object above, as `code_of_runs_word` says.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink

namespace Hydropus.IO.Test.Word

def add2 (x : Nat) : Nat := x + 2
def dbl (x : Nat) : Nat := x + x
def dblRec (x : Nat) : Nat := Nat.rec 0 (fun _ s => s + 2) x
/-- The result is small, a value on the way is not. -/
def viaBig (x : Nat) : Nat := (x * x) / (x + 1)
/-- A value on the way of `2^63` or more, and a result below. -/
def half (x : Nat) : Nat := (x + 2) / 4

/-- The linked side of the other tests (`Rc0.rtH`) has only `pg_alloc` and `pg_free`, so it is no `NumLink`: a run that makes a number object is
undefined there. This one has the allocator of the numbers too, with the functions of `NumLink`, and each number kernel fails, so that a run that needs a
kernel shows as a failure. -/
def rtN : Middle.RouteRR.Rc0.RcRt :=
  ⟨fun s => if s = sym "pg_alloc" then some pgAlloc else if s = sym "pg_free" then some pgFreeModel
    else if s = sym "pg_num_alloc" then some pgAlloc else if s = sym "pg_num_free" then some pgFreeModel
    else if PureVeir.Proof.Mpn.kernelNames.any (fun n => s = sym n) then some (fun _ _ => .fail none) else PureVeirTest.VeirCheck.externalsRC s,
    by simp, by rw [ite_eq_right (by decide), ite_eq_left rfl]⟩
def startN (q : Middle.RouteRR.RcM.VBuilt) : MemoryState := q.m₀ rtN (2 ^ 32)
def oracleN (q : Middle.RouteRR.RcM.VBuilt) : CallOracle := interpretSym (q.M rtN)

/-- At each input: the word of `f x` if `f x < 2^63`, and otherwise a result that is no tagged word; in λpure always the number `f x`. -/
def check (n : Name) (f : Nat → Nat) (inputs : List Nat) : CoreM Unit := do
  let q ← moduleOf isFunB n
  let s ← (sourceOf {} (mkConst n)).run'
  let .ok ds := kernelPure ({} : Config).route.box s.src | throwError "refused"
  for x in inputs do
    let pure := pureNum? ds 3000 (.app .main (.num x))
    unless pure = some (f x) do throwError "{n} at {x}: λpure {repr pure}, expected {f x}"
    match runObs (oracleN q) (.app .main (.num x)) (startN q) with
    | .ok (m, v) =>
      let live := ((fresh (startN q) m).filter (·.live)).length
      let want := if f x < 2 ^ 63 then some (f x) else none
      unless unbox v = want do throwError "{n} at {x}: {repr (unbox v)}, expected {repr want}"
      unless (live = 0) = (f x < 2 ^ 63) do throwError "{n} at {x}: {live} live objects"
    | .ub _ => throwError "{n} at {x}: undefined behaviour"
    | .fail _ => throwError "{n} at {x}: failure"

#eval check ``add2 add2 #[0, 5, 2 ^ 32, 2 ^ 62, 2 ^ 63 - 3, 2 ^ 63 - 2, 2 ^ 63 - 1].toList
#eval check ``dbl dbl #[0, 5, 2 ^ 32, 2 ^ 62 - 1, 2 ^ 62, 2 ^ 63 - 1].toList
#eval check ``dblRec dblRec #[0, 5, 100].toList
#eval check ``viaBig viaBig #[0, 5].toList
#eval check ``half half #[0, 5, 2 ^ 62, 2 ^ 63 - 3].toList

/-- At inputs with a value on the way of `2^63` or more, where the run can need a number kernel, which fails here: λpure gives `f x`, and the run in VeIR
returns the word of `f x` or fails; it is not undefined. -/
def checkKernel (n : Name) (f : Nat → Nat) (inputs : List Nat) : CoreM Unit := do
  let q ← moduleOf isFunB n
  let s ← (sourceOf {} (mkConst n)).run'
  let .ok ds := kernelPure ({} : Config).route.box s.src | throwError "refused"
  for x in inputs do
    unless pureNum? ds 3000 (.app .main (.num x)) = some (f x) do throwError "{n} at {x}: λpure"
    match runObs (oracleN q) (.app .main (.num x)) (startN q) with
    | .ok (_, v) => unless unbox v = some (f x) do throwError "{n} at {x}: {repr (unbox v)}, expected {f x}"
    | .ub _ => throwError "{n} at {x}: undefined behaviour"
    | .fail _ => pure ()

#eval checkKernel ``viaBig viaBig #[2 ^ 32, 2 ^ 62, 2 ^ 63 - 1].toList
#eval checkKernel ``half half #[2 ^ 63 - 2, 2 ^ 63 - 1].toList

/-- The driver refuses an input of `2^63`, which `box` would cut off. -/
def checkRefused : CoreM Unit := do
  let q ← moduleOf isFunB ``add2
  match runObs (oracle q) (.app .main (.num (2 ^ 63))) (start q) with
  | .ub _ => pure ()
  | _ => throwError "not refused"
#eval checkRefused

end Hydropus.IO.Test.Word
