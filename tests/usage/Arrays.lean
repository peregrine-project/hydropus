import Hydropus.Command

/-!
# Test: programs with built-in data go their way by themselves

Run from `proof/Middle` after `lake build HydropusCommand Hydropus.Backend`: `lake env lean ../../tests/usage/Arrays.lean`. No option tells the command that a program
has arrays, bytes, characters, `Int`, words or `Float`. The test starts no other program: `FeaturesTable.lean` runs the executables. Strings are only there, since
their source takes minutes in Lean's interpreter.
-/

namespace Arrays

def push : Nat := (#[1, 2, 3].push 4).size
def map : Nat := (#[1, 2, 3].map (· * 2)).foldl (· + ·) 0
def bytes : Nat := ((ByteArray.empty.push 200).push 100).data.foldl (fun s b => s + b.toNat) 0
@[noinline] def less (a b : Float) : Bool := a < b
def float : Nat := if less (Float.ofBits 4613937818241073152) (Float.ofBits 4616189618054758400) then 1 else 0
def char : Nat := 'a'.toNat + 1
def int : Nat := ((3 : Int) - 5).natAbs
def word : Nat := ((200 : UInt8) + 100).toNat
def log : Nat := #[Nat.log2 1000].size + Nat.log2 1000
def plain : Nat := 2 + 3

end Arrays

open Arrays

/-- info: 4 -/
#guard_msgs (info, drop warning) in #hydropus eval push
/-- info: 12 -/
#guard_msgs (info, drop warning) in #hydropus eval map
/-- info: 300 -/
#guard_msgs (info, drop warning) in #hydropus eval bytes
/-- info: 1 -/
#guard_msgs (info, drop warning) in #hydropus eval float
/-- info: 98 -/
#guard_msgs (info, drop warning) in #hydropus eval char
/-- info: 2 -/
#guard_msgs (info, drop warning) in #hydropus eval int
/-- info: 44 -/
#guard_msgs (info, drop warning) in #hydropus eval word
/-- info: 10 -/
#guard_msgs (info, drop warning) in #hydropus eval log

/-! ## The theorem of each front -/

/-- info: The correctness theorem applies (Hydropus.compile_correct_prims_replaced) -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate push
/-- info: The correctness theorem for programs with arrays applies (Hydropus.compile_correct_arrays) -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate push with { front := .compiler }
-- a program without them keeps its theorem
/-- info: The correctness theorem applies (Hydropus.kernel_correct: value). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate plain

/-! ## A pass that is left out: also here -/

/-- info: 12 -/
#guard_msgs (info, drop warning) in #hydropus eval map with { without := ["unread", "sink"] }
/-- info: 12 -/
#guard_msgs (info, drop warning) in #hydropus eval map with { front := .compiler, without := ["moves", "copies"] }
/-- error: option `without`: there is no pass `nonsense` -/
#guard_msgs (error, drop warning, substring := true) in #hydropus eval map with { without := ["nonsense"] }

/-! ## With `guarantee` the program is compiled by the Lean definitions of its arrays, and the theorem has no open premise -/

/-- No premise is left open: the program has a value, and the module returns it. -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate push with { guarantee := true }

/-! ## The options that have no theorem for these programs -/

/-- error: Hydropus refuses the program. no theorem without an open premise covers the program (option `guarantee`) -/
#guard_msgs (error, drop warning, substring := true) in #hydropus mlir push with { guarantee := true, front := .compiler }
/-- error: Hydropus refuses the program. option `numbers`: a program with arrays -/
#guard_msgs (error, drop warning, substring := true) in #hydropus mlir push with { numbers := .small }

/-! ## A function that keeps Lean's definition is reported by each command, not only by `validate` -/

namespace Arrays
def ones : Nat → Nat
  | 0 => 0
  | n + 1 => ones n + 1
def byArray (n : Nat) : Nat := (Array.replicate n 0).size
@[csimp] theorem ones_eq : @ones = @byArray := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => show ones n + 1 = _; rw [ih]; simp [byArray]
def slow : Nat := ones 6
def slowArray : Nat := #[ones 6].size + ones 6
end Arrays

/-- functions keep Lean's definition although a theorem says that a faster one is equal -/
#guard_msgs (warning, drop info, substring := true) in #hydropus eval slow
/-- info: 7 -/
#guard_msgs (info, drop warning) in #hydropus eval slowArray
