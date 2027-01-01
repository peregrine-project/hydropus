import Hydropus.Command

/-!
# Test: a program that calls a function which the model of the theorem does not have

Run from `proof/Middle` after `lake build HydropusCommand`: `lake env lean ../../tests/usage/NoModel.lean`. The compiler has the builtin `Prim.subShift` as a call of
the C function `prim_sub_shift`. In the model of the correctness theorem such a call fails, so for a run that makes it the theorem would be true and
say nothing. At the default options the pass `kernels` puts a function of the program in the place of the builtin, and the theorem applies. Without the pass (`without := ["kernels"]` or
`optimize := false`) `validate` and the options `checked` and `guarantee` refuse the program with this reason, for each choice of the module.
-/

@[extern "prim_sub_shift"] def Prim.subShift (a b s : Nat) : Nat := (a - b) >>> s

namespace NoModel

def loop : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => loop n (Prim.subShift a n 1)

def useShift : Nat := loop 3 1000

/-- The same number without the builtin. -/
def plainLoop : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => plainLoop n ((a - n) >>> 1)

def plain : Nat := plainLoop 3 1000

end NoModel

open NoModel

/-! ## With the pass `kernels` -/

/-- info: The correctness theorem applies (Hydropus.kernel_correct: value). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate useShift
/-- Conclusion (Route.CorrectPart): the program returns its number, of any size -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate useShift

/-! ## Without the pass there is no theorem for the run that calls it -/

/-- error: The correctness theorem does not apply. -/
#guard_msgs (error, drop warning, substring := true) in #hydropus validate useShift with { without := ["kernels"] }
/-- the program calls `prim_sub_shift`, which the model of the correctness theorem does not have, so the theorem says nothing about a run that calls it -/
#guard_msgs (error, drop warning, substring := true) in #hydropus validate useShift with { without := ["kernels"] }
/-- the program calls `prim_sub_shift`, which the model of the correctness theorem does not have, so the theorem says nothing about a run that calls it -/
#guard_msgs (error, drop warning, substring := true) in #hydropus validate useShift with { optimize := false }
/-- the program calls `prim_sub_shift`, which the model of the correctness theorem does not have, so the theorem says nothing about a run that calls it -/
#guard_msgs (error, drop warning, substring := true) in #hydropus validate useShift with { numbers := .small, without := ["kernels"] }
/-- the program calls `prim_sub_shift`, which the model of the correctness theorem does not have, so the theorem says nothing about a run that calls it -/
#guard_msgs (error, drop warning, substring := true) in #hydropus validate useShift with { guarantee := true, without := ["kernels"] }
/-- the program calls `prim_sub_shift`, which the model of the correctness theorem does not have, so the theorem says nothing about a run that calls it -/
#guard_msgs (error, drop warning, substring := true) in #hydropus mlir useShift with { checked := true, without := ["kernels"] }
/-- error: The correctness theorem does not apply. -/
#guard_msgs (error, drop warning, substring := true) in #hydropus validate useShift with { front := .compiler }

/-! ## The control: the same loop without the builtin -/

/-- info: The correctness theorem applies (Hydropus.kernel_correct: value). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate plain
/-- Conclusion (Route.CorrectPart): the program returns its number, of any size -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate plain
