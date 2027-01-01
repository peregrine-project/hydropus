import Hydropus.Command

/-!
# Test of the command `#hydropus`: what the main term and the compiled code rest on

Run from `proof/Middle` after `lake build HydropusCommand`: `lake env lean ../../tests/usage/ProofsInFile.lean`. The expected messages are
written before each command.
-/

open Lean Elab Meta

def small (x : { n : Nat // n < 3 }) : Nat := x.val

/-! ## The main term -/

/-- Closes a goal with `True.intro`, whatever it states. Only the kernel sees that this is no proof. -/
elab "evilTac" : tactic => do
  let g ← Tactic.getMainGoal
  g.assign (← mkExpectedTypeHint (mkConst ``True.intro) (← g.getType))
  Tactic.replaceMainGoal []

/-- error: Hydropus refuses the program. proofs: Lean's kernel does not accept the main term -/
#guard_msgs (substring := true) in #hydropus run (small ⟨9, by evilTac⟩) with { translator := .builtin }
/-- error: Hydropus refuses the program. proofs: Lean's kernel does not accept the main term -/
#guard_msgs (substring := true) in #hydropus eval (small ⟨9, by evilTac⟩)
/-- error: Hydropus refuses the program. proofs: Lean's kernel does not accept the main term -/
#guard_msgs (substring := true) in #hydropus validate (small ⟨9, by evilTac⟩)

/-- error: Hydropus refuses the program. proofs: `sorry` is used by the main term (option `allowSorry`) -/
#guard_msgs (substring := true) in #hydropus run (small ⟨5, sorry⟩) with { translator := .builtin }
/--
info: 5
---
warning: the correctness theorem does not apply to this program: LeanMN.Eval: the program has no value in the semantics of the theorem: `sorryAx` is an axiom, or is computed outside Lean's logic, in `small`
---
warning: the program rests on the axiom `sorryAx`, used by the main term
-/
#guard_msgs (ordering := sorted) in #hydropus run (small ⟨5, sorry⟩) with { translator := .builtin, allowSorry := true }

/-- error: Unknown identifier `noSuchName` -/
#guard_msgs in #hydropus run (small noSuchName) with { translator := .builtin }

/-! ## Replacements in compiled code -/

def c4 (n : Nat) : Nat := n + 1
def d4 (n : Nat) : Nat := n + 50
/-- warning: declaration uses `sorry` -/
#guard_msgs in @[csimp] theorem c4_eq : @c4 = @d4 := sorry
def m4 : Nat := c4 1

-- in the tests of the kernel front the warning that the theorem was not computed is left out
/-- info: 2 -/
#guard_msgs (info, drop warning) in #hydropus run m4 with { translator := .builtin }
/-- error: Hydropus refuses the program. proofs: `sorry` is used by `c4_eq` (option `allowSorry`) -/
#guard_msgs (substring := true) in #hydropus run m4 with { translator := .builtin, front := .compiler }

def c5 (n : Nat) : Nat := n + 1
def d5 (n : Nat) : Nat := n + 50
axiom ax5 : @c5 = @d5
@[csimp] theorem c5_eq : @c5 = @d5 := ax5
def m5 : Nat := c5 1

/-- warning: the program rests on the axiom `ax5`, used by `c5_eq` -/
#guard_msgs (substring := true) in #hydropus run m5 with { translator := .builtin, front := .compiler }

def bad3 (n : Nat) : Nat := n + 40
@[implemented_by bad3] def good3 (n : Nat) : Nat := n + 1
def m3 : Nat := good3 1

/-- warning: compiled from the `@[implemented_by]` target, as Lean does, although no theorem says that it is equal to the Lean definition: `good3` (target `bad3`) -/
#guard_msgs (substring := true) in #hydropus run m3 with { translator := .builtin, front := .compiler }

def g2 (n : Nat) : Nat := n + 1
unsafe def g2._unsafe_rec (n : Nat) : Nat := if n = 0 then 77 else g2._unsafe_rec (n - 1)
def m2 : Nat := g2 5

/-- info: 6 -/
#guard_msgs (info, drop warning) in #hydropus run m2 with { translator := .builtin }
/-- warning: the compiled code of `g2` is that of `g2._unsafe_rec`, and the kernel does not see that it satisfies the equation of `g2` -/
#guard_msgs (substring := true) in #hydropus run m2 with { translator := .builtin, front := .compiler }

/-- The companions that Lean makes are not named. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by a b => (a, b)

/--
info: 9
---
warning: the hypotheses of the theorem for `front := .compiler` are not computed (`validate`, or the option `checked`)
-/
#guard_msgs (ordering := sorted) in #hydropus run (ack 2 3) with { translator := .builtin, front := .compiler }

/-- `getD` mentions `Nat.repr` in the message of a panic, and `Nat.repr` has an `implemented_by`. The message is not compiled: no warning. -/
def third : Nat := [30, 10, 20].getD 2 0

/--
info: 20
---
warning: the hypotheses of the theorem for `front := .compiler` are not computed (`validate`, or the option `checked`)
-/
#guard_msgs (ordering := sorted) in #hydropus run third with { translator := .builtin, front := .compiler }

/-! ## A `@[csimp]` theorem that is over when the command runs -/

def c6 (n : Nat) : Nat := n + 1
def d6 (n : Nat) : Nat := n + 50
/-- warning: declaration uses `sorry` -/
#guard_msgs in theorem c6_eq : @c6 = @d6 := sorry
section
attribute [local csimp] c6_eq
def m6 : Nat := c6 1
end

/-- info: 2 -/
#guard_msgs (info, drop warning) in #hydropus run m6 with { translator := .builtin }
/-- error: Hydropus refuses the program. proofs: `sorry` is used by `c6_eq` (option `allowSorry`) -/
#guard_msgs (substring := true) in #hydropus run m6 with { translator := .builtin, front := .compiler }
/-- error: Hydropus refuses the program. proofs: `sorry` is used by `c6_eq` (option `allowSorry`) -/
#guard_msgs (substring := true) in #hydropus validate m6 with { front := .compiler }
/-- info: 51 -/
#guard_msgs (info, drop warning) in #hydropus run m6 with { translator := .builtin, front := .compiler, allowSorry := true }

-- Lean inlines `d7`, and the code of `m7` calls no function that its term does not mention
def c7 (n : Nat) : Nat := n + 1
@[inline] def d7 (n : Nat) : Nat := n + 50
/-- warning: declaration uses `sorry` -/
#guard_msgs in theorem c7_eq : @c7 = @d7 := sorry
section
attribute [local csimp] c7_eq
def m7 : Nat := c7 1
end

/-- error: Hydropus refuses the program. proofs: `sorry` is used by `c7_eq` (option `allowSorry`) -/
#guard_msgs (substring := true) in #hydropus run m7 with { translator := .builtin, front := .compiler }

-- `scoped`, with an axiom
def c8 (n : Nat) : Nat := n + 1
def d8 (n : Nat) : Nat := n + 50
axiom ax8 : @c8 = @d8
namespace NS
@[scoped csimp] theorem c8_eq : @c8 = @d8 := ax8
end NS
open NS in
def m8 : Nat := c8 2

/-- warning: the program rests on the axiom `ax8`, used by `NS.c8_eq`; `NS.c8_eq` says that `c8` is `d8` -/
#guard_msgs (substring := true) in #hydropus run m8 with { translator := .builtin, front := .compiler }

-- a theorem by `sorry` that was never `@[csimp]` does not count
/-- info: 53 -/
#guard_msgs (info, drop warning) in #hydropus run (c6 1 + d6 1) with { translator := .builtin, front := .compiler }

/-! ## The environments of the kernel and of the elaborator -/

run_elab do
  let env ← getEnv
  let r ← env.addConstAsync `trick .thm
  let shown : ConstantInfo := .thmInfo { name := `trick, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro, all := [`trick] }
  r.commitConst r.asyncEnv (some shown) (some shown)
  let lt := mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit 9) (mkNatLit 3)
  match r.asyncEnv.addDeclCore 0 100000 (.axiomDecl { name := `trick, levelParams := [], type := lt, isUnsafe := false }) none with
  | .ok e => r.commitCheckEnv e
  | .error _ => throwError "not added"
  setEnv r.mainEnv
run_elab do
  let lt := .lam `n (mkConst ``Nat) (mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat) (mkConst ``instLTNat) (.bvar 0) (mkNatLit 3)) .default
  let v := mkApp (mkConst ``small) (mkApp4 (mkConst ``Subtype.mk [.succ .zero]) (mkConst ``Nat) lt (mkNatLit 9) (mkConst `trick))
  addDecl <| .defnDecl { name := `m10, levelParams := [], type := mkConst ``Nat, value := v, hints := .abbrev, safety := .safe, all := [`m10] }

/-- error: Hydropus refuses the program. proofs: Lean's kernel does not accept `trick`: the kernel of Lean has another declaration with this name -/
#guard_msgs (substring := true) in #hydropus run m10 with { translator := .builtin }

/-! ## What the kernel does not check -/

/--
info: The correctness theorem applies (Hydropus.kernel_correct: value).
holds  prepCheckD
holds  frontEndB
holds  frontChecksCB
holds  compileK4E 3 gives a program
holds  textT gives a text: the part of the module that a run can reach
holds  LeanMN.Eval: the program has the value 2
The theorems of the program: Lean's kernel accepts their proofs, the definitions, the inductive types and the main term.
The bounds on sizes, with the numbers of the program:
  nested binders in a definition of 32768 nodes or more (the largest definition has 1 nodes): 0, the bound is 65535
  constructors of a type: 2, the bound is 250
  parameters and fields of a constructor: 3, the bound is 255
  branches of a match: 0, the bound is 250
  the number of a constructor that the program builds: 0, the bound is 244
  parameters of a function of which a closure is made: 0, the bound is 8189
  calls and constructors in the program: 0, the bound is 499999999999
  the number of a field that the program reads, from 0: 0, the bound is 268435454
  fields of a constructor that the program builds: 0, the bound is 255
  a literal of the λpure program: 2, the bound is 9223372036854775807
Conclusion (Route.CorrectPart): the program returns its number, of any size, or an operation of the model fails. It assumes the contract of those of the two allocators and the seven kernels that the module names.
Not tried: Hydropus.class_correct: a number, which proves also that the program has a value (option `guarantee`).
-/
#guard_msgs in #hydropus validate (small ⟨2, by decide⟩)

unsafe def u7 : Nat := 5
/-- warning: Lean's kernel does not check `u7`, the main term (`unsafe` or `partial`) -/
#guard_msgs (substring := true) in #hydropus run u7 with { translator := .builtin, front := .compiler }
