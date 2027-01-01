import NaturalModel.Er.Gen.InClassR
import NaturalModel.Er.Gen.InClassVTestB
import NaturalModel.Er.Gen.QuotEnvProgs

/-!
# The check of the programs with quotients

`checkQ` computes for each program: the environment with the main term, the class `inClassRec`, a comparison of the run of the shipped
eraser with the model, and the value of the emitted program.
-/

set_option autoImplicit false

namespace QuotEnvTest

open Lean Erasure EraseProof NaturalModel.E4.Gen GenWalkBuildTest

/-- `env`: programs without an environment, with the beginning of the reason. `out`: programs outside of the class, also with the
beginning of the reason. -/
def checkQ (cfg : ErasureConfig) (ps : List (Name × Nat)) (env out : List (Name × String)) : Elab.TermElabM Unit := do
  let mut bad := #[]
  let asSaid (r x : String) : Bool := if x == "" then r == "" else r.startsWith x
  for (n, v) in ps do
    let (view, P) ← progOf n cfg
    let P := P.map modelDecl
    let e : Expr := .const n .nil
    let r := match buildEnvQ 300 P.length P with
      | .error m => m
      | .ok g => if (pre? g.E).isNone then "axioms" else if (natTermAt g 300 300 e).isNone then "main term" else ""
    unless asSaid r ((env.lookup n).getD "") do bad := bad.push s!"{n}: environment: {r}"
    let r := match inClassRec P view cfg e with | .ok _ => "" | .error m => m
    unless asSaid r ((out.lookup n).getD "") do bad := bad.push s!"{n}: class: {r}"
    if let .error m := SrcModelTest.compare view cfg e then bad := bad.push s!"{n}: COUNTEREXAMPLE: {m}"
    unless InClassVTestB.valueOf view cfg e == some v do
      bad := bad.push s!"{n}: value {InClassVTestB.valueOf view cfg e}, expected {v}"
  unless bad.isEmpty do throwError "{bad}"

/-- The level of `Quot` in the model is `max 1 u`: an equation between quotients at the level `u`, a pair with a quotient at the level
`u`, and the quotient of a proposition, are not typed there. -/
def noEnv : List (Name × String) := [(``pSound, "theorem Quotient.sound: statement not a proposition"), (``pRec, "definition Quot.indep: not typed"), (``pPropQ, "theorem QuotEnvTest.pPropQ._proof_1: statement not a proposition"),
  (``pLift0, "theorem QuotEnvTest.pPropQ._proof_1: statement not a proposition")]

/-- `pTyQ`: `Quot.mk` of a type is emitted as `□`. `pSort0`: a quotient of a proposition at a variable of a universe. -/
def noClass : List (Name × String) :=
  [(``pTyQ, "Quot.mk of a term that is erased"), (``pSort0, "quotient: refused over the declarations of the model")]

/-- The programs in three parts, for three modules. -/
def part1 : List (Name × Nat) := progs.take 13
def part2 : List (Name × Nat) := (progs.drop 13).take 12
def part3 : List (Name × Nat) := progs.drop 25

end QuotEnvTest
