import NaturalModel.Er.Gen.LevelTestSrc
import NaturalModel.Er.Gen.LevelBound

/-!
# Tests of the survey and of the present eraser

The programs are in `LevelTestSrc.lean`. The build fails if a test does.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Lvl.Test

open Lean Erasure EraseProof NaturalModel.E4.Gen LevelTest GenMachTest GenWalkBuildTest

/-! ## The counts -/

-- constants at two patterns; those where rule 2.3 fails; inductive types that are a proposition and data
run_cmd Elab.Command.liftCoreM do
  expectCounts ``pRec "iterS pairIter match_1" "iterS pairIter match_1" ""
  expectCounts ``pRecP "recP fst snd" "recP fst" ""
  expectCounts ``pMk2 "mk2" "" ""
  expectCounts ``pMk2C "idS mk2C" "mk2C" ""
  expectCounts ``pBr "iterS pairIter snd match_1" "iterS pairIter match_1" ""
  expectCounts ``pSel "pairSel sel match_1" "pairSel sel match_1" ""
  expectCounts ``pApp "pairApp" "pairApp" ""
  expectCounts ``pUnitP "unitP snd" "" "PUnit"
  expectCounts ``pOne "" "" ""

/-! ## The present eraser

It emits one body for each constant. `runBoth` runs it at the settings of the class and at those of the command, evaluates both outputs,
and fails if a value is not the given one. So **all values are right**. The checker of the class (`acceptProgM`) refuses exactly the
programs where rule 2.3 fails: there the common body computes a proof at one of its patterns, and there is no theorem. -/

def expectRun (n : Name) (v : Nat) (accepted : Bool) : Elab.TermElabM Unit := do
  let r ← runBoth n v
  let has (s : String) : Bool := (r.splitOn s).length > 1
  unless has s!"class (some {v}), command (some {v}), decoded (some {v})" do throwError r
  unless has "; accepted" == accepted && has "; refused" == !accepted do throwError r
  let c ← survey (← ctx cfgU) (toString n) n
  unless c.fail.isEmpty == accepted do throwError "{n}: rule 2.3 and the checker differ"

run_cmd Elab.Command.liftTermElabM do
  expectRun ``pRec 10 false
  expectRun ``pRecP 13 false
  expectRun ``pMk2 7 true
  expectRun ``pMk2C 7 false
  expectRun ``pBr 6 false
  expectRun ``pSel 5 false
  expectRun ``pApp 7 false
  expectRun ``pUnitP 12 true
  expectRun ``pOne 11 true

-- in the class, the kept instances have the constants and the patterns of the theorems, and the constants that the eraser declares
run_cmd Elab.Command.liftCoreM do
  for n in ``pMk2 :: ``pUnitP :: ``pOne :: .nil do
    if let some m ← agree cfgU n then throwError "{n}: {m}"

/-! ## The parts of the survey against the definitions of the theorems -/

/-- `collect` against `occsOf`, and the oracle of the kernel against that of the eraser, for all declarations that `n` keeps. -/
def expectSame (n : Name) : CoreM Nat := do
  let cx ← ctx cfgU
  let .ok decls := collectDeps cx.view cfgU (.const n .nil) | throwError "{n}: outside the fragment"
  let mut k := 0
  for (c, _) in (← cx.keptOf n).toList do
    let some ci := cx.env.find? c | throwError "unknown {c}"
    let l := (mentionAll cx.pre ci).occs.eraseDups
    let l' := (← cx.entry ci).all.occs
    unless l.all l'.contains && l'.all l.contains do throwError "{n}, {c}: other constants"
    let some b := keptBody cx.view cfgU ci | continue
    let ns := nodes (.pure decls) b
    let ns' ← cx.nodesOf ci
    unless ns.map (fun x => (x.kind, x.occs, x.head)) == ns'.map (fun x => (x.kind, x.occs, x.head)) do throwError "{n}, {c}: other nodes"
    for p in pats (List.replicate ci.levelParams.length 0 :: List.replicate ci.levelParams.length 1 :: .nil) do
      unless (badAt ci.levelParams p ns).map (·.head) == (badAt ci.levelParams p ns').map (·.head) do throwError "{n}, {c}: rule 2.3"
    k := k + 1
  return k

run_cmd Elab.Command.liftCoreM do
  for n in ``pRec :: ``pRecP :: ``pMk2 :: ``pMk2C :: ``pBr :: ``pSel :: ``pApp :: ``pUnitP :: ``pOne :: .nil do
    let k ← expectSame n
    if k < 2 then throwError "{n}: only {k} declarations compared"

/-! ## Infinitely many instances

`f.{u} := f.{u+1}` (`reach_infinite`) is no safe declaration: the kernel accepts it only as `unsafe`. -/

/-- The declaration of `f.{u} : Nat := f.{u+1}`. -/
def upDecl (s : DefinitionSafety) : Declaration := .defnDecl
  { name := `f, levelParams := `u :: .nil, type := .const ``Nat .nil, value := .const `f (.succ (.param `u) :: .nil), hints := .opaque, safety := s }

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let acc (s : DefinitionSafety) : Bool := (env.addDeclCore 0 1000 (upDecl s) none) matches .ok _
  unless !acc .safe && acc .unsafe do throwError "safe {acc .safe}, unsafe {acc .unsafe}"

/-! ## Types in `Sort (max u v)`

Lean refuses an inductive type with constructors in a sort that is `Prop` at one level and not at another. `PUnit` is declared with this check
turned off. -/

/-- Whether Lean reports an error for the command `s`. The environment stays as it is. -/
def refused (s : String) : Elab.Command.CommandElabM Bool := do
  let env ← getEnv
  let .ok stx := Parser.runParserCategory env `command s | throwError "no command: {s}"
  let st ← get
  withoutModifyingEnv do
    try Elab.Command.elabCommand stx catch _ => pure ()
    let e := (← get).messages.hasErrors
    modify fun s => { s with messages := st.messages }
    return e

run_cmd do
  unless ← refused "structure PairS.{u, v} (α : Sort u) (β : Sort v) : Sort (max u v) where (a : α) (b : β)" do throwError "accepted"
  if ← refused "structure PairT.{u, v} (α : Sort u) (β : Sort v) : Sort (max 1 u v) where (a : α) (b : β)" then throwError "refused"

/-! ## The level bound -/

/-- `topLevel P W e + 2` for a program of this environment: the number `k` of `LevelBound`, with the declarations as the environment has them. -/
def boundOf (n : Name) : CoreM Nat := do
  let c ← survey (← ctx cfgU) (toString n) n
  return max c.maxArg c.maxSort + 2

run_cmd Elab.Command.liftCoreM do
  let k ← boundOf ``pOne
  unless k == 4 do throwError "{k}"

end NaturalModel.E4.Gen.Lvl.Test
