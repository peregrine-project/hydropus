import NaturalModel.Er.Gen.WalkBuildSrc

/-! Tests of `acceptAll`: accepted programs with the default setting of `structural`, second part: recursion over a tree. -/

open Lean GenWalkBuildTest

run_cmd Elab.Command.liftTermElabM do accepts ``pTr cfgU true
