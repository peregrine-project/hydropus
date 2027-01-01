import NaturalModel.Er.Gen.WalkBuildSrc

/-! Tests of `acceptAll`: accepted programs with the default setting of `structural`, first part. -/

open Lean GenWalkBuildTest

run_cmd Elab.Command.liftTermElabM do
  for n in [``pAdd, ``pHalf] do accepts n cfgU true
  for n in [``pQuot, ``pPropext] do accepts n cfgU false
