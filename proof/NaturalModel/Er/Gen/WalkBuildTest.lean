import NaturalModel.Er.Gen.WalkBuildSrc

/-! Tests of `acceptAll`: accepted programs with `structural := .kernel`. The programs with the default setting are in
`WalkBuildTestU.lean`, `V` and `W`, the refused ones in `WalkBuildTestR.lean`. -/

open Lean GenWalkBuildTest

run_cmd Elab.Command.liftTermElabM do
  for n in [``pAdd, ``pHalf] do accepts n cfgK true
  for n in [``pQuot, ``pPropext] do accepts n cfgK false
