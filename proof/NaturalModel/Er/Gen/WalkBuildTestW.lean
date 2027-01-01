import NaturalModel.Er.Gen.WalkBuildSrc

/-! Tests of `acceptAll`: accepted programs with the default setting of `structural`, third part: mutual definitions. -/

open Lean GenWalkBuildTest

run_cmd Elab.Command.liftTermElabM do accepts ``pEv cfgU true
