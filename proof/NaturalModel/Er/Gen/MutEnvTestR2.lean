import NaturalModel.Er.Gen.MutEnvSrc

/-! A recursive function over trees and forests, in the default setting. -/

run_cmd Lean.Elab.Command.liftTermElabM <| MutEnvTest.check GenWalkBuildTest.cfgU MutEnvTest.rec2 MutEnvTest.outside
