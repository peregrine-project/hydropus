import NaturalModel.Er.Gen.MutEnvSrc

/-! A recursive function over a block with two parameters at two universe levels, in the default setting. -/

run_cmd Lean.Elab.Command.liftTermElabM <| MutEnvTest.check GenWalkBuildTest.cfgU MutEnvTest.rec4 MutEnvTest.outside
