import NaturalModel.Er.Gen.MutEnvSrc

/-! A recursive function over a block of three inductive types, in the default setting. -/

run_cmd Lean.Elab.Command.liftTermElabM <| MutEnvTest.check GenWalkBuildTest.cfgU MutEnvTest.rec3 MutEnvTest.outside
