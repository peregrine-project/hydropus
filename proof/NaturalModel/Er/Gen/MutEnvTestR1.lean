import NaturalModel.Er.Gen.MutEnvSrc

/-! Recursive functions over a block of several inductive types, in the default setting: the first part. -/

run_cmd Lean.Elab.Command.liftTermElabM <| MutEnvTest.check GenWalkBuildTest.cfgU MutEnvTest.rec1 MutEnvTest.outside
