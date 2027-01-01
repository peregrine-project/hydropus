import NaturalModel.Er.Gen.MutEnvSrc

/-! Programs with blocks of several inductive types, in the default setting. The recursive functions over a block are in
`MutEnvTestR1` to `MutEnvTestR4`, which can run at the same time. -/

run_cmd Lean.Elab.Command.liftTermElabM <| MutEnvTest.check GenWalkBuildTest.cfgU MutEnvTest.progs MutEnvTest.outside
