import NaturalModel.Er.Gen.QuotEnvSrc

/-! Programs with quotients, in the default setting: the second part. -/

open QuotEnvTest in
run_cmd Lean.Elab.Command.liftTermElabM <| checkQ GenWalkBuildTest.cfgU part2 noEnv noClass
