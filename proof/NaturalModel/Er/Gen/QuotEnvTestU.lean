import NaturalModel.Er.Gen.QuotEnvSrc

/-! Programs with quotients, in the default setting: the first part. -/

open QuotEnvTest in
run_cmd Lean.Elab.Command.liftTermElabM <| checkQ GenWalkBuildTest.cfgU part1 noEnv noClass
