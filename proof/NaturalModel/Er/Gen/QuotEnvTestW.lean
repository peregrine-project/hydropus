import NaturalModel.Er.Gen.QuotEnvSrc

/-! Programs with quotients, in the default setting: the third part. -/

open QuotEnvTest in
run_cmd Lean.Elab.Command.liftTermElabM <| checkQ GenWalkBuildTest.cfgU part3 noEnv noClass
