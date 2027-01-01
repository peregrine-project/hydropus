import NaturalModel.Er.Gen.QuotEnvSrc

/-! Programs with quotients, with `structural := .kernel`. -/

open QuotEnvTest in
run_cmd Lean.Elab.Command.liftTermElabM <| checkQ GenWalkBuildTest.cfgK progs noEnv noClass
