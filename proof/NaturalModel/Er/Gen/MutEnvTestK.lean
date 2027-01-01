import NaturalModel.Er.Gen.MutEnvSrc

/-! Programs with blocks of several inductive types, with `structural := .kernel`. -/

run_cmd Lean.Elab.Command.liftTermElabM <|
  MutEnvTest.check GenWalkBuildTest.cfgK (MutEnvTest.progs ++ MutEnvTest.recProgs) MutEnvTest.outsideK
