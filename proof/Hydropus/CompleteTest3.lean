import Hydropus.CompleteRun

/-! The verdicts of `compileLean` on `tests/usage/Features.lean`, second part. -/

run_cmd do
  let env ← Hydropus.FeaturesClass.featuresEnv
  Hydropus.runIn env "Features.fins Features.words Features.words64 Features.bitVecs Features.shifts Features.halfOf Features.wordSum Features.monads Features.arrays Features.quotients" (some true)
