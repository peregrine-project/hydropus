import Hydropus.CompleteOwn

/-! The verdicts of `compileOwn`, second part. `words` and `words64` are refused: the driver gives the operations on machine words as copies
(`Middle/Inline/Hyd/Words.lean`), so their program is not that of Lean's own declarations. `compileLean` accepts them (`CompleteTest3.lean`). -/

run_cmd do
  let env ← Hydropus.FeaturesClass.featuresEnv
  Hydropus.ownIn env "Features.arithmetic Features.bigNumbers Features.fins Features.bitVecs Features.shifts Features.halfOf Features.monads" (some true)
  Hydropus.ownIn env "Features.words Features.words64" (some false)
