import Hydropus.CompleteOwn

/-! The verdicts of `compileOwn`, first part: small programs, and those of `CompleteTest2.lean` and `CompleteTest3.lean` that have a prepared value or
another main term, and are refused. -/

run_cmd do
  let env ← Hydropus.borderEnv
  Hydropus.ownIn env "Border.structural Border.lit5000 Border.fullRec Border.listRec Border.partialRec" (some true)
  Hydropus.ownIn env "Border.noValue" (some false)
  let env ← Hydropus.FeaturesClass.featuresEnv
  Hydropus.ownIn env "Features.indices Features.structures Features.classes Features.mutualTypes Features.functions Features.subtypes Features.quotients" (some true)
  Hydropus.ownIn env "Features.mutualFunctions Features.literalPatterns Features.proofs Features.propositions Features.options Features.listLibrary Features.listFilter Features.arrays Features.wordSum" (some false)
