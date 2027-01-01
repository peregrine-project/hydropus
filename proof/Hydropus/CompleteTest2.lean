import Hydropus.CompleteRun

/-! The verdicts of `compileLean` on `tests/usage/Features.lean`, first part; `CompleteTest3.lean` has the others. `Features.strings` (`"hello".length`) has no verdict here:
the front accepts it, and its typed environment has 2394 declarations. All are accepted, in 26 minutes, which is above the time limit of `guarantee`. `StrTest1.lean` to `StrTest3.lean` have programs with strings. -/

run_cmd do
  let env ← Hydropus.FeaturesClass.featuresEnv
  Hydropus.runIn env "Features.parameters Features.indices Features.structures Features.classes Features.mutualTypes Features.functions Features.mutualFunctions Features.literalPatterns Features.proofs Features.subtypes Features.propositions Features.arithmetic Features.bigNumbers Features.listLibrary Features.listFilter Features.options Features.ints Features.tailCalls Features.chars Features.gcdLog Features.gcds" (some true)
  Hydropus.runIn env "Features.nestedTypes Features.partials Features.axioms Features.wellFounded Features.nestedPatterns Features.bits Features.getD" (some false)
