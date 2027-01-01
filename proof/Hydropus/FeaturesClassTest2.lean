import Hydropus.FeaturesClass

/-! Programs of `Features.lean` that satisfy the computed premises (part 2 of 6). `words` needs the pass `rnOps`. -/

run_cmd Hydropus.FeaturesClass.expectHold true "fins quotients literalPatterns"
run_cmd Hydropus.FeaturesClass.expectHold false "words"
