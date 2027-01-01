import Hydropus.FeaturesClass

/-! Programs of `Features.lean` that satisfy the computed premises (part 4 of 6). `wordSum` needs the pass `rnOps`. -/

run_cmd Hydropus.FeaturesClass.expectHold true "indices listLibrary"
run_cmd Hydropus.FeaturesClass.expectHold false "wordSum"
