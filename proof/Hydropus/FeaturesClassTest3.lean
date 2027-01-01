import Hydropus.FeaturesClass

/-! Programs of `Features.lean` that satisfy the computed premises (part 3 of 6). `words64` needs the pass `rnOps`. -/

run_cmd Hydropus.FeaturesClass.expectHold true "bitVecs proofs"
run_cmd Hydropus.FeaturesClass.expectHold false "words64"
