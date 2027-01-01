import Hydropus.FeaturesClass

/-! Programs of `Features.lean` that satisfy the computed premises since `Acc` is a definition in the view of the class (`bits` is in the next
file). `wellFounded` holds too, but takes about 18 minutes, so it is not a test. -/

run_cmd Hydropus.FeaturesClass.expectHold true "nestedPatterns getD"
