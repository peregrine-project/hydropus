import Hydropus.CompleteRun

/-! The verdicts of `compileLean` on `tests/usage/CompletePrograms.lean`. Each program is compiled without the checks too, and an accepted one has to
give the same text (`runLean`). -/

run_cmd do
  let env ← Hydropus.borderEnv
  Hydropus.runIn env "Border.structural Border.lit5000 Border.gcd Border.fullRec Border.listRec Border.partialRec Border.lit30000 Border.log2" (some true)
  Hydropus.runIn env "Border.noValue Border.dataAxiom Border.lexRec Border.accInProof Border.natRec" (some false)
