import Middle.E2E.NbeRuns.FrontMain
namespace KleeneReal.Nbe
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
theorem fr.opsA : (bleEqB 300 fr.at0.E fr.lit.props.2 fr.at0.B && addEqB 300 fr.at0.E fr.lit.props.2 fr.at0.B && beqEqB 300 fr.at0.E fr.lit.props.2 fr.at0.B) = true := by
  decide +kernel
end KleeneReal.Nbe
