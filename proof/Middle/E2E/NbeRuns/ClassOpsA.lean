import Middle.E2E.NbeRuns.ClassEnv
namespace KleeneReal.Nbe
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
theorem cl.opsA : (bleEqB 300 cl.at0.E cl.lit.props.2 cl.at0.B && addEqB 300 cl.at0.E cl.lit.props.2 cl.at0.B && beqEqB 300 cl.at0.E cl.lit.props.2 cl.at0.B) = true := by
  decide +kernel
end KleeneReal.Nbe
