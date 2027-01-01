import Middle.E2E.NbeRuns.FrontMain
namespace KleeneReal.Nbe
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
theorem fr.opsB : (subEqB 300 fr.at0.E fr.lit.props.2 fr.at0.B && mulEqB 300 fr.at0.E fr.lit.props.2 fr.at0.B && shlEqB 300 fr.at0.E fr.lit.props.2 fr.at0.B) = true := by
  decide +kernel
end KleeneReal.Nbe
