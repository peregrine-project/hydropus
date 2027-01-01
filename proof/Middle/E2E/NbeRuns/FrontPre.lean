import Middle.E2E.NbeRuns.FrontMain
open KleeneReal.Nbe Middle.FrontProg.Closed Middle.ComposeK.Iface18 EraseProof.MachineEnv in
theorem KleeneReal.Nbe.fr.pre : (preDefsCheck 300 300 fr.at0.E fr.at0.B fr.lit.props.2 nfU.src.view nfU.src.cfg nfU.src.P).toBool = true := by decide +kernel
