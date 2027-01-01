import NaturalModel.Er.Gen.InClassRSrc

/-! Tests of the class with a condition on recursive definitions (`InClassR`), in the default setting: first part. -/

namespace InClassRTest

open Lean Erasure EraseProof NaturalModel.E4.Gen GenWalkBuildTest InClassTest InClassTest.Rv GenWalkEtaTest InClassVTestB

run_cmd Elab.Command.liftTermElabM <| checkR cfgU <| [
  (``pAdd, ""), (``pHalf, ""), (``pEv, ""), (``GenWalkBuildTest.pPropext, ""), (``pAx, ""), (``GenWalkEtaTest.pHo, ""), (``pHo2, ""),
  (``pHoM, ""), (``pEvH, ""), (``GenWalkEtaTest.pHoL, ""), (``GenWalkEtaTest.pHoT, ""), (``pShare, ""), (``pTwoPat, ""), (``pHOFold, ""),
  (``pRecPart, ""), (``pRecOver, ""), (``pCasesPart2, ""), (``pCasesOver, ""), (``pCasesEta, ""), (``pCasesEta2, "")]

end InClassRTest
