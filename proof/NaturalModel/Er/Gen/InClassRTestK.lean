import NaturalModel.Er.Gen.InClassRSrc

/-! Tests of the class with a condition on recursive definitions (`InClassR`), with `structural := .kernel`; and of the class without
the types, in both settings. -/

namespace InClassRTest

open Lean Erasure EraseProof NaturalModel.E4.Gen GenWalkBuildTest InClassTest InClassTest.Rv GenWalkEtaTest InClassVTestB

run_cmd Elab.Command.liftTermElabM <| checkR cfgK <| [
  (``pAdd, ""), (``pHalf, ""), (``pShare, ""), (``pTwoPat, ""), (``pRecPart, ""), (``pCasesEta, ""), (``pEqRecF, ""), (``pState, ""),
  (``pAnd, ""), (``pU, ""), (``pAddE, ""), (``pDropS, "")]

run_cmd Elab.Command.liftTermElabM <| checkRec cfgU <| [``pMutT, ``pMutSz, ``pMutRec, ``pMutRec2]
run_cmd Elab.Command.liftTermElabM <| checkRec cfgK <| [``pMutT, ``pMutRec, ``pMutRec2]

end InClassRTest
