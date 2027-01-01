import NaturalModel.Er.Gen.InClassRSrc

/-! Tests of the class with a condition on recursive definitions (`InClassR`), in the default setting: second part. -/

namespace InClassRTest

open Lean Erasure EraseProof NaturalModel.E4.Gen GenWalkBuildTest InClassTest InClassTest.Rv GenWalkEtaTest InClassVTestB

run_cmd Elab.Command.liftTermElabM <| checkR cfgU <| [
  (``pEqRecF, ""), (``pState, ""), (``pLet, ""), (``pProj, ""), (``pTyFun, ""), (``pAnd, ""), (``pCls, ""), (``pU, ""), (``pTw', ""),
  (``pPS, ""), (``pPS0, ""), (``pOpt, ""), (``pExf', ""), (``pCast, ""), (``pLetHead, ""), (``pRecEta, ""), (``pRecVar, ""),
  -- blocks of several inductive types; more in `MutEnvTestU`
  (``pMutT, ""), (``pMutSz, ""),
  -- a call in an argument that is dropped, and calls that are not at a smaller argument
  (``pAddE, "recursive definition"), (``pDropS, "recursive definition"), (``pHoE, "recursive definition"),
  (``pHoG, "recursive definition"),
  -- its main term has the type `Bool`
  (``pMut, "the source is not typed")]

end InClassRTest
