import NaturalModel.Er.Gen.InClassSrc

/-! Tests of the class: the larger programs in the class, and the programs outside the fragment of the eraser. -/

open InClassTest Lean

run_cmd Elab.Command.liftTermElabM <| checkClass [(``pCast, ""), (``pExf', ""), (``pDo, "")]
run_cmd Elab.Command.liftTermElabM <| checkClass [
  (``pIteW, "fragment"), (``pSparse, "fragment"), (``pSparse2, "fragment"), (``pIdx, "fragment"), (``pMut, "fragment"),
  (``pRose, "fragment"), (``pTr, "fragment"), (``pHoW, "fragment"), (``pPan, "fragment"), (``pPan2, "fragment"),
  (``pGcd, "fragment"), (``pAck, "fragment"), (``pSort, "fragment"), (``pStr, "fragment")]
