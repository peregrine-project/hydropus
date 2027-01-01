import NaturalModel.Er.Gen.InClassSrc

/-! Tests of the class: programs that are in the class, or outside it by a construct. The whole check accepts each program
in the class. -/

open InClassTest Lean

run_cmd Elab.Command.liftTermElabM <| checkClass [
  (``pDropS, ""), (``pProj, ""), (``pTyFun, ""), (``pAnd, ""), (``pHo, ""), (``pHoL, ""), (``pHoT, ""), (``pCls, ""),
  (``pU, ""), (``pTw', ""), (``pPS, ""), (``pPS0, ""), (``pOpt, ""),
  (``pZ, "elimination of an inductive type in Prop"), (``pQuot, "quotient"), (``pCh, "constant without a value"),
  (``pZip, "recursor with indices"), (``pOrS, "the source is not typed")]
