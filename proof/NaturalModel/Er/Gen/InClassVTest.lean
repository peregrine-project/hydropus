import NaturalModel.Er.Gen.InClassV
import NaturalModel.Er.Gen.SrcModelTest

/-! Tests of the class for both settings of `structural` (`InClassV`). For a program in the class with a run, the emitted main
term and all emitted bodies are compared with the model, as `model_of_erase` says. -/

set_option autoImplicit false

namespace InClassVTest

open Lean Erasure EraseProof NaturalModel.E4.Gen GenWalkBuildTest InClassTest InClassTest.Rv GenWalkEtaTest

/-- `m`: the beginning of the expected reason, or `""` for a program in the class. -/
def checkV (cfg : ErasureConfig) (ps : List (Name × String)) : Elab.TermElabM Unit := do
  let view := EnvView.ofEnvironment (← getEnv)
  let mut bad := #[]
  for (n, m) in ps do
    match inClassV view cfg (.const n .nil) with
    | .error r => if m == "" || !r.startsWith m then bad := bad.push s!"{n}: {r}"
    | .ok () =>
      if m != "" then bad := bad.push s!"{n}: in the class"
      match SrcModelTest.compare view cfg (.const n .nil) with
      | .ok k => if k == 0 then bad := bad.push s!"{n}: no body"
      | .error r => bad := bad.push s!"{n}: COUNTEREXAMPLE: {r}"
  unless bad.isEmpty do throwError "{bad}"

/-- In the class for both settings, and the emitted program has no value with `cfgU`: a call in an argument that is dropped. -/
def diverge : List Name := [``pAddE, ``pDropS]

/-- In the class for both settings. -/
def both : List Name := [``pAdd, ``pHalf, ``GenWalkBuildTest.pPropext, ``pAx, ``GenWalkEtaTest.pHo, ``pHo2, ``pHoM,
  ``GenWalkEtaTest.pHoL, ``GenWalkEtaTest.pHoT, ``pHoE, ``pHoG, ``pShare, ``pTwoPat, ``pMatchFirst, ``pCtorFirst, ``pHOFold,
  ``pRecPart, ``pRecOver, ``pCasesPart2, ``pCasesOver, ``pCasesEta, ``pCasesEta2, ``pEqRecF, ``pState, ``pLet, ``pProj,
  ``pTyFun, ``pAnd, ``pCls, ``pU, ``pTw', ``pPS, ``pPS0, ``pOpt, ``pOrS, ``pCast, ``pExf', ``pDo, ``pFin, ``InClassTest.pQuot]

-- blocks of mutual definitions, trees, families with indices, well-founded recursion and sparse matches
run_cmd Elab.Command.liftTermElabM <| checkV cfgU <| (both ++ diverge).map (·, "") ++ [
  (``pEv, ""), (``pEvH, ""), (``pMut, ""), (``GenWalkBuildTest.pTr, ""), (``pZip, ""), (``pGcd, ""), (``pAck, ""), (``pIteW, ""),
  (``pNest, ""), (``pSparse, ""), (``pSparse2, ""), (``pEqCases, "elimination of an inductive type in Prop"),
  (``pZ, "elimination of an inductive type in Prop"), (``pCh, "constant without a value"),
  (``pIdx, "fragment"), (``pRose, "fragment"), (``InClassTest.pTr, ""), (``pStr, "fragment")]

run_cmd Elab.Command.liftTermElabM <| checkV cfgK <| (both ++ diverge).map (·, "") ++ [
  (``pEv, "fragment"), (``pGcd, "fragment"), (``pNest, "fragment"), (``pZip, "recursor with indices"),
  (``GenWalkBuildTest.pTr, "recursor with a function as recursive field, or a field after a recursive one")]

end InClassVTest
