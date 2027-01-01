import NaturalModel.Er.Gen.ValueV
import NaturalModel.Er.Gen.InClassVTest

/-! Tests of `srcAccept`, the premise of `value_of_run` on the source, and a comparison with `acceptAll`, which runs the eraser. -/

set_option autoImplicit false

namespace ValueVTest

open Lean Erasure EraseProof NaturalModel.E4.Gen GenWalkBuildTest InClassTest InClassTest.Rv GenWalkEtaTest

/-- `m`: the beginning of the expected reason, or `""` for a program that is accepted. The eraser has an answer for each program,
and the check of its output agrees with the check of the source. -/
def checkSrc (cfg : ErasureConfig) (ps : List (Name × String)) : Elab.TermElabM Unit := do
  let mut bad := #[]
  for (n, m) in ps do
    let (view, P) ← progOf n cfg
    let P := P.map modelDecl
    let r := match srcAccept 300 P view cfg (.const n .nil) with | .ok _ => "" | .error r => r
    unless (if m == "" then r == "" else r.startsWith m) do bad := bad.push s!"{n}: {r}"
    if (runData view cfg (.const n .nil)).isNone then bad := bad.push s!"{n}: no run"
    if (acceptAll 300 P view cfg (.const n .nil)).toBool != (r == "") then bad := bad.push s!"{n}: acceptAll differs"
  unless bad.isEmpty do throwError "{bad}"

run_cmd Elab.Command.liftTermElabM <| checkSrc cfgU <| [
  (``pAdd, ""),(``pHalf, ""), (``pEv, ""), (``GenWalkBuildTest.pPropext, ""), (``pAx, ""), (``GenWalkEtaTest.pHo, ""), (``pHo2, ""),
  (``pHoM, ""), (``pEvH, ""), (``GenWalkEtaTest.pHoL, ""), (``GenWalkEtaTest.pHoT, ""), (``pShare, ""), (``pTwoPat, ""), (``pHOFold, ""),
  (``pRecPart, ""), (``pRecOver, ""), (``pCasesPart2, ""), (``pCasesOver, ""), (``pCasesEta, ""), (``pCasesEta2, ""), (``pEqRecF, ""),
  (``pState, ""), (``pLet, ""), (``pProj, ""), (``pTyFun, ""), (``pAnd, ""), (``pCls, ""), (``pU, ""), (``pTw', ""), (``pPS, ""),
  (``pPS0, ""), (``pOpt, ""), (``pExf', ""), (``pCast, ""),
  -- a fixpoint that diverges, and two calls that are not at a smaller argument; `Bool` is not `Nat`
  (``pAddE, "erased program"), (``pHoE, "erased program"), (``pHoG, "erased program"), (``pMut, "main term")]

run_cmd Elab.Command.liftTermElabM <| checkSrc cfgK <| [
  (``pAdd, ""), (``pHalf, ""), (``pShare, ""), (``pTwoPat, ""), (``pRecPart, ""), (``pCasesEta, ""), (``pEqRecF, ""), (``pState, ""),
  (``pAnd, ""), (``pU, ""), (``pAddE, "")]

end ValueVTest
