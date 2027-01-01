import NaturalModel.Er.Gen.SrcModel
import NaturalModel.Er.Gen.InClassTestD
import NaturalModel.Er.Gen.WalkBuildTestE

/-! Tests of the model of the eraser (`SrcModel.lean`) against runs of the shipped functions: the emitted main term and each
emitted body of a definition are the terms of the model, without names of binders. -/

set_option autoImplicit false

namespace SrcModelTest

open Lean Erasure EraseProof NaturalModel.E4.Gen GenWalkBuildTest
open NaturalModel.Struct3.EmitTLP (lbEqB)
open NaturalModel.Struct3.Anon (an)

/-- The number of compared bodies, or the first name where the model and the run differ. -/
def compare (view : EnvView) (cfg : ErasureConfig) (e : Expr) : Except String Nat := do
  let some (decls, _, _, lenv, tb) := runData view cfg e | throw "no run"
  unless lbEqB (an tb) (srcM decls .nil travFuel true .nil .nil 0 e) do throw "main term"
  let mut n := 0
  for (kn, g) in lenv do
    if let .constantDecl ⟨some b⟩ := g then
      let some (.defnInfo d) := decls.find? (fun ci => toKername ci.name == kn) | throw s!"no definition {repr kn}"
      unless lbEqB (an b) (srcBody view cfg decls d) do throw s!"body of {d.name}"
      n := n + 1
  return n

def compares (n : Name) (cfg : ErasureConfig) (bodies : Nat) : Elab.TermElabM Unit := do
  let (view, _) ← progOf n cfg
  match compare view cfg (.const n .nil) with
  | .ok k => unless bodies ≤ k do throwError "{n}: only {k} bodies"
  | .error m => throwError "{n}: {m}"

open InClassTest.Rv GenWalkEtaTest

run_cmd Elab.Command.liftTermElabM do
  for cfg in [cfgU, cfgK] do
    for n in [``pAdd, ``pHalf, ``pShare, ``pTwoPat, ``pMatchFirst, ``pCtorFirst, ``pHOFold] do compares n cfg 2
    for n in [``pRecPart, ``pRecOver, ``pCasesPart2, ``pCasesOver, ``pCasesEta, ``pCasesEta2, ``pEqRecF,
      ``InClassTest.Rv.pPropext, ``pState, ``pLet] do compares n cfg 1
  -- `pTr` is not above: under `.kernel` the eraser refuses it (`invalid projection`)
  for n in [``pTr, ``pEv,``pHo, ``pHo2, ``pHoM, ``pEvH, ``pHoL, ``pHoT] do compares n cfgU 2

end SrcModelTest
