import NaturalModel.Er.Gen.RecCert
import NaturalModel.Er.Gen.InClassVTestB

/-! Tests of the class over a table of checked recursive definitions (`inClassC`), the premise of `value_of_erase_cert`. One table is
made for all programs. The entry of a definition `f` is computed from the declarations of `f` alone, without a program. -/

set_option autoImplicit false

namespace RecCertTest

open Lean Erasure EraseProof NaturalModel.E4.Gen GenWalkBuildTest InClassTest InClassTest.Rv GenWalkEtaTest InClassVTestB

/-- The recursive definitions of a program, with their patterns. -/
def recsOf (view : EnvView) (cfg : ErasureConfig) (n : Name) : List At :=
  match collectDeps view cfg (.const n .nil) with
  | .error _ => .nil
  | .ok decls => match srcSV view cfg decls (.const n .nil) with
    | .error _ => .nil
    | .ok S₀ => (keptS decls S₀).filter fun a => match findConst decls a.1 with
      | some ci => (preDef? view cfg ci).isSome
      | none => false

/-- The declarations for the entry of the definition `f`, from its own closure: with the unfolding equations of the recursive
definitions, and with all that these mention. -/
def declsOf (cfg : ErasureConfig) (f : Name) : Elab.TermElabM (List ConstantInfo) := do
  let .ok decls := collectDeps (EnvView.ofEnvironment (← getEnv)) cfg (.const f .nil) | throwError "{f}: outside"
  let mut eqs : List Name := .nil
  for d in decls do
    if (preDef? (EnvView.ofEnvironment (← getEnv)) cfg d).isSome then
      if let some eq ← Meta.getUnfoldEqnFor? d.name (nonRec := true) then eqs := eq :: eqs
  let view := EnvView.ofEnvironment (← getEnv)
  let roots : List Name := decls.map (·.name) ++ eqs
  let ((), (_, order)) := (roots.forM (GenWalkBuildTest.visit view)).run ({}, #[])
  return (order.toList.reverse.filterMap view.find?).map modelDecl

/-- `good`: the programs in the class over the common table. `bad`: programs that the class refuses. `noEntry`: the definitions
without an entry; they are only in the programs of `bad`. -/
def checkC (cfg : ErasureConfig) (good bad noEntry : List Name) : Elab.TermElabM Unit := do
  let ns := good ++ bad
  let mut errs := #[]
  -- the declarations of the programs and of the definitions; this makes the unfolding equations
  let Ps ← ns.mapM fun n => return (n, (← progOf n cfg).2.map modelDecl)
  let view := EnvView.ofEnvironment (← getEnv)
  let uses := ns.flatMap (recsOf view cfg)
  let as := uses.eraseDups
  let Fs ← as.mapM fun a => return (a, ← declsOf cfg a.1)
  let view := EnvView.ofEnvironment (← getEnv)
  -- the table
  let mut T : List RecCert := .nil
  for (a, P) in Fs do
    match recCert? P view cfg a with
    | .ok r =>
      if noEntry.contains a.1 then errs := errs.push s!"{a}: an entry"
      T := r :: T
    | .error m => unless noEntry.contains a.1 do errs := errs.push s!"{a}: {m}"
  -- the programs
  for (n, P) in Ps do
    match inClassC T P view cfg (.const n .nil) with
    | .ok _ =>
      if bad.contains n then errs := errs.push s!"{n}: accepted"
      if (valueOf view cfg (.const n .nil)).isNone then errs := errs.push s!"{n}: COUNTEREXAMPLE: no value"
    | .error m => unless bad.contains n do errs := errs.push s!"{n}: {m}"
  -- the table is shared: it has fewer entries than there are uses
  unless T.length < uses.length do errs := errs.push s!"{T.length} entries, {uses.length} uses"
  unless errs.isEmpty do throwError "{errs}"

def goodU : List Name :=
  [``pAdd, ``pHalf, ``pEv, ``GenWalkBuildTest.pPropext, ``pAx, ``GenWalkEtaTest.pHo, ``pHo2, ``pHoM, ``pEvH, ``GenWalkEtaTest.pHoL,
    ``GenWalkEtaTest.pHoT, ``pShare, ``pTwoPat, ``pHOFold, ``pRecPart, ``pRecOver, ``pCasesPart2, ``pCasesOver, ``pCasesEta, ``pCasesEta2,
    ``pEqRecF, ``pState, ``pLet, ``pProj, ``pTyFun, ``pAnd, ``pCls, ``pU, ``pTw', ``pPS, ``pPS0, ``pOpt, ``pExf', ``pCast, ``pLetHead,
    ``pRecEta, ``pRecVar, ``pMutT, ``pMutSz, ``pMutRec, ``pMutRec2]

/-- A recursive call in an argument that is dropped, or a call that is not at a smaller argument. -/
def badU : List Name := [``pAddE, ``pDropS, ``pHoE, ``pHoG]

def noEntryU : List Name := [``GenWalkBuildTest.addE, ``dropS, ``GenWalkEtaTest.hoE, ``GenWalkEtaTest.hoG]

run_cmd Elab.Command.liftTermElabM <| checkC cfgU goodU badU noEntryU

/-- With the setting `.kernel` the empty table is enough, also for programs whose pre-definitions are wrong. -/
def checkK (ns : List Name) : Elab.TermElabM Unit := do
  for n in ns do
    let (view, P) ← progOf n cfgK
    if let .error m := inClassC .nil (P.map modelDecl) view cfgK (.const n .nil) then throwError "{n}: {m}"

run_cmd Elab.Command.liftTermElabM <| checkK <| [``pAdd, ``pHalf, ``pShare, ``pTwoPat, ``pState, ``pMutT, ``pAddE, ``pDropS]

end RecCertTest
