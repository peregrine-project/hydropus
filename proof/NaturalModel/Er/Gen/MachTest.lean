import NaturalModel.Er.Gen.MachWalk
import NaturalModel.Er.Gen.WalkBuildSrc

/-!
# Programs at the settings of the class and at those of the command

The runs are in `MachTestA` and `MachTestB`, which can be built at the same time.

For each program: the output of the eraser at the settings of `value_of_erase_lib` (`cfgU`) and at those of the command
(`cfgM`), their values, the value of the decoded program, and the check `acceptProgM`. The build fails if two values differ.
`evS` follows the rules of `LBEvalS`; it is for tests only.
-/

set_option autoImplicit false

namespace GenMachTest

open Lean Erasure EraseProof NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach GenWalkBuildTest
open AsmNat (NatRes enc boolT decT)
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (RNatS natOpOf decS)

/-- The settings of the command. -/
def cfgM : ErasureConfig := { nat := .machine, structural := .unsafeRec }

/-! ## Evaluation -/

def spineLB : LBTerm → List LBTerm → LBTerm × List LBTerm
  | .app f a, as => spineLB f (a :: as)
  | t, as => (t, as)

/-- Evaluation with the axioms realised by `R`. -/
partial def evS (R : Realizer) (lenv : GlobalDeclarations) (t : LBTerm) : Option LBTerm :=
  match t with
  | .app f a => do
    let vf ← evS R lenv f
    let va ← evS R lenv a
    match vf with
    | .box => some .box
    | .lambda _ b => evS R lenv (csubst va 0 b)
    | _ => match spineLB vf .nil with
      | (.fix ds i, as) => do
        let (r, fn) ← cunfoldFix ds i
        if as.length < r then some (.app vf va) else evS R lenv (.app (mkApps fn as) va)
      | (.const c, vs) => do
        let (ar, g) ← R c
        if vs.length + 1 < ar then some (.app vf va) else g (vs ++ [va])
      | _ => some (.app vf va)
  | .letIn _ a b => do evS R lenv (csubst (← evS R lenv a) 0 b)
  | .case (ind, np) d brs => do
    match spineLB (← evS R lenv d) .nil with
    | (.box, .nil) => match brs with
      | [(ns, b)] => evS R lenv (substl (List.replicate ns.length .box) b)
      | _ => none
    | (.construct i c .nil, as) => if i.mutualBlockName == ind.mutualBlockName then
        evS R lenv (iotaRed np as (← brs[c]?)) else none
    | _ => none
  | .const c => match lookupConst lenv c with
    | some ⟨some b⟩ => evS R lenv b
    | some ⟨none⟩ => (R c).map fun _ => .const c
    | none => none
  | .proj p d => do
    match spineLB (← evS R lenv d) .nil with
    | (.box, .nil) => some .box
    | (_, as) => as[p.paramCount + p.fieldIdx]?
  | t => some t

partial def decU : LBTerm → Option Nat
  | .construct _ 0 .nil => some 0
  | .app (.construct _ 1 .nil) t => (decU t).map (· + 1)
  | _ => none

/-- The operations on unary numerals. -/
def RUt : Realizer := fun c => (natOpOf c).map fun op => (op.ar, fun vs =>
  if vs.length = op.ar then (vs.mapM decU).map fun xs => match op.f xs with
    | .nat n => numP n
    | .bool b => boolT b
    | .dec b => decT b
  else none)

/-! ## The programs -/

def pOps : Nat := 7 * 6 - 5 / 2 + 9 % 4
def pIf : Nat := if 3 < 5 then 10 else 20
def gcdF : Nat → Nat → Nat → Nat | 0, a, _ => a | f + 1, a, b => if b = 0 then a else gcdF f b (a % b)
def pGcd : Nat := gcdF 10 12 18
def pMap : Nat := (List.map (fun x => x * x) (1 :: 2 :: 3 :: .nil)).foldr (· + ·) 0
def pLen : Nat := (List.range 5).length
def pMatch : Nat := (fun n : Nat => match n with | 0 => 1 | 1 => 2 | n + 2 => n) 7
def pBeq : Nat := if Nat.beq 3 3 then 1 else 0
def pSuccF : Nat := (List.map Nat.succ (1 :: 2 :: .nil)).foldr Nat.add 0
def pSumTo : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun n r => n + r) 4

/-- The names with the expected values, in two halves for the modules `MachTestA` and `MachTestB`. -/
def progsA : List (Name × Nat) :=
  [(``pAdd, 5), (``pHalf, 2), (``pTr, 2), (``pEv, 4), (``pOps, 41), (``pIf, 10), (``pBeq, 1)]
def progsB : List (Name × Nat) := [(``pGcd, 6), (``pMap, 14), (``pLen, 5), (``pMatch, 5), (``pSuccF, 5), (``pQuot, 5)]

/-- `GenWalkBuildTest.progOf` with the fragment test of the command: the view with the unfolding equations, and the program of
`n` as declarations of the model, the newest first. -/
def progM (n : Name) (cfg : ErasureConfig) : Elab.TermElabM (EnvView × List ConstantInfo) := do
  let e : Lean.Expr := .const n .nil
  let view := EnvView.ofEnvironment (← getEnv)
  let .ok decls := collectDepsMachine view cfg e | throwError "{n}: outside"
  for d in decls do
    if (preDef? view cfg d).isSome then discard <| Meta.getUnfoldEqnFor? d.name (nonRec := true)
  let view := EnvView.ofEnvironment (← getEnv)
  let eqs := match runM view cfg e with
    | some (decls, lenv, _) => match decEnv (natTest? lenv) lenv with
      | some lu => (eqnsOf view cfg decls lu).1
      | none => .nil
    | none => .nil
  let roots := (``Eq :: ``Quot :: ``Iff :: ``Nonempty :: ``Quot.sound :: ``propext :: ``Classical.choice :: .nil) ++
    natMachineDeps ++ decls.map (·.name) ++ eqs.map (·.name) ++ n :: .nil
  let ((), (_, order)) := (roots.forM (visit view)).run ({}, #[])
  return (view, (order.toList.reverse.filterMap view.find?).map modelDecl)

def runBoth (n : Name) (v : Nat) : Elab.TermElabM String := do
  let e : Lean.Expr := .const n .nil
  let (view, P) ← progM n cfgM
  let vU := match runData view cfgU e with
    | some (_, _, _, lenv, tb) => (evS (fun _ => none) lenv tb).bind decU
    | none => none
  let some (_, lenv, tb) := runM view cfgM e | return s!"{n}: the front of the command refuses; class {vU}"
  let vM := (evS RNatS lenv tb).bind decS
  let vD := match decEnv (natTest? lenv) lenv, decC (natTest? lenv) tb with
    | some lu, some ub => (evS RUt lu ub.1).bind decU
    | _, _ => none
  unless vM == some v do throwError "{n}: the value at the settings of the command is {vM}, not {v}"
  if vU.isSome && vU != vM then throwError "{n}: class {vU}, command {vM}"
  if vD.isSome && vD != vM then throwError "{n}: decoded {vD}, command {vM}"
  let acc := match acceptProgM (youngIn P) P view cfgM e with
    | .ok _ => "accepted"
    | .error m => s!"refused: {m}"
  return s!"{n}: class {vU}, command {vM}, decoded {vD}; {acc}"

def runAll (ps : List (Name × Nat)) : Elab.Command.CommandElabM Unit := Elab.Command.liftTermElabM do
  for (n, v) in ps do logInfo (← runBoth n v)

end GenMachTest
