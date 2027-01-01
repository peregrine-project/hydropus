import NaturalModel.Er.Gen.MachOpsK
import NaturalModel.Er.Gen.MachTest

/-!
# Runs of the class at the settings of the command

`acceptK` on the programs of `MachTest`, with the environment, the axioms, the types of the operations and the main term. The
equations of the operations (`chk`) are left out here: their check is `kernelOpsB`, in another package. The runs are in
`MachAccTestA` and `MachAccTestB`. `runBad`: changed outputs of the eraser are refused.
-/

set_option autoImplicit false

namespace GenMachTest

open Lean Erasure EraseProof NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach GenWalkBuildTest

/-- The names of the declarations of the model for `e`, the newest first, as `progM`. -/
def classNames (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : List Name :=
  let r := match runM view cfg e with
    | some (decls, lenv, _) => match decEnv (natTest? lenv) lenv with
      | some lu => decls.map (·.name) ++ (eqnsOf view cfg decls lu).1.map (·.name)
      | none => decls.map (·.name)
    | none => .nil
  let roots := (``Eq :: ``Quot :: ``Iff :: ``Nonempty :: ``Quot.sound :: ``propext :: ``Classical.choice :: .nil) ++
    natMachineDeps ++ r ++ e.getUsedConstants.toList
  let ((), (_, order)) := (roots.forM (visit view)).run ({}, #[])
  order.toList.reverse

/-- The class accepts `n`. -/
def runAcc (n : Name) : Elab.TermElabM Unit := do
  let (view, _) ← progM n cfgM
  let ns := classNames view cfgM (.const n .nil)
  match acceptK (fun _ => true) 300 (classP view ns) view cfgM (.const n .nil) with
  | .ok _ => logInfo s!"{n}: in the class ({ns.length} declarations)"
  | .error m => throwError s!"{n}: refused: {m}"

def runAccs (ps : List (Name × Nat)) : Elab.Command.CommandElabM Unit := Elab.Command.liftTermElabM do
  for (n, _) in ps do runAcc n

/-- The check of the output of the eraser for `n`, changed by `f`. -/
def runBad (n : Name) (f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm) : Elab.TermElabM (Except String Unit) := do
  let e : Lean.Expr := .const n .nil
  let (view, P) ← progM n cfgM
  let some (decls, lenv, tb) := runM view cfgM e | throwError "{n}: the front refuses"
  let some lu := decEnv (natTest? lenv) lenv | throwError "{n}: decoding"
  let some ub := decC (natTest? lenv) tb | throwError "{n}: decoding"
  let (lu', ub') := f (lu, ub.1)
  let eqs := eqnsOf view cfgM decls lu
  let ds := declsIn P (decls ++ eqs.1)
  let S := (findS ds lu eqs.2 e ub.1).filter fun a => (bodyOf? lu (toKername a.1)).isSome
  return checkProgM walkC (youngIn P) ds lu' S eqs.2 e ub'

/-- The unchanged output of `n` is accepted; with another main term, or with one changed body, it is refused. -/
def runBads (n : Name) : Elab.Command.CommandElabM Unit := Elab.Command.liftTermElabM do
  let acc := fun r : Except String Unit => match r with | .ok _ => true | .error _ => false
  unless acc (← runBad n id) do throwError "{n}: refused"
  if acc (← runBad n fun (l, t) => (l, .app (.construct natIndP 1 .nil) t)) then
    throwError "{n}: a changed main term is accepted"
  let kn := toKername n
  if acc (← runBad n fun (l, t) => (l.map fun (k, d) => if k == kn then (k, .constantDecl ⟨some (numP 0)⟩) else (k, d), t)) then
    throwError "{n}: a changed body is accepted"
  logInfo s!"{n}: two changed outputs are refused"

end GenMachTest
