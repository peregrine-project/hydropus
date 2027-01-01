import Hydropus.Entry.CodecTest
import Hydropus.IO.Test

/-!
# The compiled programs in VeIR's interpreter

`#entry f at a₁, …, aₙ`: the program of `f` (`programOf`) passes the checks of the theorem, the driver runs on the module at the words of the arguments, and the
operations are those of `entry_trace` at the value of `f` by Lean's kernel. No object is live at the end.
-/

open Lean Meta Elab Command Hydropus.Entry Hydropus.IO

namespace Hydropus.Entry.Test

/-- The trees of closed terms, by reduction with the kernel. -/
partial def treeOf (v : Lean.Expr) : MetaM Val := do
  let nf (e : Lean.Expr) : MetaM Lean.Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  let v ← nf v
  let number (e : Lean.Expr) : MetaM Nat := do
    let mut e ← nf e
    let mut k := 0
    while e.isAppOfArity ``Nat.succ 1 do
      e ← nf e.appArg!
      k := k + 1
    match e with
    | .lit (.natVal n) => return n + k
    | .const ``Nat.zero _ => return k
    | _ => throwError "no number:{indentExpr e}"
  match v.getAppFn.constName?, v.getAppArgs with
  | some ``Val.num, a => return .num (← number a[0]!)
  | some ``Val.con, a => return .con (← number a[0]!) (← treeOf a[1]!)
  | some ``Val.nil, _ => return .nil
  | some ``Val.cons, a => return .cons (← treeOf a[0]!) (← treeOf a[1]!)
  | _, _ => throwError "no tree:{indentExpr v}"

syntax "#entry " term:max (" at " term,+)? : command

/-- Compiles, runs, and compares. -/
def check (f : Lean.Expr) (as : Array Lean.Expr) : TermElabM Unit := do
  let c ← match ← programOf f with
    | .ok c => pure c
    | .error m => throwError m
  let name ← mkAuxDeclName `entry
  addDecl <| .defnDecl { name, levelParams := .nil, type := ← inferType c.term, value := c.term, hints := .abbrev, safety := .safe }
  if let .error r := kernelPure ({} : Config).route.box (← (sourceOf {} (mkConst name)).run').src then throwError "{toString r}"
  let q ← Hydropus.IO.Test.moduleOf (fun s => (kitOf s).isSome) name
  let vs ← as.toList.mapM fun a => do treeOf (← treeTerm a)
  let v ← treeOf (← treeTerm (mkAppN f as))
  let input := if as.isEmpty then acks (some v) else (wordsOf vs).length :: wordsOf vs ++ acks (some v)
  let ops := (if as.isEmpty then .nil else (opCount, 0) :: reads (wordsOf vs).length) ++ (result (some v)).1
  match drive (Hydropus.IO.Test.oracle q) input (Hydropus.IO.Test.start q) with
  | .ok (m, out) =>
    let new := Hydropus.IO.Test.fresh (Hydropus.IO.Test.start q) m
    unless out == (ops, some 0) do throwError "{repr out}, expected {repr ops}"
    unless new.all (!·.live) do throwError "live objects"
    logInfo m!"right: {v.words}, allocated {new.length}, live 0"
  | .ub _ => throwError "undefined behaviour"
  | .fail _ => throwError "failure"

/-- `#refused f at a₁, …, aₙ`: the front end or a check refuses the program. The limits are those of `missing-features.md` that other parts of the compiler have. If one is
removed, the command fails, and the line becomes an `#entry`. -/
syntax "#refused " term:max (" at " term,+)? : command

def checkTerms (f : Term) (as : Array Term) : TermElabM Unit := do
  let e ← Term.elabTerm f none
  let as ← as.mapM fun a => do
    let a ← Term.elabTerm a none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars a
  Term.synthesizeSyntheticMVarsNoPostponing
  check (← instantiateMVars e) as

elab_rules : command
  | `(#entry $f $[at $as,*]?) => liftTermElabM <| withoutModifyingEnv <| checkTerms f ((as.map (·.getElems)).getD #[])
  | `(#refused $f $[at $as,*]?) => liftTermElabM <| withoutModifyingEnv do
    let e ← try checkTerms f ((as.map (·.getElems)).getD #[]); pure none catch e => pure (some e)
    match e with
    | none => throwError "the program is compiled now"
    | some e => logInfo m!"refused: {e.toMessageData}"

end Hydropus.Entry.Test
