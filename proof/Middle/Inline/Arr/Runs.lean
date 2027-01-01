import Middle.Inline.Arr.EndW
import Middle.Inline.Arr.Data
import Middle.Inline.Arr.Opt

/-!
# Runs of programs with primitive types

`prim_ok f`: for the declaration `f : Nat` of Lean, the premises of `arr_end_correct_words` hold with the value of `f`, `textArr` writes a text for three
settings of the emitter, and VeIR's run of the smaller module returns the value of `f` and frees every object. `prim_show f` shows the result for one
setting. These are evaluations, not proofs.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.ArrFront PureVeir.Proof.RcMain.ArrF PureVeir.Proof.RcMain.Free.Reu.ArrS
open Middle.RouteRR.RcM (Built buildModule)

namespace Middle.Inline.Arr.Runs

/-- What a run gives: its number if it is below `2^63`, the number of the objects that it allocates, and of those that it does not free. -/
structure Res where
  value : Option Nat
  allocated : Nat
  live : Nat

/-- VeIR's run of the smaller module. -/
def runText (a : ArrI) (ds : Array (Decl .impure)) : Except String Res := do
  let some b := buildModule (a.part ds) | throw "no module"
  let M := (ArrLink.std (a.names ds)).M b
  let m := MemoryState.ofModule M (2 ^ 30)
  match interpretSym M E2E.rootSym #[] m with
  | .ok (m', #[.addr (.val p)]) =>
    let new := (m'.objects.toList.drop m.objects.size).filter (·.frame.isNone)
    return ⟨if p.address.toNat % 2 == 1 then some (p.address.toNat / 2) else none, new.length, (new.filter (·.live)).length⟩
  | .ok _ => throw "an unexpected result"
  | .ub _ => throw "undefined behaviour"
  | .fail _ => throw "an operation of the model fails"

/-- The text and the run, for one setting of the emitter. -/
def arrayRun (p : ArrProg) (K : RcRlink.Kd) (on lp : Bool) : Except String (Nat × Res) := do
  let a ← findArr p.ds p.want K on lp
  match textArr a p.ds with
  | .error e => throw s!"{e}: {failedArr a p.ds}"
  | .ok t => return (t.length, ← runText a p.ds)

/-- The premises of `arr_end_correct_words` for the value `k`. -/
def premises (f : Name) (k : Nat) : CoreM (Except String Unit) := do
  let comps ← arrComps f
  let env ← getEnv
  let pc := arrCtx env comps
  let F := Erasure.findConst pc.decls
  unless lcnfChecksW pc comps f do
    return .error s!"checks {failsW pc comps f}"
  match LcnfProof.Sim.evalDeclT F (progW pc comps) 1000000 f with
  | .ok (.nat n) => return if n == k && k < 2 ^ 63 then .ok () else .error s!"the run of LCNF gives {n}"
  | _ => return .error "the run of LCNF"

/-! ### The trees of the functions of the interface, for a message -/

def showAr : Ar → String
  | .er => "er"
  | .v k => s!"v {k}"
def showOp : Op → String
  | .nat n => s!".nat {n}"
  | .ctor i as => s!".ctor {i.name} {as.map showAr}"
  | .proj i x => s!".proj {i} ({showAr x})"
  | .call g as => s!".call {g} {as.map showAr}"
  | .pap g as => s!".pap {g} {as.map showAr}"
def showT : T → String
  | .no => "no"
  | .ret x => s!"ret {showAr x}"
  | .bind o k => s!"{showOp o}; {showT k}"
  | .ite x a b => s!"ite ({showAr x}) [{showT a}] [{showT b}]"

/-- The trees of the functions of the interface that the program has, and of those that they call. -/
def trees (p : ArrProg) : List String :=
  let P := progC (wrapQ false p.ds)
  let gs := (p.want.filter fun q => (P.decl? q.1).isSome).map fun q => (chase P 1000 20 q.1, q.2)
  gs.flatMap fun (g, f) =>
    let one (h : Name) : String := match treeD P 1000 h with
      | some (n, t) => s!"  {h}/{n}: {showT t}"
      | none => s!"  {h}: no tree"
    let below (l : List Name) : List Name := l.foldl (fun l h => (((treeD P 1000 h).map (·.2.calls)).getD []).foldl (·.insert ·) l) l
    s!"{f}" :: (below (below (below (below [g])))).map one

elab "prim_trees " n:ident : command => Elab.Command.liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  match ← arrFront f with
  | .error e => throwErrorAt n "{f}: {e}"
  | .ok p => logInfo ("\n".intercalate (trees p))

/-- The three settings, which together have each choice. -/
def settings : List (RcRlink.Kd × Bool × Bool) := [(.br, true, true), (.brn, false, true), (.brd, true, false)]

/-- The default list of passes, with `trap` and `cut`. -/
def passesD : List Passes.Pass := Passes.itemsPasses (Passes.items 8 {} ++ Passes.backItems true true)

def showRun (f : Name) (k : Nat) (p : Except String ArrProg) : MessageData :=
  let one (o : List Passes.Pass) : MessageData := match p.bind fun p => arrayRun (p.opt o) .br true true with
    | .error e => m!"{e}"
    | .ok (t, r) => m!"text {t} characters, value {r.value}, {r.allocated} objects, {r.live} live"
  m!"{f} = {k}: {one .nil}\n  with the passes: {one passesD}"

/-- The runs without the passes and with them. With them the run may not allocate more objects. -/
def okRun (f : Name) (k : Nat) (p : ArrProg) : CoreM Unit := do
  let q := p.opt passesD
  for (K, on, lp) in settings do
    let run (p : ArrProg) : CoreM Nat := match arrayRun p K on lp with
      | .error e => throwError "{f}: {e}"
      | .ok (_, r) => do
        unless r.value == some k && r.live == 0 do throwError "{f} = {k}: value {r.value}, {r.live} objects live"
        return r.allocated
    let n ← run p
    let m ← try run q catch e => throwError "with the passes: {e.toMessageData}"
    unless m ≤ n do throwError "{f}: {n} objects, with the passes {m}"

elab "prim_show " ns:ident+ : command => Elab.Command.liftTermElabM do
  for n in ns do withCurrHeartbeats do
    let f ← realizeGlobalConstNoOverload n
    let k ← unsafe evalConst Nat f
    logInfoAt n (showRun f k (← arrFront f))

elab "prim_ok " ns:ident+ : command => Elab.Command.liftTermElabM do
  for n in ns do withCurrHeartbeats do
    let f ← realizeGlobalConstNoOverload n
    let k ← unsafe evalConst Nat f
    match ← premises f k with
    | .error e => throwErrorAt n "{f}: {e}"
    | .ok _ => pure ()
    match ← arrFront f with
    | .error e => throwErrorAt n "{f}: {e}"
    | .ok p => okRun f k p

end Middle.Inline.Arr.Runs
