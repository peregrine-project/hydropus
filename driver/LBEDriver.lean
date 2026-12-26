import LBoxEntry.RouteEq
import LcnfProof.PassBN.FuelS
import Middle.Inline.Hyd.Driver
import Middle.FrontProg.Own.Report
import PureVeir.Compiler.RCBorrowEmit
import PureVeir.Compiler.EmitFast
import PureVeirTest.VeirHarness

/-!
# The driver of the route from λ□

`#lbox_entry "f.ast" to "out/NAME" [fuel K] [expect N]` reads the λ□ file `f.ast` (MetaRocq's
erasure, Peregrine's Rocq plugin) with the verified reader `LBoxEntry.readLB`, reports the program's constructs and runs the checked route `LBoxEntry.routeLB (2^40) 3`
(the checks of the composite `LBoxEntry.lbox_veir_correct`). It writes `out/NAME.stats` with
`stage=…` and either `refused=<stage>: <check or construct>` and no module, or the modules
`out/NAME.none.mlir` (the module of the composite, `emitCN` on the declarations `routeLB` returns)
and `out/NAME.b.mlir` (the emitter with borrowed parameters, `compileProgRCB`, on the same
declarations: the build measured for time; the composite's theorem is not about this module).

Stages and their checks, in order:

1. `read`: the reader; on a parse error, the D1 fragment (`tVar`, `tEvar`, `tCoFix`, `tLazy`,
   `tForce`, float, string or array primitives, which `LBTerm` lacks) is named if the file has it.
2. `source`: `srcOK` (`axFree`: no axiom; the bodies and the main term with small integers and
   without the binder `limbs`) and `frontCheckR RNatS` (`inv0`: closed main term and bodies, no
   binder `limbs` in the passes' sense; `rgoodB`).
3. `lbox`: the λ□ passes `m4ProgK keepAll 3`.
4. `tail`: `natChecks` (named conjunct by conjunct), pass B, the λpure passes, the emitter,
   `emitCheckN`.

With `fuel K` the driver also evaluates the input with the fuel evaluator `evalS RNatS K`
and reports whether the value is first-order (`foValB`) and, for a unary `nat`, its number
(`natOfLB`), compared with `expect N`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof PureVeir.Compiler
open LcnfProof.PassB.N (RNatS evalS)

namespace LBEDriver

def ms (t0 : Nat) : IO Nat := do return (← IO.monoMsNow) - t0

/-- The constructs of MetaRocq's `EAst.term` outside `LBTerm` (difference D1), as the S-expression keywords
of Peregrine's format. -/
def d1Words : List String :=
  ["tVar", "tEvar", "tCoFix", "tLazy", "tForce", "primFloat", "primString", "primArray"]

/-! ## Constructs of a program -/

mutual
/-- `(mutual fixpoint blocks, fixpoints nested in a fixpoint body, all fixpoint blocks)` of a term;
`inFix`: the term is inside a fixpoint body. -/
def fixStats (inFix : Bool) : LBTerm → Nat × Nat × Nat
  | .lambda _ b | .proj _ b => fixStats inFix b
  | .letIn _ b b' | .app b b' => add (fixStats inFix b) (fixStats inFix b')
  | .construct _ _ as => fixStatsL inFix as
  | .case _ d bs => add (fixStats inFix d) (fixStatsB inFix bs)
  | .fix ds _ => add (if ds.length > 1 then 1 else 0, if inFix then 1 else 0, 1) (fixStatsD ds)
  | _ => (0, 0, 0)
def fixStatsL (inFix : Bool) : List LBTerm → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | a :: as => add (fixStats inFix a) (fixStatsL inFix as)
def fixStatsB (inFix : Bool) : List (List BinderName × LBTerm) → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | (_, b) :: bs => add (fixStats inFix b) (fixStatsB inFix bs)
def fixStatsD : List (@FixDef LBTerm) → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | d :: ds => add (fixStats true d.body) (fixStatsD ds)
def add (a b : Nat × Nat × Nat) : Nat × Nat × Nat := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
end

def progFix (p : GlobalDeclarations × LBTerm) : Nat × Nat × Nat :=
  p.1.foldl (fun acc e => match e.2 with
    | .constantDecl ⟨some b⟩ => add acc (fixStats false b)
    | _ => acc) (fixStats false p.2)

/-! ## Values -/

/-- The head and the arguments of an application spine. -/
def spine : LBTerm → LBTerm × List LBTerm
  | .app f a => let (h, as) := spine f; (h, as ++ [a])
  | t => (t, [])

/-- `FoVal` decided: `□` or a constructor spine with empty block arguments over such values. -/
partial def foValB (t : LBTerm) : Bool :=
  match t with
  | .box => true
  | _ => match spine t with
    | (.construct _ _ List.nil, as) => as.all foValB
    | _ => false

/-- The number of a unary `nat` value (`O`, `S`): constructors 0 and 1 of an inductive whose name
ends in `nat`. -/
partial def natOfLB (t : LBTerm) : Option Nat :=
  match spine t with
  | (.construct i 0 List.nil, List.nil) => if i.mutualBlockName.2 == "nat" then some 0 else none
  | (.construct i 1 List.nil, [x]) => if i.mutualBlockName.2 == "nat" then (natOfLB x).map (· + 1) else none
  | _ => none

/-! ## The checks named -/

/-- The conjuncts of `natChecks`, by name. -/
def natChecksNamed (lenv : GlobalDeclarations) (t : LBTerm) : List (String × Bool) :=
  [("closedn 0 t", closedn 0 t), ("G0.wfix t", LcnfProof.LBEnv.G0.wfix t),
   ("satT t", LcnfProof.PassB.N.satT t),
   ("bodiesClosedB", NaturalModel.LBEvalFuel.bodiesClosedB lenv),
   ("G0.lenvWfixB", LcnfProof.LBEnv.G0.lenvWfixB lenv), ("satLB", LcnfProof.PassB.N.satLB lenv),
   ("axNoBodyB", LcnfProof.PassB.N.axNoBodyB lenv), ("axResOKB", LcnfProof.PassB.N.axResOKB lenv),
   ("inputCheck", LcnfProof.PassB.N.inputCheck lenv t)]

/-- The conjuncts of the source checks, by name. -/
def sourceNamed (p : GlobalDeclarations × LBTerm) : List (String × Bool) :=
  [("axFree", LBoxEntry.axFree p.1),
   ("bodies smallLits/noLimbs", LBoxEntry.bodiesAll (fun b => LcnfProof.Init.smallLits b && LcnfProof.Init.noLimbs b) p.1),
   ("main smallLits", LcnfProof.Init.smallLits p.2), ("main noLimbs", LcnfProof.Init.noLimbs p.2),
   ("shrinkCheck (closed main term and bodies)", Middle.shrinkCheck p),
   ("noLimbsProg", Middle.LBoxNat.noLimbsProg p), ("rgoodB", Middle.LBoxNat.rgoodB p.1)]

def firstFalse (l : List (String × Bool)) : Option String := (l.find? (!·.2)).map (·.1)

def heapL : Nat := 2 ^ 40

def writeStats (f : String) (st : List String) : IO Unit :=
  IO.FS.writeFile (f ++ ".stats") ("\n".intercalate st ++ "\n")

/-- The stage reached, in `f.progress` (so that a run stopped by a timeout names its stage). -/
def mark (f s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk (f ++ ".progress") .append
  h.putStrLn s!"{← IO.monoMsNow} {s}"; h.flush

/-- The driver on one file. -/
def run (file out : String) (fuel : Option Nat) (expect : Option Nat) : IO (List String) := do
  let t0 ← IO.monoMsNow
  IO.FS.writeFile (out ++ ".progress") ""
  mark out "read"
  let s ← IO.FS.readFile file
  let mut st : List String := [s!"file={file}", s!"bytes={s.utf8ByteSize}"]
  let p ← match LBoxEntry.readLB s with
    | .ok p => pure p
    | .error e =>
      let d1 := d1Words.filter fun w => (s.splitOn ("(" ++ w)).length > 1
      let st' := st ++ ["stage=read", s!"read_ms={← ms t0}",
        if d1.isEmpty then s!"refused=read: {e.take 300}"
        else s!"refused=D1 fragment: {", ".intercalate d1} ({e.take 200})"]
      writeStats out st'
      return st'
  let (nmut, nnest, nfix) := progFix p
  st := st ++ [s!"read_ms={← ms t0}", s!"lbox_decls={p.1.length}",
    s!"fix_blocks={nfix}", s!"mutual_fix_blocks={nmut}", s!"nested_fix={nnest}"]
  -- the optional evaluation of the input
  if let some k := fuel then
    let t1 ← IO.monoMsNow
    match evalS RNatS k p.1 p.2 with
    | none => st := st ++ [s!"eval=none at fuel {k}", s!"eval_ms={← ms t1}"]
    | some v =>
      let n := natOfLB v
      st := st ++ [s!"eval_ms={← ms t1}", s!"eval_fo={foValB v}",
        s!"eval_nat={n.map toString |>.getD "-"}"] ++
        (match expect, n with
         | some e, some n => [s!"eval_expected={if e == n then "ok" else s!"MISMATCH (expected {e})"}"]
         | _, _ => [])
  mark out "source checks"
  if let some c := firstFalse (sourceNamed p) then
    let st' := st ++ ["stage=source", s!"refused=source: {c}"]
    writeStats out st'; return st'
  let t2 ← IO.monoMsNow
  mark out "lbox passes"
  let some pq' := Middle.LBoxNat.m4ProgK LBoxEntry.keepAll 3 p
    | do let st' := st ++ ["stage=lbox", "refused=λ□ passes: no program"]; writeStats out st'; return st'
  st := st ++ [s!"lbox_ms={← ms t2}", s!"lbox_out_decls={pq'.1.length}"]
  mark out "natChecks"
  if let some c := firstFalse (natChecksNamed pq'.1 pq'.2) then
    let st' := st ++ ["stage=tail", s!"refused=natChecks: {c}"]
    writeStats out st'; return st'
  let t3 ← IO.monoMsNow
  mark out "tail (pass B, λpure passes, emitter, emitCheckN)"
  -- `routeLB heapL 3 p` after the source checks and the λ□ passes (`LBoxEntry.routeLB_eq_tail`)
  match (Middle.RouteFix.tailE heapL pq').mapError LBoxEntry.LBErr.tail with
  | .error e =>
    let st' := st ++ [s!"route_ms={← ms t3}", "stage=tail", s!"refused={e}"]
    writeStats out st'; return st'
  | .ok (ds, _) =>
    st := st ++ [s!"route_ms={← ms t3}", "stage=accepted", s!"lambdapure_decls={ds.size}",
      "checks=pass (routeLB = .ok by LBoxEntry.routeLB_eq_tail; LBoxEntry.routeLB_ok: every decidable check of LBoxEntry.lbox_veir_correct holds)"]
    let P := PureVeir.Proof.IProg.ofDeclsP (E2E.NatW.wrapDs ds)
    let roots := [LcnfProof.PassB.mainName]
    for k in ["none", "b"] do
      mark out s!"module {k}"
      let t4 ← IO.monoMsNow
      let res := match k with
        | "none" => compileProg P roots
        | _ => compileProgRCB P roots
      match res with
      | .error err => st := st ++ [s!"{k}: error=emitter: {err}"]
      | .ok C =>
        let txt := C.module.print
        st := st ++ [s!"{k}: emit_ms={← ms t4}", s!"{k}: mlir_funcs={C.module.funcs.length}"]
        match PureVeirTest.VeirCheck.parseModule txt with
        | .error err => st := st ++ [s!"{k}: error=VeIR parser: {err.take 300}"]
        | .ok (ctx, op) =>
          let txt2 ← PureVeirTest.VeirCheck.printVeir ctx op
          IO.FS.writeFile (out ++ "." ++ k ++ ".mlir") txt2
          st := st ++ [s!"{k}: veir_mlir_bytes={txt2.utf8ByteSize}"]
    writeStats out st
    return st

syntax (name := lboxEntry) "#lbox_entry " str " to " str (&" fuel " num)? (&" expect " num)? : command

@[command_elab lboxEntry]
def lboxEntryElab : Elab.Command.CommandElab
  | `(#lbox_entry $f:str to $o:str $[fuel $k:num]? $[expect $e:num]?) => do
    let st ← run f.getString o.getString (k.map (·.getNat)) (e.map (·.getNat))
    logInfo m!"{"\n".intercalate st}"
  | _ => Elab.throwUnsupportedSyntax

end LBEDriver
