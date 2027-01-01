import Middle.Inline.Arr.Source
import EraseProof.MachineEnv.Counters
import EraseProof.MachineEnv.EnvTimes

/-!
# The time of each part of the source for a program with primitive types

`sourceTimes say lits e` does the steps of `Middle.Inline.Arr.sourcePAt lits e []` one by one, with a line for each: the search for the functions with an equation (`hotNames`), the
replacements (`Repl.replace`), the walk over the declarations, the comparisons of the new values with the old ones by Lean's kernel, the search for a circle, the order of the names, and
`sourceAt` as a whole. The counters say how often the step `pre` runs on a value, and how long.

This is a tool for measurements: no theorem and no command uses it.
-/

open Lean Meta Erasure EraseProof
open EraseProof.ProgModel Middle.FrontProg.Closed
open EraseProof.MachineEnv.Lazy (threadMs)

namespace Hydropus.SourceTimes

open Middle.Inline.Arr RCBDriver

/-- `x` with its time and the counters. -/
def staged {α : Type} (say : String → IO Unit) (n : String) (x : MetaM α) : MetaM α := do
  say s!"@{n}"
  let t ← threadMs
  let a ← withCurrHeartbeats x
  say s!"{n}: {(← threadMs) - t} ms; {← EraseProof.Counters.report ["other", "pre", "matchersP", "unfoldC", "isExtern"]}"
  return a

/-- The arguments that `sourcePAt lits e []` gives to `sourceOf`: the step on values and the view, both counted. -/
def settings (env : Environment) (lits : Bool) : (Lean.Expr → Lean.Expr) × (EnvView → EnvView) × (Name → Bool) :=
  let cases := prims.filterMap fun p => (Middle.Inline.Hyd.Repl.equationOf env (fun _ => false) {} p.cases).map (·.1)
  let own := (primImpls ++ prims.map (·.make) ++ cases).filterMap fun f => (env.find? f).bind (·.value?)
  let ownStays (c : Name) : Bool := staysP env c && !primOpens.contains c && !prims.any (·.make == c)
  let make (x : Lean.Expr) : Lean.Expr := x.replace fun
    | .const c us => (prims.find? (·.ctor == c)).map fun p => .const p.make us
    | _ => none
  let pre (x : Lean.Expr) := EraseProof.Counters.count 1 fun _ =>
    let isOwn := own.contains x
    let y := EraseProof.Counters.count 3 fun _ => unfoldC env (if isOwn then ownStays else staysP env) (if isOwn then x else splitLits (natStepP env.find? x))
    let x := betaAtoms (EraseProof.Counters.count 2 fun _ => matchersP env y)
    if isOwn then x else strLits (make (natCasesP env x))
  let view (v : EnvView) :=
    let v := numView (hideDefs List.nil (withBodies natExternView v))
    let v := { v with isExtern := fun n => EraseProof.Counters.count 4 fun _ => v.isExtern n && eqnB n }
    if lits then litView v else v
  (pre, view, ownStays)

/-- **The time of each part** of `sourcePAt lits e []`, for the term `e` after `strLits` if `lits`. -/
def sourceTimes (say : String → IO Unit) (lits : Bool) (e : Lean.Expr) : MetaM Unit := do
  let env ← getEnv
  let e := if lits then strLits e else e
  let (pre, viewOf, ownStays) := settings env lits
  let clean (x : Lean.Expr) : Lean.Expr := panicToDefault env.find? (pre (dropTactics x))
  let isExtern (n : Name) : Bool := (viewOf (EnvView.ofEnvironment env)).isExtern n || ofInterface n
  let hot ← staged say "hotNames" (IO.lazyPure fun _ => Middle.Inline.Hyd.Repl.hotNames env isExtern {} clean (clean e).getUsedConstants.toList true false)
  say s!"  {hot.size} names"
  let (r?, kept) ← staged say "Repl.replace (with hotNames)" (Middle.Inline.Hyd.Repl.replace e isExtern clean {} true 0 true)
  let some r := r? | say "  nothing is replaced"
  say s!"  {r.replaced.length} replaced, {r.copies.length} copies, {kept.length} kept"
  discard <| staged say "the kernel on the proof of the equation" (return (Kernel.check (← getEnv) {} r.proof) matches .ok _)
  discard <| staged say "collectAxioms" (r.proof.getUsedConstants.foldlM (init := 0) fun k n => return k + (← collectAxioms n).size)
  let env' ← getEnv
  let assumed := List.cons ``funext (r.unfolds ++ r.huge).eraseDups
  let s ← staged say "sourceAt" (sourceAt r.new viewOf true true (some (r.user, r.proof)) assumed pre (unfoldsC env ownStays))
  say s!"  {s.user.names.length} names, {s.changed.length} changed, {s.kept.length} kept, {s.eager.length} eager"
  -- the parts of `sourceAt`, once each, on the view without the bodies of the rule
  let base := Middle.Inline.Hyd.Prep.hideScripts (Middle.Inline.Hyd.Prep.hideDecls assumed (viewOf (EnvView.ofEnvironment env')))
  let roots := natMachineDeps ++ (Lean.Expr.app r.new (.app r.user r.proof)).getUsedConstants.toList
  let table := Middle.Inline.Hyd.LazyArgs.macroTable env'
  let w ← staged say "one walk" (IO.lazyPure fun _ => walk base true {} roots {} table {} {} pre)
  say s!"  {w.order.size} names, {w.vals.size} new values"
  discard <| staged say "extendBodies" (extendBodies {} w.order.toList)
  let slow ← IO.mkRef (#[] : Array (Nat × Name))
  discard <| staged say "checkVal of the new values" (w.vals.toList.forM fun (n, v) => do
    let t ← threadMs
    discard <| checkVal base n v w.bodies.table
    let d := (← threadMs) - t
    if d > 50 then slow.modify (·.push (d, n)))
  say s!"  {((← slow.get).qsort (·.1 > ·.1)).toList.take 12}"
  discard <| staged say "circular" (IO.lazyPure fun _ => circular base w)
  discard <| staged say "srcNames" (IO.lazyPure fun _ => srcNames (withBefore (withVals base w) w) (.app r.new (.app r.user r.proof)))
  discard <| staged say "frontMDOf" (IO.lazyPure fun _ => (EraseProof.Machine.NV.frontMDOf s.src.view s.src.cfg s.src.e) matches .ok _)
  discard <| staged say "onlyLive" (IO.lazyPure fun _ => (onlyLive s).changed.length)
  discard <| staged say "wordOpsP" (IO.lazyPure fun _ => (wordOpsP env s.src).length)
  match EraseProof.Machine.NV.frontMDOf s.src.view s.src.cfg s.src.e with
  | .ok _ => say "  the front accepts it"
  | .error err => say s!"  the front refuses it: {(err.describe.take 300).toString}"
  -- the real function, with a line at each source that the front accepts
  let adapt (_ : Lean.Expr) (_ : Option (Lean.Expr × Lean.Expr)) (_ : List Name) (s : Source) : MetaM Source := do
    say s!"  adapt at {← threadMs} ms, {s.user.names.length} names"
    let large := s.user.names.foldl (fun l n => match env'.find? n with
      | some (.defnInfo d) => largeLits d.value l
      | _ => l) (largeLits e {})
    say s!"  largeLits done at {← threadMs} ms: {large.size}"
    let mut k := 0
    for n in s.user.names do
      if let some (.thmInfo t) := env'.find? n then
        let type := natStepP env'.find? t.type
        unless type == t.type do
          k := k + 1
          discard <| kernelDefEq t.levelParams List.nil t.type type `pred
    say s!"  {k} statements compared at {← threadMs} ms"
    let s := onlyLive s
    say s!"  onlyLive done at {← threadMs} ms, {(wordOpsP env s.src).length} operations on words"
    return s
  setEnv env
  let t ← threadMs
  say s!"@sourceOf of the driver at {t} ms"
  let s ← staged say "sourceOf of the driver" (sourceOf e viewOf (repls := true) (adapt := adapt) (pre := pre) (unfolds := unfoldsC env ownStays)
    (stay := ofInterface) (uniform := true))
  say s!"  {s.user.names.length} names, replaced {s.replaced}, refused {s.refused.map fun (f, g, w) => (f, g, (w.take 80).toString)}"
  let s ← staged say "sourcePAt" (sourcePAt lits e List.nil)
  say s!"  {s.user.names.length} names"
  say "end"

/-- The declarations of the user's program of `sourceP e`, the newest first, and the new values, for `EraseProof.MachineEnv.Trace.traceDecl`. -/
def sourceDump (e : Lean.Expr) : MetaM (List ConstantInfo × List (Name × Lean.Expr)) := do
  let s ← sourceP e
  let P := s.user.P
  return (P, P.filterMap fun ci => (s.new ci.name).map (ci.name, ·))

/-- `sourceDump`, or `sourceTimes` with nothing as the result: one function for `SourceNative.lean`, since a module with two copies did not end in 9 minutes. -/
def sourceTool (dump : Bool) (say : String → IO Unit) (lits : Bool) (e : Lean.Expr) : MetaM (List ConstantInfo × List (Name × Lean.Expr)) := do
  if dump then sourceDump e else
    sourceTimes say lits e
    return (List.nil, List.nil)

end Hydropus.SourceTimes
