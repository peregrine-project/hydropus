import LeanToLambdaBox.Erasure.Command
import LeanToLambdaBox.FromLCNF
import Middle.FrontProg.EqDef
import Middle.FrontProg.Closed.FrontCheck
import Middle.FrontProg.Closed.InstData
import EraseProof.Machine.NV.Front
import Asm.Nat.Enc
import Middle.ComposeK.NonVacuity
import Middle.Inline.Hyd.Route
import Middle.Inline.Hyd.LazyArgs
import Middle.Inline.Hyd.PrepSource

/-!
# The front of the driver and of the command `hydropus`

* `sourceOf`: the source (`FrontSrc`) of the end theorems for a closed term. A recursive definition has the body of the rule
  `f.eq_def` (`FrontProg/EqDef.lean`), and a panic is `default`.
* `undo`: in a program from the compiler's output, a function whose code reaches a function that the route does not have
  (`missing`) is erased from its kernel term. Lean compiles `List.zipWith`, `List.take`, … as functions that push into an `Array`, by
  proved equations `@f = @g` (`@[csimp]`), and has inlined the `g` by then, so the equation is used at the function that calls `f`.
  The pure eraser makes no such replacement. The eraser in `Meta` does; `withoutArrayRepls` switches off those that lead to `Array`.

**Panics.** `panicCore msg` is `default` by definition in Lean's logic. `sourceOf` replaces each full application of `panicCore`, or of a
definition that unfolds to one, by `default` at the same instance. The message goes with it. A new value `v'` of a definition `f` with
the value `v` is taken only if Lean's kernel accepts `v = v' := rfl`; the same for the body that the rule gives a recursive function,
and for the main term.

**Default proofs.** In the same way `autoParam P s`, the type of an argument with a default proof, is `P` (`dropTactics`), in values. Types
stay as they are, and the script `s` is an axiom (`Prep.hideScripts`).

**Arguments that Lean does not evaluate**. In values and in the main term the functions that Lean's compiler unfolds
before it fixes the order of evaluation (`@[macro_inline]`: `||`, `&&`, `if`, `Option.getD`, …) are unfolded (`LazyArgs.lean`), with the same
check by the kernel. A `@[csimp]` replacement may lead back to the definition that it is unfolded in; `circular` finds these, and they
keep their value.

**What this says about the user's program.** A `Source` has the user's program (`user`), the new values (`new`) and the new main term
(`main`), and the command compiles `prepSrc user new main` (`Source.src`). `Prep.prep_value` is the theorem about these two programs. Its check
(`sourceEnv`) compares each new value with the old one again, so the checks by Lean's kernel in this file only choose which values are
proposed.

Nothing in this file is a theorem.
-/

open Lean Erasure

namespace RCBDriver

/-! ## The view -/

/-- The operations of `natOps`, on `Nat` and on machine words. -/
def natOpName (n : Name) : Bool := AsmNat.natOps.any fun op => op.name == n

/-- The view in which only the operations of `natOps` count as `@[extern]`: every other `@[extern]` function (`Array.*`, …) is
erased through its Lean definition. The front's theorem is stated for every view (`NatProg.view`). `Int.neg` stays external, so that
programs with `Int` are refused: the eraser writes a match on `Int` with `Int.neg`, whose definition is a match on `Int`, and would not
end. -/
def natExternView (v : EnvView) : EnvView := { v with isExtern := fun n => v.isExtern n && (natOpName n || n == ``Int.neg) }

/-- The operation has a function in the run-time system. The gate rejects a program that calls another one. -/
def hasCode (n : Name) : Bool := PureVeir.Proof.RcMain.natPrimsC.contains n

/-- The view in which the operations without a function in the run-time system (`Nat.shiftRight`, `Nat.land`, `UInt64.add`, …) are erased
through their Lean definitions too. `frontEndB` is false for a program that has one, also if only a proof mentions it
(`satSideFRB`), so `sourceOf` takes this view only for a program that calls one. -/
def withBodies (viewOf : EnvView → EnvView) (v : EnvView) : EnvView :=
  let v := viewOf v
  { v with isExtern := fun n => v.isExtern n && !(natOpName n && !hasCode n) }

/-! ## Panics -/

/-- The constant at the head of the body of a definition, under its λs. -/
def headOf : Lean.Expr → Option Name
  | .lam _ _ b _ => headOf b
  | .mdata _ e => headOf e
  | e => e.getAppFn.constName?

/-- `c` is `panicCore`, or its value is an application of such a constant. `fuel` bounds the length of the chain. -/
def isPanicFn (find? : Name → Option ConstantInfo) : Nat → Name → Bool
  | 0, _ => false
  | fuel + 1, c => c == ``panicCore || match find? c with
    | some (.defnInfo d) => ((headOf d.value).map (isPanicFn find? fuel)).getD false
    | _ => false

/-- The longest chain of definitions between a panicking function and `panicCore`. A longer one is left as it is. -/
def panicChain : Nat := 32

/-- `f us as` as `default`, if it is a full application of `panicCore` or unfolds to one. -/
def asDefault (find? : Name → Option ConstantInfo) : Nat → Lean.Expr → Option Lean.Expr
  | 0, _ => none
  | fuel + 1, e => match e.consumeMData.getAppFn with
    | .const c us =>
      let as := e.consumeMData.getAppArgs
      if c == ``panicCore then
        if as.size < 3 then none
        else some (mkAppN (.const ``Inhabited.default us) (as.extract 0 2 ++ as.extract 3 as.size))
      else match find? c with
        | some (.defnInfo d) =>
          if as.size < Middle.Feat.Rec.WFCheck.lamCount d.value then none
          else asDefault find? fuel ((d.value.instantiateLevelParams d.levelParams us).beta as)
        | _ => none
    | _ => none

/-- `e` with `default` for each full application of a panicking function. -/
def panicToDefault (find? : Name → Option ConstantInfo) (e : Lean.Expr) : Lean.Expr :=
  e.replace fun e => match e.getAppFn with
    | .const c _ => if isPanicFn find? panicChain c then asDefault find? panicChain e else none
    | _ => none

/-! ## Default proofs

`(h : P := by tac)` has the type `autoParam P s`, where `s : Lean.Syntax` is the tactic. By definition this is `P`; the tactic is for the
elaborator. `Lean.Syntax` is a nested inductive type, so the front refuses each program that mentions one, such as those with `Array.set`. -/

/-- `e` with `P` for each `autoParam P s`. -/
partial def dropTactics (e : Lean.Expr) : Lean.Expr :=
  e.replace fun e => if e.isAppOfArity ``autoParam 2 then some (dropTactics e.appFn!.appArg!) else none

/-! ## The source of the theorem -/

/-- What a walk over a program finds. -/
structure Walk where
  seen : NameSet := {}
  order : Array Name := #[]
  /-- The new values, of definitions and of the slots `f._unsafe_rec`. -/
  vals : Std.HashMap Name Lean.Expr := {}
  /-- Those of them that had a panic. -/
  panics : List Name := []
  /-- The values in which `@[macro_inline]` functions are unfolded, as they were before that. -/
  before : Std.HashMap Name Lean.Expr := {}
  /-- The bodies of `@[macro_inline]` functions that have been computed. -/
  bodies : Middle.Inline.Hyd.LazyArgs.Cache := {}

/-- `e` with the functions of `table` unfolded, if it mentions one. -/
def unfoldMacros (table : Middle.Inline.Hyd.LazyArgs.Table) (e : Lean.Expr) (m : Middle.Inline.Hyd.LazyArgs.Cache := {}) :
    Lean.Expr × Middle.Inline.Hyd.LazyArgs.Cache :=
  let m := m.close table e.getUsedConstants.toList
  (if Middle.Inline.Hyd.LazyArgs.mentionsTable m.table e then Middle.Inline.Hyd.LazyArgs.lazyArgs m.table e else e, m)

/-- The declarations that the fragment test reads from `todo` on: the constants of types, of the values of definitions, and of the
bodies of recursive ones, without the panics and the tactics of default proofs, and with the functions of `table` unfolded. Unlike the
fragment test it does not stop at a construct outside the fragment, such as a recursive function that has no body yet. The names `keep`
stay as they are, and in the names `eager` no function is unfolded. The constants of a value before the unfolding are read too: the program
before the step and the program after it then have the same names, as `LazyArgs.lazy_text` asks. -/
partial def walk (view : EnvView) (panics : Bool) (keep : NameSet) (todo : List Name) (w : Walk := {})
    (table : Middle.Inline.Hyd.LazyArgs.Table := fun _ => none) (eager : NameSet := {}) : Walk :=
  let walk view panics keep todo w := walk view panics keep todo w table eager
  match todo with
  | [] => w
  | c :: todo =>
    if w.seen.contains c then walk view panics keep todo w else
    let w := { w with seen := w.seen.insert c }
    match view.find? c with
    | none => walk view panics keep todo w
    | some ci =>
      let w := { w with order := w.order.push c }
      let ty := ci.type.getUsedConstants.toList
      match ci with
      | .defnInfo d =>
        if view.isExtern c then walk view panics keep (ty ++ todo) w else
        let read (n : Name) (v : Lean.Expr) (w : Walk) : List Name × Walk :=
          let v₁ := if keep.contains n then v else dropTactics v
          let v₂ := if panics && !keep.contains n then panicToDefault view.find? v₁ else v₁
          let (v', bodies) := if keep.contains n || eager.contains n then (v₂, w.bodies) else unfoldMacros table v₂ w.bodies
          let w := { w with bodies }
          let (used, w) := if v' == v₂ then (v'.getUsedConstants, w) else
            (v'.getUsedConstants ++ v₂.getUsedConstants, { w with before := w.before.insert n v₂ })
          (used.toList.map fun m => (Compiler.isUnsafeRecName? m).getD m,
            if v' == v then w else
              { w with vals := w.vals.insert n v', panics := if v₂ == v₁ then w.panics else n :: w.panics })
        let (cs, w) := read c d.value w
        let u := Compiler.mkUnsafeRecName c
        let (cs', w) := match view.find? u with
          | some (.defnInfo b) => read u b.value w
          | _ => ([], w)
        walk view panics keep (ty ++ cs ++ cs' ++ todo) w
      | .inductInfo i => walk view panics keep (ty ++ i.ctors ++ todo) w
      | .opaqueInfo o => walk view panics keep (ty ++ o.value.getUsedConstants.toList ++ todo) w
      | _ => walk view panics keep (ty ++ todo) w

/-- The view with the new values. -/
def withVals (v : EnvView) (w : Walk) : EnvView :=
  { v with find? := fun n => match v.find? n, w.vals.get? n with
      | some (.defnInfo d), some x => some (.defnInfo { d with value := x })
      | ci, _ => ci }

/-- A view for the search of names only: a value in which functions are unfolded is applied to what it was before, so it names the constants
of both. -/
def withBefore (v : EnvView) (w : Walk) : EnvView :=
  { v with find? := fun n => match v.find? n, w.before.get? n with
      | some (.defnInfo d), some x => some (.defnInfo { d with value := .app d.value x })
      | ci, _ => ci }

/-- The definitions with an unfolded value that reach themselves, through the new values and those before the unfolding. A `@[csimp]`
replacement of `f` may call a function that calls `f`; a value that names it would make the program circular. Only the kernel values are
read, where a recursive function does not name itself. -/
partial def circular (view : EnvView) (w : Walk) : List Name :=
  let v := withBefore (withVals view w) w
  let next (n : Name) : List Name := match v.find? n with
    | some (.defnInfo d) => d.value.getUsedConstants.toList
    | _ => List.nil
  -- depth first: `path` is the way to the current name, `done` the names whose search is finished
  let rec visit (path : List Name) (s : NameSet × NameSet) (n : Name) : NameSet × NameSet :=
    if path.contains n then
      (s.1, (n :: path.takeWhile (· != n)).foldl (fun s m => if w.before.contains m then s.insert m else s) s.2)
    else if s.1.contains n then s else
    let s := (next n).foldl (visit (n :: path)) s
    (s.1.insert n, s.2)
  (w.order.toList.foldl (visit List.nil) ({}, {})).2.toList

/-- The kernel accepts `v = v' := rfl`, for the value or the slot `n` of a view. -/
def checkVal (view : EnvView) (n : Name) (v' : Lean.Expr) : MetaM Bool := do
  let some (.defnInfo d) := view.find? n | return false
  let (v, v') := (renameUnsafeRec d.value, renameUnsafeRec v')
  let used := v.getUsedConstants
  let recs := d.all.filterMap fun r =>
    let r := (Compiler.isUnsafeRecName? r).getD r
    if used.contains r then (view.find? r).map fun ci => (r, ci.type) else none
  kernelDefEq d.levelParams recs v v' n

/-- The names of the front source of `e`: the closure of its constants and of `natMachineDeps` (which `CollectMHyp`
asks for), newest first, as `#fh_prog` orders them. The order is not trusted: `k1EnvCheck` checks it. -/
def srcNames (view : EnvView) (e : Lean.Expr) : List Name :=
  let roots := natMachineDeps ++ e.getUsedConstants.toList
  let ((), (_, order)) := (roots.forM (Middle.FrontProg.Closed.Inst.visit view)).run ({}, #[])
  order.toList.reverse

/-- **The user's program, the step, and what the step did.** The command compiles `s.src`, which is `prepSrc s.user s.new s.main` by definition
(`Prep.UserSource.src`). -/
structure Source extends Middle.Inline.Hyd.Prep.UserSource where
  /-- The definitions in which a panic became `default`; `[anonymous]` stands for the main term. -/
  panics : List Name
  /-- Those whose new value the kernel did not accept. They stay as they are, with the panic. -/
  kept : List Name
  /-- Those in which the kernel did not accept the unfolding of `@[macro_inline]` functions: there `&&`, `if`, … evaluate all their
  arguments. -/
  eager : List Name
  /-- Recursive functions that the program uses with too few arguments: they go through their kernel value. -/
  under : List Name
  /-- Recursive functions without an equation, with the reason. They go through their kernel value too. -/
  noEq : List (Name × String)

/-- The source for a given view. With `macros := false` the `@[macro_inline]` functions are not unfolded, for measurements. -/
partial def sourceAt (e : Lean.Expr) (viewOf : EnvView → EnvView := id) (panics : Bool := true) (macros : Bool := true) :
    MetaM Source := do
  let env ← getEnv
  let e' := if panics then panicToDefault env.find? e else e
  let mainOk ← if e' == e then pure true else kernelDefEq List.nil List.nil e e' `main
  let main := if mainOk then e' else e
  let table := if macros then Middle.Inline.Hyd.LazyArgs.macroTable env else fun _ => none
  let main' := (unfoldMacros table main).1
  let mainLazy ← if main' == main then pure true else kernelDefEq List.nil List.nil main main' `main
  let mainBefore := main
  let main := if mainLazy then main' else main
  let roots := natMachineDeps ++ main.getUsedConstants.toList ++ mainBefore.getUsedConstants.toList
  -- the scripts of default proofs are axioms before the walk, so the types do not lead to the declarations of `Lean.Syntax`
  let baseOf (bodies : NameMap DefinitionVal) : EnvView := Middle.Inline.Hyd.Prep.hideScripts (viewOf (Middle.FrontProg.EqDef.viewWith env bodies))
  -- a value that the kernel does not accept is tried again without the unfolding (`eager`), then left as it is (`keep`)
  let rec go (b : Middle.FrontProg.EqDef.Bodies) (good keep eager : NameSet) :
      MetaM (Middle.FrontProg.EqDef.Bodies × Walk × NameSet × NameSet) := do
    let view := baseOf b.bodies
    let w := walk view panics keep roots {} table eager
    let (b, changed) ← b.extend w.order.toList
    if changed then return ← go b good keep eager
    let mut good := good
    let mut (keep', eager') := (keep, eager)
    let mut bad := false
    for (n, v) in w.vals.toList do
      if good.contains n then continue
      if ← checkVal view n v then good := good.insert n else
        bad := true
        if eager.contains n then keep' := keep'.insert n else eager' := eager'.insert n
    for n in circular view w do
      bad := true
      eager' := eager'.insert n
    if !bad then return (b, w, keep, eager)
    go b good keep' eager'
  let (b, w, keep, eager) ← go {} {} {} {}
  let cfg := Middle.FrontProg.Inst.cfgK
  let names := w.order.toList
  let view := withVals (baseOf b.bodies) w
  let under := Middle.FrontProg.EqDef.unsaturated view cfg names (List.cons main List.nil)
  let bodies := under.foldl (fun m f => m.erase (Compiler.mkUnsafeRecName f)) b.bodies
  let user := baseOf bodies
  let view := withVals user w
  let source := Middle.Inline.Hyd.Prep.userOf (viewOf (Middle.FrontProg.EqDef.viewWith env bodies)) view (srcNames (withBefore view w) (.app main mainBefore))
    (isPanicFn user.find? panicChain) srcNames e main
  let base (n : Name) : Name := (Compiler.isUnsafeRecName? n).getD n
  let sorted (l : List Name) : List Name := (l.eraseDups.toArray.qsort Name.lt).toList
  return { toUserSource := source
           panics := sorted ((if mainOk && e' != e then [.anonymous] else []) ++ w.panics.map base)
           kept := sorted ((if mainOk then [] else [.anonymous]) ++ keep.toList.map base)
           eager := sorted ((if mainLazy then [] else [.anonymous]) ++ eager.toList.map base)
           under
           noEq := b.missing.toList }

/-- A name of `Source.panics`, for a message. -/
def showDef (n : Name) : String := if n.isAnonymous then "the main term" else s!"`{n}`"

/-! ## Programs of λ□ -/

/-- The names of the constants and of the inductive types that a term mentions. -/
partial def mentions : LBTerm → List Kername
  | .const kn => [kn]
  | .lambda _ b => mentions b
  | .letIn _ b b' => mentions b ++ mentions b'
  | .app f a => mentions f ++ mentions a
  | .construct i _ as => i.mutualBlockName :: as.flatMap mentions
  | .case (i, _) d bs => i.mutualBlockName :: (mentions d ++ bs.flatMap fun b => mentions b.2)
  | .proj p b => p.indType.mutualBlockName :: mentions b
  | .fix ds _ => ds.flatMap fun d => mentions d.body
  | _ => []

/-- What a declaration mentions. -/
def declMentions : GlobalDecl → List Kername
  | .constantDecl ⟨some b⟩ => mentions b
  | _ => []

/-- The declarations that `t` reaches, each before those that it mentions, as `gdecls` has them. -/
partial def tidy (lenv : GlobalDeclarations) (t : LBTerm) : GlobalDeclarations :=
  let D : Std.HashMap Kername GlobalDecl := lenv.foldl (fun m (n, d) => m.insertIfNew n d) {}
  let rec visit (r : GlobalDeclarations × Std.HashSet Kername) (n : Kername) : GlobalDeclarations × Std.HashSet Kername :=
    if r.2.contains n then r else
    match D[n]? with
    | none => r
    | some d =>
      let r := (declMentions d).foldl visit (r.1, r.2.insert n)
      ((n, d) :: r.1, r.2)
  ((mentions t).foldl visit ([], {})).1

/-- The stages of `compileK4E 3` after the front, on a λ□ program: `etaOps`, then `tailK4 3`. -/
def tailChecked (L : Pipeline.Spec.LProg) : Option (Array (Lean.Compiler.LCNF.Decl .impure)) :=
  match (Middle.ComposeK.tailK4 3).compile (Middle.EtaOps.etaOps L) with
  | .ok ds => some ds
  | .error _ => none

open PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink in
/-- The compiled program calls only functions that it has or that the run-time system has. -/
def callsOnlyCode (L : Pipeline.Spec.LProg) : Bool :=
  match tailChecked L with
  | none => false
  | some ds =>
    let S := Middle.RouteRR.Rc0.srcDs (({} : Middle.Inline.Hyd.Route).ds ds)
    (bsOf (reachD LcnfProof.PassB.mainName S) S).all hasCode

open PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink Middle.Inline.Tag in
/-- **The parts of the gate that refuse a λpure program**, for a message; empty if the gate accepts it. The parts are those of `rcCheckTag`.
What follows from another part is left out: without code for a function the counts fail too. -/
def gateWhy (r : Middle.Inline.Hyd.Route) (ds : Array (Lean.Compiler.LCNF.Decl .impure)) : List String :=
  let main := LcnfProof.PassB.mainName
  let ds' := r.ds ds
  if r.gateP ds' then List.nil else
  let e := Middle.RouteRR.Rc0.eV
  let S := Middle.RouteRR.Rc0.srcDs ds'
  let X := Middle.RouteRR.RcR.cntR r.kind ds'
  let R := reachD main S
  let D := srcD e main S
  let show_ (l : List Name) : String := ", ".intercalate (l.eraseDups.map fun n => s!"`{n}`")
  let part (b : Bool) (s : Unit → String) : List String := if b then List.nil else List.cons (s ()) List.nil
  let noCode := (bsOf R S).filter (!hasCode ·)
  let first := part noCode.isEmpty (fun _ => s!"the run-time system has no function for {show_ noCode}")
    ++ part ((keep R S).all (okD e)) (fun _ => s!"code outside the fragment in {show_ (((keep R S).filter (!okD e ·)).map (·.name))}")
    ++ part (sizesB r.contexts D main)
      (fun _ => "a `match` may get objects of other sizes than its alternatives expect (`sizesB`)")
  if !first.isEmpty then first else
  let second := part (cntGate main X && fwdB 100000 D X.dr X.ss) (fun _ => "the counts of the references do not pass their check (`rcCheckR`)")
    ++ part (rcOutR main X && ((!r.natTag && !r.loops) || tagOutB r.natTag r.loops X))
      (fun _ => "the emitted functions do not pass their check (`rcOutR`, `tagOutB`)")
  if second.isEmpty then List.cons "a part that is not named here" List.nil else second

/-- The functions without a body in the program that the run-time system does not have either. -/
def missing (lenv : GlobalDeclarations) : List Kername :=
  let ops : Std.HashSet Kername := PureVeir.Proof.RcMain.natPrimsC.foldl (fun s n => s.insert (toKername n)) {}
  lenv.filterMap fun (k, d) => match d with
    | .constantDecl ⟨none⟩ => if ops.contains k then none else some k
    | _ => none

/-- **The source of the theorem for a closed term.** `viewOf` says what is external; `panics := false` leaves the panics, and a program
that mentions one is then refused. An operation without a function in the run-time system has its Lean definition if the compiled program
calls such an operation. -/
def sourceOf (e : Lean.Expr) (viewOf : EnvView → EnvView := id) (panics : Bool := true) (macros : Bool := true) : MetaM Source := do
  let s ← sourceAt e viewOf panics macros
  match EraseProof.Machine.NV.frontMDOf s.src.view s.src.cfg s.src.e with
  | .error _ => return s
  | .ok (lenv, t) =>
    let ops : Std.HashSet Kername := AsmNat.natOps.foldl (fun s op => s.insert (toKername op.name)) {}
    if !(missing (tidy lenv t)).any ops.contains || callsOnlyCode (lenv, t) then return s
    sourceAt e (withBodies viewOf) panics macros

/-! ## The front from the compiler's output -/

/-- The kernel term of `n` reaches an external function of Lean that is no operation on numbers, without passing through another function
of the program `names`. Such a term is not tried. -/
def hopeless (env : Environment) (viewOf : EnvView → EnvView) (names : List Name) (n : Name) : Bool :=
  let v := viewOf (EnvView.ofEnvironment env)
  let stop : NameSet := names.foldl (fun s m => if m == n then s else s.insert m) {}
  let v := { v with find? := fun m => if stop.contains m then none else v.find? m }
  (walk v true {} (List.cons n List.nil)).order.any fun f => isExtern env f && !natOpName f

/-- The body of `n` from its kernel term, with the declarations that it needs and that `lenv` does not have, and the panics replaced in it.
`none` if that reaches a function without code or one of `bad`. -/
def fromKernel (viewOf : EnvView → EnvView) (panics : Bool) (names : List Name) (lenv : GlobalDeclarations)
    (bad : Std.HashSet Kername) (n : Name) : MetaM (Option (GlobalDeclarations × GlobalDecl × List Name)) := do
  let some (.defnInfo c) := (← getEnv).find? n | return none
  if hopeless (← getEnv) viewOf names n then return none
  let k := toKername n
  let s ← sourceAt (.const n (c.levelParams.map .param)) (withBodies viewOf) panics
  let .ok (l, b) := EraseProof.Machine.NV.frontMDOf s.src.view s.src.cfg s.src.e | return none
  -- what is new: the program keeps its own version of a function that both have
  let l := tidy (l.filter fun (k', _) => k' == k || !lenv.any (·.1 == k')) b
  unless (missing l).isEmpty && !l.any fun (_, d) => (declMentions d).any bad.contains do return none
  return (l.find? (·.1 == k)).map fun d => (l, d.2, s.panics)

/-- The operation takes and returns values of `Nat` only. So its definition fits in the compiler's output, where a machine word is no
object of the structure that Lean defines it as. -/
def onNat (env : Environment) (n : Name) : Bool :=
  ((env.find? n).map fun c => c.type.getUsedConstants.all (· == ``Nat)).getD false

/-- The program with the functions that reach a `missing` one erased from their kernel terms, where these do without. An operation on
`Nat` without code gets its own Lean definition. For the other missing functions the search goes to their callers, and stops at the first
that has such a kernel term. `names`: the constants of the program. Returns the functions so treated, and the panics replaced in them. -/
def undo (viewOf : EnvView → EnvView) (panics : Bool) (names : List Name) (lenv : GlobalDeclarations) (t : LBTerm) :
    MetaM (GlobalDeclarations × LBTerm × List Name × List Name) := do
  let env ← getEnv
  let mut lenv := tidy lenv t
  let mut done : List Name := []
  let mut dropped : List Name := []
  -- the declarations of the program come first, so they are kept where both have one
  let put (lenv l : GlobalDeclarations) (k : Kername) (d : GlobalDecl) := lenv.map (fun (k', d') => (k', if k' == k then d else d')) ++ l
  for op in AsmNat.natOps do
    let k := toKername op.name
    unless onNat env op.name && (missing lenv).contains k do continue
    if let some (l, d, ps) ← fromKernel viewOf panics names lenv {} op.name then
      done := op.name :: done
      dropped := ps ++ dropped
      lenv := put lenv l k d
  let mut bad : Std.HashSet Kername := .ofList (missing lenv)
  let mut again := true
  while again do
    again := false
    for n in names do
      let k := toKername n
      if bad.contains k || done.contains n then continue
      let some (_, d) := lenv.find? (·.1 == k) | continue
      unless (declMentions d).any bad.contains do continue
      again := true
      match ← fromKernel viewOf panics names lenv bad n with
      | some (l, d', ps) =>
        done := n :: done
        dropped := ps ++ dropped
        lenv := put lenv l k d'
      | none => bad := bad.insert k
  return (tidy lenv t, t, done, dropped.eraseDups)

/-- **The front from the compiler's output** for the constant `n`: the λ□ program, the functions that are erased from their kernel terms,
and the panics replaced in them. -/
def lcnfFront (n : Name) (viewOf : EnvView → EnvView) (panics : Bool) :
    MetaM (GlobalDeclarations × LBTerm × List Name × List Name) := do
  let .untyped lenv (some t) ← FromLCNF.eraseDecl n .base Middle.FrontProg.Inst.cfgK | throwError "front (LCNF): no main term"
  if (missing (tidy lenv t)).isEmpty then return (lenv, t, [], [])
  undo viewOf panics ((← FromLCNF.gatherGraph .base true n).toList.map (·.1)) lenv t

/-! ## The front in `Meta`, for `force` -/

/-- The functions `f` of the `@[csimp]` replacements `(f, g)` where `g`, or a function that it calls, is an external function of
`Array`. -/
def arrayRepls : CoreM (List Name) := do
  let env ← getEnv
  let all := (Compiler.CSimp.ext.getState env).map.fold (fun l f e => (f, e.toDeclName) :: l) List.nil
  let bad ← all.filterM fun (_, g) => do
    let G ← FromLCNF.gatherGraph .base true g
    return G.toList.any fun (n, _) => n.getRoot == `Array && isExtern env n
  return bad.map (·.1)

/-- Runs `x` without the replacements of `arrayRepls`. -/
def withoutArrayRepls {α : Type} (x : CoreM α) : CoreM α := do
  let saved ← getEnv
  let gone : NameSet := (← arrayRepls).foldl (·.insert ·) {}
  try
    setEnv <| Compiler.CSimp.ext.modifyState saved fun s =>
      { s with map := s.map.fold (fun m f e => if gone.contains f then m else m.insert f e) {} }
    x
  finally setEnv saved

end RCBDriver
