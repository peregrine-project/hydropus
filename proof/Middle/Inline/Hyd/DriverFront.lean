import LeanToLambdaBox.Erasure.Command
import LeanToLambdaBox.FromLCNF
import Middle.FrontProg.EqDef
import Middle.FrontProg.Closed.FrontCheck
import Middle.FrontProg.Closed.InstData
import EraseProof.Machine.NV.Front
import Asm.Nat.Enc
import Middle.ComposeK.NestFront.Test
import Middle.ComposeK.NonVacuity
import Middle.ComposeK.Word.Ops.Lower
import Middle.Inline.Hyd.EtaOption
import Middle.Inline.Hyd.ExternRule
import Middle.Inline.Hyd.Route
import Middle.Inline.Hyd.LazyArgs
import Middle.Inline.Hyd.RecBody
import Middle.Inline.Hyd.Repl
import Middle.Inline.Hyd.PrepSource
import Middle.Inline.Hyd.SourceOrder
import Middle.Inline.Big.ClassWhy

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

**Recursors.** A recursor that the front does not translate itself is the recursive function that its reduction rules say (`RecBody.lean`), in the
values that the front erases and in the main term, with the same check by the kernel.

**Uses with too few arguments.** `f a` is written `fun x => f a x` if the body of the recursive function `f` has more arguments (`etaUses`, option
`hydropus.eta`), with the same check by the kernel.

**What this says about the user's program.** A `Source` has the user's program (`user`), the new values (`new`) and the new main term
(`main`), and the command compiles `prepSrc user new main` (`Source.src`). `Prep.prep_value` is the theorem about these two programs. Its check
(`sourceEnv`) compares each new value with the old one again, so the checks by Lean's kernel in this file only choose which values are
proposed.

Nothing in this file is a theorem.
-/

open Lean Erasure

namespace RCBDriver

/-! ## The view -/

/-- The view in which only the operations of `natOps` count as `@[extern]`: every other `@[extern]` function (`Array.*`, …) is
erased through its Lean definition. The front's theorem is stated for every view (`NatProg.view`). `Int` is no exception: under `cfgK` a
match on it is a match on its two constructors.

It has no `@[implemented_by]` targets of definitions either: a definition with such a target is compiled as it is, and
`Hydropus.logicalDefs` finds these definitions for a warning. The targets are read by the fragment test only
(`Erasure.declExclusion`), which refuses a constant that has one. An `opaque` constant or an axiom with a target stays refused: Lean's logic
does not say what it computes. -/
def natExternView (v : EnvView) : EnvView :=
  { v with
    isExtern := fun n => v.isExtern n && natOpName n
    implementedBy? := fun n => match v.find? n with
      | some (.defnInfo _) => none
      | _ => v.implementedBy? n }

/-- The operation has a function on objects in the run-time system. The gate rejects a program that calls another one: the operations on
machine words (`natPrimsW`) have functions too, but on words that are not boxed, and the front gives them objects. -/
def hasCode (n : Name) : Bool := PureVeir.Proof.RcMain.natPrimsN.contains n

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
before the step and the program after it then have the same names, as `LazyArgs.lazy_text` asks. In the values of `sub` the recursors of `sub` are
their functions, or case distinctions (`RecBody.lean`). -/
partial def walk (view : EnvView) (panics : Bool) (keep : NameSet) (todo : List Name) (w : Walk := {})
    (table : Middle.Inline.Hyd.LazyArgs.Table := fun _ => none) (eager : NameSet := {}) (sub : Middle.Inline.Hyd.RecBody.Sub := {})
    (pre : Lean.Expr → Lean.Expr := id) : Walk :=
  let walk view panics keep todo w := walk view panics keep todo w table eager sub pre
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
          let v₁ := if keep.contains n then v else pre (dropTactics v)
          let v₂ := if panics && !keep.contains n then panicToDefault view.find? v₁ else v₁
          let (v', bodies) := if keep.contains n || eager.contains n then (v₂, w.bodies) else unfoldMacros table v₂ w.bodies
          let w := { w with bodies }
          let v' := if sub.values.contains n && !keep.contains n then Middle.Inline.Hyd.RecBody.replaceRecs view.find? sub.recs v' else v'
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

/-- The same view, with the declarations of `names` and their compiled bodies in a table: a view is a chain of functions, and each lookup changes the terms of the declaration again. -/
def keptView (names : List Name) (v : EnvView) : EnvView :=
  let table : Std.HashMap Name (Option ConstantInfo) := names.foldl (init := {}) fun m n =>
    let u := Compiler.mkUnsafeRecName n
    (m.insert n (v.find? n)).insert u (v.find? u)
  { v with find? := fun n => match table[n]? with
      | some r => r
      | none => v.find? n }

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

/-- The places where two terms differ, as pairs of terms closed over the binders `xs`: calls of the same function with as many arguments are compared argument by
argument, and functions with the same types body by body. A function of `table` in `a` that is unfolded in `b` gives the pair of the function and its body, and the
body with the arguments of `a` is compared with `b`. If the two terms of each pair are equal by definition, `a` and `b` are. -/
partial def diffs (table : Middle.Inline.Hyd.LazyArgs.Table) (xs : Array Lean.Expr) (a b : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  if a == b then return #[]
  let leaf : MetaM (Array (Lean.Expr × Lean.Expr)) := return #[(← Meta.mkLambdaFVars xs a, ← Meta.mkLambdaFVars xs b)]
  match a, b with
  | .mdata _ a, b | a, .mdata _ b => diffs table xs a b
  | .lam n t a i, .lam _ t' b _ =>
    if t != t' then return ← leaf
    Meta.withLocalDecl n i t fun x => diffs table (xs.push x) (a.instantiate1 x) (b.instantiate1 x)
  | .letE n t v a _, .letE _ t' v' b _ =>
    if t != t' then return ← leaf
    return (← diffs table xs v v') ++ (← Meta.withLetDecl n t v fun x => diffs table (xs.push x) (a.instantiate1 x) (b.instantiate1 x))
  | .proj _ i a, .proj _ j b => if i == j then diffs table xs a b else leaf
  | a, b =>
    let (as, bs) := (a.getAppArgs, b.getAppArgs)
    if a.isApp && a.getAppFn == b.getAppFn && as.size == bs.size then return ← (as.zip bs).flatMapM fun (a, b) => diffs table xs a b
    let .const c us := a.getAppFn | leaf
    let some d := table c | leaf
    let body := d.value.instantiateLevelParams d.levelParams us
    return #[(a.getAppFn, body)] ++ (← diffs table xs (body.beta as) b)

/-- `kernelDefEq` of the places where `v` and `v'` differ, else of the whole. The kernel alone would reduce `(f a).2` and `(f a').2` before it compares `a`
with `a'`, and a function `f` with `N` unfoldings then goes through all of them, on every path. It would also reduce the condition of an `if` before it compares
the `if` with its body in `table`, and a condition with a product by a literal then takes as many steps as the literal says. -/
def valDefEq (lps : List Name) (recs : List (Name × Lean.Expr)) (v v' : Lean.Expr) (n : Name)
    (table : Middle.Inline.Hyd.LazyArgs.Table := fun _ => none) : MetaM Bool := do
  let ds ← try diffs table #[] v v' catch _ => pure #[]
  let ds := ds.foldl (fun s d => if s.contains d then s else s.push d) #[]
  if !ds.isEmpty && (ds.size > 1 || ds[0]! != (v, v')) then
    if ← ds.allM fun (a, b) => kernelDefEq lps recs a b n then return true
  kernelDefEq lps recs v v' n

/-- The kernel accepts `v = v' := rfl`, for the value or the slot `n` of a view. `table`: the functions that may be unfolded in `v'`. -/
def checkVal (view : EnvView) (n : Name) (v' : Lean.Expr) (table : Middle.Inline.Hyd.LazyArgs.Table := fun _ => none) : MetaM Bool := do
  let some (.defnInfo d) := view.find? n | return false
  let (v, v') := (renameUnsafeRec d.value, renameUnsafeRec v')
  let used := v.getUsedConstants
  let recs := d.all.filterMap fun r =>
    let r := (Compiler.isUnsafeRecName? r).getD r
    if used.contains r then (view.find? r).map fun ci => (r, ci.type) else none
  valDefEq d.levelParams recs v v' n table

/-- The names of the front source of `e`: the closure of its constants and of `natMachineDeps` (which `CollectMHyp`
asks for), newest first, as `#fh_prog` orders them. The order is not trusted: `k1EnvCheck` checks it. -/
def srcNames (view : EnvView) (e : Lean.Expr) : List Name :=
  let roots := natMachineDeps ++ e.getUsedConstants.toList
  let ((), (_, order)) := (roots.forM (Middle.Inline.Hyd.SourceOrder.visitSrc view)).run ({}, #[])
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
  /-- The functions that are replaced since a theorem says that they are equal to another one, with this other one. -/
  replaced : List (Name × Name) := List.nil
  /-- The theorems and inductive propositions that are axioms of the program of the theorem: those of the unfoldings (`sourceOf`), and those that the
  typed environment refuses (`Statement.lean`). -/
  assumed : List Name := List.nil
  /-- The definitions in which such a function stays, with the reason, and whether the program can take more steps for it (`Repl.State.kept`). -/
  stays : List (Name × String × Bool) := List.nil
  /-- The functions that Lean's kernel does not compute and that compute by unfolding here (`Unfold.lean`). -/
  unfolded : List Name := List.nil
  /-- Why such functions stay as they are, although unfoldings are asked for. -/
  folded : Option String := none
  /-- The functions `f` that a theorem allows to replace by `g`, and that stay since the front refuses the program with `g`: `f`, `g` and the
  reason. -/
  refused : List (Name × Name × String) := List.nil
  /-- The program is compiled without its replacements, since the premises of the theorem hold only so (`Hydropus.sourceChecked`). The replacements are
  in `refused`. -/
  unreplaced : Bool := false
  /-- The axioms of the user's program that the proof of the equation uses, without those of Lean. -/
  userAxioms : List Name := List.nil
  /-- Lean's environment with the copies of the user's definitions, if functions are replaced. -/
  replEnv : Option Environment := none
  /-- The operations on machine words that the program has through their Lean definitions (`sourceW`, `Words.lean`). In `user` and `src` they have
  other names, those of `Middle.Word.swapOf words`. -/
  words : List Name := List.nil
  /-- For a program with such operations, the user's program with the user's names: `user` is `Middle.Word.renSrc (Middle.Word.swapOf words)` of it. -/
  own? : Option Middle.FrontProg.Closed.FrontSrc := none

/-- The names of the program as Lean's environment has them. -/
def Source.leanNames (s : Source) : List Name := (s.own?.getD s.src).names

/-! ## Uses of a recursive function with too few arguments (option `hydropus.eta`, on by default)

One use `f a` with fewer arguments than the body of `f` has sends all uses of `f` through its kernel value (`EqDef.unsaturated`). `etaUses` writes
`fun x => f a x` for it. A new value is taken only if Lean's kernel accepts that it is equal to the old one (`checkVal`). If the kernel refuses it, or
does not finish within the option `maxHeartbeats`, the old value stays, and `f` goes through its kernel value as without the option
(`Source.under`). The check of the theorem, `sourceEnv`, compares the values once more. -/

/-- `e` with `fun x => f a x` for each use `f a` of a function of `ar` with fewer arguments than its body has. An argument that is computed is
computed once, before the function. A use whose type does not show the arguments stays. -/
partial def etaUses (ar : NameMap Nat) (e : Lean.Expr) : MetaM Lean.Expr :=
  let head (e : Lean.Expr) : Option Nat := match e.getAppFn with
    | .const c _ => ar.find? ((Compiler.isUnsafeRecName? c).getD c)
    | _ => none
  let isValue (a : Lean.Expr) : MetaM Bool := do
    if a.isFVar || a.isConst || a.isLambda || a.isLit then return true
    let a := renameUnsafeRec a
    return (← Meta.isType a) || (← Meta.isProof a)
  let rec binds (f : Lean.Expr) (k : Nat) : List Lean.Expr → Array Lean.Expr → Array Lean.Expr → MetaM Lean.Expr
    | [], as, ys => do
      let app := mkAppN f as
      let e ← Meta.forallBoundedTelescope (← Meta.inferType (renameUnsafeRec app)) (some (k - as.size)) fun xs _ => do
        if xs.size + as.size < k then return app
        Meta.mkLambdaFVars xs (mkAppN app xs)
      Meta.mkLetFVars ys e
    | a :: l, as, ys => do
      if ← isValue a then binds f k l (as.push a) ys
      else Meta.withLetDecl `y (← Meta.inferType (renameUnsafeRec a)) a fun y => binds f k l (as.push y) (ys.push y)
  Meta.transform e (pre := fun e => do
    match head e with
    | none => return .continue
    | some k =>
      let as ← e.getAppArgs.mapM (etaUses ar)
      if as.size ≥ k then return .done (mkAppN e.getAppFn as)
      return .done (← binds e.getAppFn k as.toList #[] #[]))

/-! ## Proofs about a function in its own body -/

/-- `c` is a proof that depends on one of the functions `fs`: a theorem, or a definition of a proposition. Only a constant of the same module can, for the
others are older. -/
partial def dependsOn (fs : List Name) (c : Name) : StateT (NameMap Bool) MetaM Bool := do
  if let some b := (← get).find? c then return b
  let env ← getEnv
  unless fs.any fun f => env.getModuleIdxFor? f == env.getModuleIdxFor? c do return false
  let some ci := env.find? c | return false
  let some v := ci.value? (allowOpaque := true) | return false
  -- a constant mentions older ones only, so the search ends
  let used := ci.type.getUsedConstants ++ v.getUsedConstants
  let isProof ← match ci with
    | .thmInfo _ => pure true
    | .defnInfo _ => Meta.isProp ci.type
    | _ => pure false
  let r ← if !isProof then pure false else if used.any fs.contains then pure true else used.anyM (dependsOn fs)
  modify (·.insert c r)
  return r

/-- **The compiled body `u` of a function `f` without the constants that are proofs and depend on `f`**: each is replaced by its value, which mentions `f`
itself. Lean makes such theorems from the proofs in a recursive definition, for example that `f` at a smaller argument has a property of its type. A theorem
about `f` is newer than `f`, and the constants of a body have to be older than the function (`PreDefsB`). Proofs are erased, so the program does not
change. -/
partial def withoutOwnProofs (u : DefinitionVal) : MetaM DefinitionVal := do
  let env ← getEnv
  let fs := u.all.map fun n => (Compiler.isUnsafeRecName? n).getD n
  let (own, _) ← (u.value.getUsedConstants.filterM (dependsOn fs)).run {}
  if own.isEmpty then return u
  let toSlot (e : Lean.Expr) : Lean.Expr := e.replace fun
    | .const c us => if fs.contains c then some (.const (Compiler.mkUnsafeRecName c) us) else none
    | _ => none
  -- the values can mention further ones, which are older
  withoutOwnProofs { u with value := u.value.replace fun x => match x.getAppFn with
    | .const c us => if !own.contains c then none else match env.find? c with
      | some ci => (ci.value? (allowOpaque := true)).map fun v => toSlot ((v.instantiateLevelParams ci.levelParams us).beta x.getAppArgs)
      | none => none
    | _ => none }

/-- The bodies of the rule (`EqDef.lean`) for the names not tried yet, without the proofs that depend on their own function. -/
def extendBodies (b : Middle.FrontProg.EqDef.Bodies) (names : List Name) : MetaM (Middle.FrontProg.EqDef.Bodies × Bool) := do
  let (b', changed) ← b.extend names
  if !changed then return (b', false)
  let bodies ← b'.bodies.toList.foldlM (init := b'.bodies) fun m (n, u) => do
    if b.bodies.contains n then return m
    return m.insert n (← withoutOwnProofs u)
  return ({ b' with bodies }, true)

/-- The source for a given view. With `macros := false` the `@[macro_inline]` functions are not unfolded, for measurements. With
`repl := some (e₀, pf)` the term `e` is that of the user, `e₀`, after replacements, and `pf` proves `e₀ = e`. The theorems and inductive types
`assumed` are axioms of the program. `pre` is one more step on each value, before the panics; Lean's kernel checks its result as for the others. The
definitions that `pre` unfolds are `unfolds`: they keep their values in the user's program, for the check that the new values are equal to the old ones. -/
partial def sourceAt (e : Lean.Expr) (viewOf : EnvView → EnvView := id) (panics : Bool := true) (macros : Bool := true)
    (repl : Option (Lean.Expr × Lean.Expr) := none) (assumed : List Name := List.nil) (pre : Lean.Expr → Lean.Expr := id)
    (unfolds : Name → Bool := fun _ => false) : MetaM Source := do
  let env ← getEnv
  let e' := if panics then panicToDefault env.find? (pre e) else pre e
  let mainOk ← if e' == e then pure true else valDefEq List.nil List.nil e e' `main
  let main := if mainOk then e' else e
  let table := if macros then Middle.Inline.Hyd.LazyArgs.macroTable env else fun _ => none
  let (main', bodies) := unfoldMacros table main
  let mainLazy ← if main' == main then pure true else valDefEq List.nil List.nil main main' `main bodies.table
  let mainBefore := main
  let main := if mainLazy then main' else main
  -- the bodies of the functions for the recursors that the front does not translate itself (`RecBody.lean`)
  let addRecs (b : Middle.FrontProg.EqDef.Bodies) (rs : List RecursorVal) : MetaM (Middle.FrontProg.EqDef.Bodies × NameSet) :=
    rs.foldlM (init := (b, {})) fun (b, done) r => do
      let block := (Middle.Inline.Hyd.RecBody.blockRecs r).map Middle.Inline.Hyd.RecBody.fnName
      if b.tried.contains (Middle.Inline.Hyd.RecBody.fnName r.name) then return (b, done.insert r.name)
      try
        let slots ← Middle.Inline.Hyd.RecBody.recDefs r
        return ({ b with bodies := slots.foldl (fun m u => m.insert u.name u) b.bodies, tried := block.foldl .insert b.tried }, done.insert r.name)
      catch ex => return ({ b with missing := b.missing.push (r.name, ← ex.toMessageData.toString) }, done)
  let foreign (view : EnvView) (e : Lean.Expr) : List RecursorVal :=
    (Middle.Inline.Hyd.RecBody.recsOf view.find? e).filter fun r => !Middle.Inline.Hyd.RecBody.native view r
  let (b₀, inMain) ← addRecs {} (foreign (EnvView.ofEnvironment env) main)
  let main'' := Middle.Inline.Hyd.RecBody.replaceRecs env.find? inMain main
  let main := if ← (if main'' == main then pure true else valDefEq List.nil List.nil main main'' `main) then main'' else main
  let both : Lean.Expr := match repl with
    | some (e₀, pf) => .app (.app main mainBefore) (.app e₀ pf)
    | none => .app main mainBefore
  let roots := natMachineDeps ++ both.getUsedConstants.toList
  -- the scripts of default proofs are axioms before the walk, so the types do not lead to the declarations of `Lean.Syntax`
  let baseOf (env : Environment) (bodies : NameMap DefinitionVal) : EnvView :=
    let v := viewOf (Middle.FrontProg.EqDef.viewWith env bodies)
    Middle.Inline.Hyd.Prep.hideScripts (Middle.Inline.Hyd.Prep.hideDecls assumed v)
  -- a value that the kernel does not accept is tried again without the unfolding (`eager`), then left as it is (`keep`); `sub` has the values in
  -- which recursors become functions
  let rec go (b : Middle.FrontProg.EqDef.Bodies) (good keep eager : NameSet) (sub : Middle.Inline.Hyd.RecBody.Sub) :
      MetaM (Middle.FrontProg.EqDef.Bodies × Walk × NameSet × NameSet) := do
    let view := baseOf (← getEnv) b.bodies
    let w := walk view panics keep roots {} table eager sub pre
    let (b, changed) ← extendBodies b w.order.toList
    if changed then return ← go b good keep eager sub
    let viewW := withVals view w
    -- the values that are compiled, and with them those that only the type oracle unfolds
    let start := natMachineDeps ++ main.getUsedConstants.toList
    let compiled := Middle.Inline.Hyd.RecBody.readValues viewW start {} {}
    let new := (Middle.Inline.Hyd.RecBody.readValues viewW start {} {} (kernel := true)).toList.filterMap fun n =>
      match viewW.find? n with
      | some (.defnInfo d) =>
        if sub.values.contains n || keep.contains n then none else
        let rs := (foreign viewW d.value).filter fun r => compiled.contains n || Middle.Inline.Hyd.RecBody.fits viewW r
        if rs.isEmpty then none else some (n, rs)
      | _ => none
    if !new.isEmpty then
      let (b, done) ← addRecs b (new.flatMap (·.2))
      return ← go b (new.foldl (fun s n => s.erase n.1) good) keep eager
        { values := new.foldl (fun s n => s.insert n.1) sub.values, recs := done.toList.foldl .insert sub.recs }
    let mut good := good
    let mut (keep', eager') := (keep, eager)
    let mut bad := false
    for (n, v) in w.vals.toList do
      if good.contains n then continue
      if ← checkVal view n v w.bodies.table then good := good.insert n else
        bad := true
        if eager.contains n then keep' := keep'.insert n else eager' := eager'.insert n
    for n in circular view w do
      bad := true
      eager' := eager'.insert n
    if !bad then return (b, w, keep, eager)
    go b good keep' eager' sub
  let (b, w, keep, eager) ← go b₀ {} {} {} {}
  let env ← getEnv
  let baseOf := baseOf env
  let cfg := Middle.FrontProg.Inst.cfgK
  let names := w.order.toList
  let view := withVals (keptView names (baseOf b.bodies)) w
  let mut (w, view, main) := (w, view, main)
  if etaOn (← getOptions) then
    let ar : NameMap Nat := (Middle.FrontProg.EqDef.unsaturated view cfg names (List.cons main List.nil)).foldl (fun m f =>
      match view.find? (Compiler.mkUnsafeRecName f) with
      | some (.defnInfo u) => m.insert f (Middle.Feat.Rec.WFCheck.lamCount u.value)
      | _ => m) {}
    let try' (v : Lean.Expr) : MetaM Lean.Expr := try etaUses ar v catch _ => pure v
    for n in names.flatMap fun n => [n, Compiler.mkUnsafeRecName n] do
      if let some (.defnInfo d) := view.find? n then
        if !keep.contains n && ar.any fun f k => Middle.FrontProg.EqDef.usedUnder f k 0 (renameUnsafeRec d.value) then
          let v ← try' d.value
          if v != d.value then
            if ← checkVal view n v then w := { w with vals := w.vals.insert n v }
    let main₁ ← try' main
    if main₁ != main then
      if ← valDefEq List.nil List.nil main main₁ `main then main := main₁
    view := withVals (baseOf b.bodies) w
  let under := Middle.FrontProg.EqDef.unsaturated view cfg names (List.cons main List.nil)
  let bodies := under.foldl (fun m f => m.erase (Compiler.mkUnsafeRecName f)) b.bodies
  let user := keptView names (baseOf bodies)
  view := withVals user w
  let source := Middle.Inline.Hyd.Prep.userOf (viewOf (Middle.FrontProg.EqDef.viewWith env bodies)) view (srcNames (withBefore view w) both)
    (fun n => isPanicFn user.find? panicChain n || unfolds n) srcNames e main repl assumed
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

/-- The stages of `compileK4E 3` after the front, on a λ□ program: `etaOps`, then `tailK4 3`, with the optional λ□ passes `box`
(without it none). -/
def tailChecked (L : Pipeline.Spec.LProg) (box : Middle.Red.BoxOpts := .off) : Option (Array (Lean.Compiler.LCNF.Decl .impure)) :=
  match (Middle.ComposeK.tailK4 3 box).compile (Middle.EtaOps.etaOps L) with
  | .ok ds => some ds
  | .error _ => none

open PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink in
/-- The compiled program calls only functions that it has or that the run-time system has. -/
def callsOnlyCode (L : Pipeline.Spec.LProg) : Bool :=
  match tailChecked L with
  | none => false
  | some ds =>
    let S := Middle.RouteRR.RcR.srcDs (({} : Middle.Inline.Hyd.Route).ds ds)
    (bsOf (reachD LcnfProof.PassB.mainName S) S).all hasCode

/-- **Why the gate refuses a λpure program**, for a message; empty if the gate accepts it. The reasons are the conditions of the class of
`Middle/Inline/Big/Class.lean` that the program does not meet: for a program of the class the counts and the emitted functions pass their checks by proof
(`classWhy_of_gate`). The last line is for the checks of the tagged words and the direct calls of the module without own number functions. -/
def gateWhy (r : Middle.Inline.Hyd.Route) (ds : Array (Lean.Compiler.LCNF.Decl .impure)) : List String :=
  let ds' := r.ds ds
  if r.gateP ds' then List.nil else
  match Middle.Inline.Big.classWhy r.natTag ds' with
  | .nil => List.cons "the emitted functions do not pass their check (`tagOutB`, `dirOutB`)" List.nil
  | l => l

/-- The functions without a body in the program that the run-time system does not have either. -/
def missing (lenv : GlobalDeclarations) : List Kername :=
  let ops : Std.HashSet Kername := PureVeir.Proof.RcMain.natPrimsN.foldl (fun s n => s.insert (toKername n)) {}
  lenv.filterMap fun (k, d) => match d with
    | .constantDecl ⟨none⟩ => if ops.contains k then none else some k
    | _ => none

/-- **The source of the theorem for a closed term.** `viewOf` says what is external; `panics := false` leaves the panics, and a program
that mentions one is then refused. An operation without a function in the run-time system has its Lean definition if the compiled program
calls such an operation.

With `repls` the functions that a theorem allows to replace are replaced (`Repl.lean`). If the front does not accept the program with the
replacements, those stay whose target `g` it does not accept (`Source.refused`), and if that is not enough, all. The proofs stay in the source; which of
them the typed environment refuses is the matter of `Statement.lean`.

With `unfold := N`, `N > 0`, a function that Lean's kernel does not compute is replaced by `N` unfoldings of its body (`Unfold.lean`), with a proof of the
same kind as for the replacements. Its theorem `@f = F f` is always an axiom of the program. If this fails at one such function, or the front refuses the
new program, or uses such a function with too few arguments, then all of them stay (`Source.folded`).

`adapt` may put another source in the place of one that the front accepts. It gets the arguments `e`, `repl` and `assumed` of `sourceAt`
(`wordStep`, `Words.lean`). `pre` is one more step on each value (`sourceAt`), and the functions `stay` are not replaced.
`uniform` is that of `Repl.Ctx`. -/
def sourceOf (e : Lean.Expr) (viewOf : EnvView → EnvView := id) (panics : Bool := true) (macros : Bool := true) (repls : Bool := false)
    (adapt : Lean.Expr → Option (Lean.Expr × Lean.Expr) → List Name → Source → MetaM Source := fun _ _ _ s => pure s)
    (unfold : Nat := 0) (pre : Lean.Expr → Lean.Expr := id) (stay : Name → Bool := fun _ => false)
    (unfolds : Name → Bool := fun _ => false) (uniform : Bool := false) : MetaM Source := do
  -- the source, and why the front refuses it, if it does
  let plain (e : Lean.Expr) (repl : Option (Lean.Expr × Lean.Expr)) (assumed : List Name := List.nil) : MetaM (Source × Option String) := do
    let s ← sourceAt e viewOf panics macros repl assumed pre unfolds
    match EraseProof.Machine.NV.frontMDOf s.src.view s.src.cfg s.src.e with
    | .error err => return (s, some err.describe)
    | .ok (lenv, t) =>
      let ops : Std.HashSet Kername := AsmNat.natOps.foldl (fun s op => s.insert (toKername op.name)) {}
      let s ← if !(missing (tidy lenv t)).any ops.contains || callsOnlyCode (lenv, t) then pure s
        else sourceAt e (withBodies viewOf) panics macros repl assumed pre unfolds
      return (← adapt e repl assumed s, none)
  if !repls && unfold == 0 then return (← plain e none).1
  let env ← getEnv
  let clean (x : Lean.Expr) : Lean.Expr :=
    let x := pre (dropTactics x)
    if panics then panicToDefault env.find? x else x
  let isExtern (n : Name) : Bool := (viewOf (EnvView.ofEnvironment env)).isExtern n || stay n
  -- the copies are declarations of the source; the environment of the user does not get them
  -- the source with the replacements; none without a replacement; or the replacements that the front refuses, with the reason
  let attempt (skip : NameSet) (unfold : Nat := 0) :
      MetaM (Except (List (Name × Name) × String) (Option Source × List (Name × String × Bool))) := withoutModifyingEnv do
    try
      let (r?, kept) ← Middle.Inline.Hyd.Repl.replace e isExtern clean skip repls unfold uniform
      let some r := r? | return .ok (none, kept)
      if let .error _ := Kernel.check (← getEnv) {} r.proof then return .error (r.replaced, "Lean's kernel does not accept the proof of the equation")
      let assumed := (r.unfolds ++ r.huge).eraseDups
      let mut used : NameSet := {}
      for n in r.proof.getUsedConstants do
        for a in ← collectAxioms n do used := used.insert a
      let userAxioms := used.toList.filter (!Middle.Inline.Hyd.Repl.standardAxioms.contains ·)
      match ← plain r.new (some (r.user, r.proof)) (``funext :: assumed) with
      | (s, none) =>
        let new (f : Name) : Name := f.str "_hydropus_new"
        if let some f := r.unfolded.find? fun f => s.under.contains (new f) then
          return .error (r.replaced, s!"the program uses `{f}` with too few arguments")
        return .ok (some { s with
          replaced := r.replaced, stays := r.kept, assumed, userAxioms, replEnv := ← getEnv, unfolded := r.unfolded }, kept)
      | (_, some why) => return .error (r.replaced, why)
    catch ex => return .error (List.nil, ← ex.toMessageData.toString)
  let mut folded : Option String := none
  -- the functions without a value that the program reaches, also through the target of a replacement
  let hot := if unfold == 0 then {} else Middle.Inline.Hyd.Repl.hotNames env isExtern {} clean (clean e).getUsedConstants.toList repls true
  if hot.any (Unfold.unfoldable env ·) then
    match ← attempt {} unfold with
    | .ok (some s, kept) =>
      if !s.unfolded.isEmpty then return s
      folded := (kept.map fun (f, w, _) => s!"`{f}`: {w}").head?
    | .ok (none, kept) => folded := (kept.map fun (f, w, _) => s!"`{f}`: {w}").head?
    | .error (rs, w) =>
      -- the front of the theorem refuses the program with and without the steps, and the eraser translates it
      let s := (← plain e none).1
      if Middle.NestFront.refusedLoose s.src then return { s with refused := rs.map fun (f, g) => (f, g, w), folded := some w }
      folded := some w
  if !repls then return { (← plain e none).1 with folded }
  match ← attempt {} with
  | .ok (some s, _) => return { s with folded }
  | .ok (none, kept) => return { (← plain e none).1 with stays := kept, folded }
  | .error (rs, why) =>
    let s := (← plain e none).1
    if Middle.NestFront.refusedLoose s.src then return { s with refused := rs.map fun (f, g) => (f, g, why), folded }
    -- the targets that the front does not accept by themselves
    let mut bad : List (Name × Name × String) := List.nil
    for (f, g) in rs do
      let some c := env.find? g | continue
      if let (_, some w) ← plain (.const g (c.levelParams.map .param)) none then bad := (f, g, w) :: bad
    unless bad.isEmpty do
      if let .ok (s?, kept) ← attempt (bad.foldl (fun s b => s.insert b.1) {}) then
        let s ← match s? with
          | some s => pure s
          | none => pure { (← plain e none).1 with stays := kept }
        return { s with refused := bad, folded }
    return { s with refused := rs.map fun (f, g) => (f, g, why), folded }

/-! ## The front from the compiler's output -/

/-- The kernel term of `n` reaches an external function of Lean that is no operation on numbers and that `ExternRule` does not compile, without passing through another function
of the program `names`. Such a term is not tried. -/
def hopeless (env : Environment) (viewOf : EnvView → EnvView) (names : List Name) (n : Name) : Bool :=
  let v := viewOf (EnvView.ofEnvironment env)
  let stop : NameSet := names.foldl (fun s m => if m == n then s else s.insert m) {}
  let v := { v with find? := fun m => if stop.contains m then none else v.find? m }
  let logical := ExternRule.logical env
  (walk v true {} (List.cons n List.nil)).order.any fun f => isExtern env f && !natOpName f && !logical f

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
  let logical := ExternRule.logical (← getEnv)
  let fetch := ExternRule.fetch logical
  let cfg := Middle.FrontProg.Inst.cfgK
  let graph ← FromLCNF.gatherGraphBy fetch true n cfg.intCtors
  ExternRule.checkCircular logical (FromLCNF.components graph n)
  let .untyped lenv (some t) ← FromLCNF.eraseDeclBy fetch logical n .base cfg | throwError "front (LCNF): no main term"
  if (missing (tidy lenv t)).isEmpty then return (lenv, t, [], [])
  -- in this output a word is its number, so the operations on words are their expressions over `Nat`
  let lenvW := tidy (Middle.Word.lowerWords Middle.Word.wTable (tidy lenv t)) t
  if (missing lenvW).isEmpty then return (lenvW, t, [], [])
  undo viewOf panics (graph.toList.map (·.1)) lenv t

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
