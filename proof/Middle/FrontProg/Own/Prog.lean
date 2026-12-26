import Middle.FrontProg.EqDef

/-!
# The η step: copies of a program for the front, with a proved equation

The source semantics of the end theorems continues a call of a recursive function with its compiled body only
at all its arguments (`SrcEval.deltaRec`), so a program with `++` has no value there: the instance
`List.instAppend` is `⟨List.append⟩`. The η step is general: it works on every definition of the closure of a
program, instances included, and on every function with a body by the rule of `EqDef.lean`.

* `etaProg f` (the command `#own_prog f`; `#k16 f N` runs it by itself) defines `f_own`, in which every use of
  a function with a body at too few arguments is η-expanded, and proves `f_own_eq : @f = @f_own`.
* A definition between `f` and a changed use gets a copy too. The copy `g'` of a recursive definition `g` gets
  the theorem `g'.eq_def`, the statement of `g.eq_def` carried along the equations of the copies, so that the
  rule of `EqDef.lean` gives `g'` its body as it gives one to `g`.
* `#own_prog_tr f` defines `f_tr` with `f_tr_eq : @f = @f_tr`, in which also the functions with a `@[csimp]`
  theorem whose target does not go through `Array` (`trTarget?`) are replaced by that target (`List.map` by
  `List.mapTR`, …), as Lean's compiler does. These versions are loops. They use a constant stack only where the
  emitter makes a jump of a self call whose result goes through a join point (`PureVeir.Compiler.loopMod`),
  which the compiler of the end theorems does not; without it the bodies of the rule are faster
  (`Measure.lean`).

The equations are checked by Lean's kernel: η is a definitional equality, and the `@[csimp]` theorems enter by
congruence. An end theorem at `f_own n` with the value `v` is then a statement about `f n`. Nothing is trusted:
a copy that does not type check is not made, and its callers keep the original.

Counterpart: none.
-/

open Lean Meta Elab Command

namespace Middle.FrontProg.Own

/-- The replacement of a constant with the level parameters `lps`: the new term, and the proof that the
constant equals it. -/
structure Repl where
  lps : List Name
  new : Lean.Expr
  thm : Lean.Expr

structure OwnState where
  done : NameMap (Option Repl) := {}
  /-- The number of arguments of the body of a constant, if the rule gives it one. -/
  arity : NameMap (Option Nat) := {}
  copies : Array Name := #[]
  kept : Array Name := #[]
  /-- The copies of recursive definitions without a theorem `eq_def`: they go through their kernel value. -/
  noEq : Array Name := #[]
  /-- The members of mutual blocks in the closure: the step does not copy them. -/
  inMutual : Array Name := #[]

abbrev OwnM := StateRefT OwnState MetaM

/-- The constants that the value of `c`, and the values of the definitions it names, name. -/
partial def reach (env : Environment) (c : Name) (seen : NameSet := {}) : NameSet :=
  if seen.contains c then seen else
  let seen := seen.insert c
  match env.find? c with
  | some (.defnInfo d) => d.value.getUsedConstants.foldl (fun s n => reach env n s) seen
  | _ => seen

/-- The target `g` of the `@[csimp]` theorem `f = g` of a recursive definition `c` (in Lean's records), if the
definitions that `g` reaches do not name `Array`: such a target is a loop over lists. The targets of the
others (`List.foldrTR`, `List.takeTR`, …) go through `Array`. A recursor with a `@[csimp]` theorem (`Nat.rec`)
is no recursive definition and stays. -/
def trTarget? (c : Name) : MetaM (Option Repl) := do
  let env ← getEnv
  unless EqDef.recorded env c do return none
  let some e := (Compiler.CSimp.ext.getState env).map.find? c | return none
  let t ← getConstInfo e.thmName
  let some (_, .const _ us, .const g vs) := t.type.eq? | return none
  let lps := us.filterMap fun | .param n => some n | _ => none
  unless lps.length == us.length do return none
  if (reach env g).contains ``Array then return none
  return some ⟨lps, .const g vs, .const e.thmName (t.levelParams.map .param)⟩

/-- The number of arguments that the compiled body of `c` takes, if `c` is erased through one (the rule of
`EqDef.lean`; an `@[extern]` function is an axiom of the configuration). -/
def bodyArity? (c : Name) : OwnM (Option Nat) := do
  if let some r := (← get).arity.find? c then return r
  let r ← if isExtern (← getEnv) c then pure none else
    match ← EqDef.ruleBody c with
    | .body u => pure (some (Feat.Rec.WFCheck.lamCount u.value))
    | _ => pure none
  modify fun s => { s with arity := s.arity.insert c r }
  return r

/-- `e` with every use of a function with a body at too few arguments η-expanded. Types are left alone. -/
partial def etaUnder (e : Lean.Expr) : OwnM Lean.Expr := do
  match e with
  | .lam n t b bi => withLocalDecl n bi t fun x => do
      mkLambdaFVars #[x] (← etaUnder (b.instantiate1 x))
  | .letE n t v b nd => do
      let v' ← etaUnder v
      withLetDecl n t v' fun x => do
        let b' ← etaUnder (b.instantiate1 x)
        return .letE n t v' (b'.abstract #[x]) nd
  | .mdata d x => return .mdata d (← etaUnder x)
  | .proj S i x => return .proj S i (← etaUnder x)
  | .app .. | .const .. =>
      let f := e.getAppFn
      let args ← e.getAppArgs.mapM etaUnder
      let f' ← if f.isConst then pure f else etaUnder f
      let e' := mkAppN f' args
      match f' with
      | .const c _ => match ← bodyArity? c with
        | some k =>
          if args.size < k then
            forallBoundedTelescope (← inferType e') (some (k - args.size)) fun xs _ =>
              mkLambdaFVars xs (mkAppN e' xs)
          else return e'
        | none => return e'
      | _ => return e'
  | e => return e

/-- The constants of `e` with their levels, without repetition. -/
def constsOf (e : Lean.Expr) : MetaM (Array (Name × List Level)) := do
  let r ← IO.mkRef #[]
  e.forEach fun
    | .const c us => r.modify fun a => if a.contains (c, us) then a else a.push (c, us)
    | _ => pure ()
  r.get

/-- Replace the constant `c.{us}` by `new`. -/
def replConst (c : Name) (us : List Level) (new e : Lean.Expr) : Lean.Expr :=
  e.replace fun
    | .const c' us' => if c' == c && us' == us then some new else none
    | _ => none

/-- A replacement at given levels: the constant, the levels, the new term, the proof of the equation. -/
abbrev ReplAt := Name × List Level × Lean.Expr × Lean.Expr

/-- The replacements of the constants of `e`, at their levels. -/
def useRepls (repl : Name → OwnM (Option Repl)) (e : Lean.Expr) : OwnM (Array ReplAt) := do
  let mut out := #[]
  for (c, us) in ← constsOf e do
    if let some r ← repl c then
      out := out.push (c, us, r.new.instantiateLevelParams r.lps us, r.thm.instantiateLevelParams r.lps us)
  return out

def applyRepls (rs : Array ReplAt) (e : Lean.Expr) : Lean.Expr :=
  rs.foldl (fun e (c, us, new, _) => replConst c us new e) e

/-- Carry `pf : cur` along the equations of `rs`, one replaced constant after the other: the statement with
the constants replaced, and its proof. -/
def transport (rs : Array ReplAt) (cur pf : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let mut cur := cur
  let mut pf := pf
  for (n, us, new, thm) in rs do
    let ty ← inferType (.const n us)
    let step ← withLocalDeclD `x ty fun x => do
      mkCongrArg (← mkLambdaFVars #[x] (replConst n us x cur)) thm
    pf ← mkEqMP step pf
    cur := replConst n us new cur
  return (cur, pf)

/-- The theorem `c'.eq_def` of the copy `c'` of a recursive definition `c`: the statement of `c.eq_def`, with
the uses at too few arguments η-expanded (a definitional equality) and the constants replaced by their copies
(by their equations; `self` is the equation `c = c'`). -/
def copyEqDef (repl : Name → OwnM (Option Repl)) (c c' : Name) (d : DefinitionVal) (self : ReplAt) :
    OwnM Unit := do
  let some eq ← EqDef.eqDefName? c | throwError "no equation"
  let t ← getConstInfo eq
  unless t.levelParams.length == d.levelParams.length do throwError "other universe parameters"
  let lvls := d.levelParams.map Level.param
  let stmt ← forallTelescope (t.type.instantiateLevelParams t.levelParams lvls) fun xs b => do
    let some (_, lhs, rhs) := b.eq? | throwError "another form"
    mkForallFVars xs (← mkEq lhs (← etaUnder rhs))
  let rs := (← useRepls repl stmt).filter (·.1 != c)
  let (stmt', pf) ← transport (rs.push self) stmt (← mkExpectedTypeHint (.const eq lvls) stmt)
  addDecl <| .thmDecl { name := .str c' "eq_def", levelParams := d.levelParams, type := stmt',
                        value := ← instantiateMVars pf }

/-- The replacement of `c` in the copy of the program `root` with the suffix `sfx`: by a `@[csimp]` theorem
(if `tr`), or by a copy of `c` when its value has a changed use. -/
partial def replOf (tr : Bool) (sfx : String) (root : Name) (c : Name) : OwnM (Option Repl) := do
  if let some r := (← get).done.find? c then return r
  -- a constant met again below itself is kept
  modify fun s => { s with done := s.done.insert c none }
  let r ← go
  modify fun s => { s with done := s.done.insert c r }
  return r
where
  go : OwnM (Option Repl) := do
    if tr then if let some r ← trTarget? c then return some r
    let env ← getEnv
    let some (.defnInfo d) := env.find? c | return none
    unless d.safety matches .safe do return none
    unless d.all == [c] do
      -- a member of a mutual block is not copied (its block would need one copy); it keeps its uses
      modify fun s => { s with inMutual := s.inMutual.push c }
      return none
    if isExtern env c || isCasesOnRecursor env c || isNoConfusion env c then return none
    -- the value of `c`, equal to `value` by η
    let value ← etaUnder d.value
    let rs ← useRepls (replOf tr sfx root) value
    -- the body of a recursive definition may have a changed use that its kernel value does not show
    let bodyChanges ← match ← EqDef.ruleBody c with
      | .body u =>
        let b := Erasure.renameUnsafeRec u.value
        let b' ← etaUnder b
        pure (b' != b || !(← useRepls (replOf tr sfx root) b).isEmpty)
      | _ => pure false
    if rs.isEmpty && value == d.value && !bodyChanges then return none
    let saved ← getEnv
    let c' := if c == root then root.appendAfter sfx else root.appendAfter sfx ++ c
    let lvls := d.levelParams.map Level.param
    try
      -- the copy
      addDecl <| .defnDecl { d with name := c', value := applyRepls rs value, all := [c'] }
      modifyEnv (EqDef.etaCopyExt.tag · c')
      -- Lean's own code, so that a definition can call the copy; the front does not use it
      try compileDecls #[c'] (logErrors := false) catch _ => pure ()
      -- the equation, one replaced constant after the other
      let mut cur := value
      let mut pf ← mkEqRefl (.const c lvls)
      for (n, us, new, thm) in rs do
        let ty ← inferType (.const n us)
        let step ← withLocalDeclD `x ty fun x => do
          mkCongrArg (← mkLambdaFVars #[x] (replConst n us x cur)) thm
        pf ← mkEqTrans pf step
        cur := replConst n us new cur
      let thm := c'.appendAfter "_eq"
      addDecl <| .thmDecl { name := thm, levelParams := d.levelParams, value := ← instantiateMVars pf,
                            type := ← mkEq (.const c lvls) (.const c' lvls) }
      modify fun s => { s with copies := s.copies.push c }
      -- the equation `eq_def` of the copy of a recursive definition
      if EqDef.recorded env c || EqDef.etaCopyExt.isTagged env c then
        let saved' ← getEnv
        try copyEqDef (replOf tr sfx root) c c' d (c, lvls, .const c' lvls, .const thm lvls)
        catch _ =>
          setEnv saved'
          modify fun s => { s with noEq := s.noEq.push c }
      return some ⟨d.levelParams, .const c' lvls, .const thm lvls⟩
    catch _ =>
      setEnv saved
      modify fun s => { s with kept := s.kept.push c }
      return none

/-- The η step on the program `n` (with the `@[csimp]` loops if `tr`): the name of the copy, if a definition
of the program changes. -/
def etaProg (tr : Bool) (sfx : String) (n : Name) : MetaM (Option Name × OwnState) := do
  -- the kernel checks each copy and each equation at once, so that a failure is caught and the copy is not made
  let (r, s) ← withOptions (Elab.async.set · false) <| (replOf tr sfx n n).run {}
  return (r.map fun _ => n.appendAfter sfx, s)

def OwnState.message (s : OwnState) : MessageData :=
  m!"copies of {s.copies}" ++
    (if s.kept.isEmpty then m!"" else m!"; kept, as the copy does not type check: {s.kept}") ++
    (if s.inMutual.isEmpty then m!"" else m!"; members of mutual blocks, not copied: {s.inMutual}") ++
    (if s.noEq.isEmpty then m!"" else m!"; copies without an equation `eq_def`, compiled through their kernel value: {s.noEq}")

def ownProg (tr : Bool) (sfx : String) (f : Lean.Ident) : CommandElabM Unit := liftTermElabM do
  let n ← realizeGlobalConstNoOverload f
  let (r, s) ← etaProg tr sfx n
  match r with
  | some _ => logInfo s.message
  | none => throwErrorAt f "nothing changes in {n}; kept: {s.kept}"

/-- `#own_prog f`: the program `f_own` and the theorem `f_own_eq`. -/
elab "#own_prog " f:ident : command => ownProg false "_own" f

/-- `#own_prog_tr f`: the program `f_tr` and the theorem `f_tr_eq`. -/
elab "#own_prog_tr " f:ident : command => ownProg true "_tr" f

/-! ## Test -/

namespace ProgTest

def sum : List Nat → Nat
  | List.nil => 0
  | x :: xs => x + sum xs

/-- A user's recursive function that calls `append` in its recursion. -/
def rev : List Nat → List Nat
  | List.nil => List.nil
  | x :: xs => rev xs ++ [x]

def prog (n : Nat) : Nat :=
  sum (rev ((List.replicate n 1).map (fun x => x + n)) ++ (List.replicate n 2).filter (fun x => x == n))

#own_prog prog
#own_prog_tr prog

example : prog = prog_own := prog_own_eq
example : prog = prog_tr := prog_tr_eq

/-- info: 'Middle.FrontProg.Own.ProgTest.prog_own_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms prog_own_eq

/-- info: 'Middle.FrontProg.Own.ProgTest.prog_tr_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms prog_tr_eq

-- the copy of the user's recursive function has its equation, and the rule gives it a body
#check (prog_own.Middle.FrontProg.Own.ProgTest.rev.eq_def)
#eq_def_body prog_own.Middle.FrontProg.Own.ProgTest.rev

end ProgTest

end Middle.FrontProg.Own
