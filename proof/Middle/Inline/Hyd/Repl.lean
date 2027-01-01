import LeanToLambdaBox.FromLCNF
import Middle.Inline.Hyd.LazyArgs
import Middle.Inline.Hyd.AddChecked
import Middle.FrontProg.EqDef
import Middle.Inline.Hyd.Unfold

/-!
# The generator of the proof for replacements

Lean's compiler uses `g` for `f` where a theorem `@f = @g` has the attribute `@[csimp]`, or where `f` has the attribute
`@[implemented_by g]`. For the second a user states the theorem and gives it the attribute `@[hydropus_impl]` (`Hydropus/Impl.lean`), which adds
the theorem `f._hydropus_eq : @f = @g`. This file makes the program with `g` and proves that it is equal to the user's.

`replace e` gives, for a closed term `e` that reaches such an `f`, a term `e'` and a proof of `e = e'`:

* A definition `d` between `e` and `f` gets a copy `d._repl`, with `g` for `f` and the copies of the definitions that it calls, and a theorem
  `d._repl_eq : @d = @d._repl`. The proof replaces one constant after the other: it carries `@d = v[f]`, for the value `v` of `d`, along the
  equation `f = g` to `@d = v[g]`. This equation is between closed constants, so a use below a binder needs nothing else, and a recursive `d`
  needs no induction.
* The compiled body of a recursive definition is the right side of `d.eq_def` (`FrontProg/EqDef.lean`). The copy gets the theorem `eq_def`, which
  is the one of `d`, carried along the same equations. The definitions of a mutual block are copied together.
* Only uses that are evaluated change: a use in a type, in a proof, or in the message of a panic stays. A proof beside a use, as in
  `⟨f n, h⟩ : { m // 0 < m }`, is carried along the equation too (`carry`). If the value with `g` for `f` has no type even so, `f` stays in this
  definition.
* **A function that Lean's kernel does not compute** (`Unfold.lean`) is replaced in the same way, by the function of `N` unfoldings of its body (`unfoldOf`).
  Its body has the other replacements first, so `@[csimp]` comes before the unfoldings, and one proof carries both.

Lean's kernel checks each copy and each theorem here. The theorem of the compiler does not rely on that: the typed environment checks them again
(`Prep.replCheckD`).

Nothing in this file is a theorem.
-/

open Lean Meta Erasure

namespace Middle.Inline.Hyd.Repl

open Middle.FrontProg

/-- The name of the theorem `@f = @g` that the attribute `@[hydropus_impl]` adds. -/
def implEqName (f : Name) : Name := .str f "_hydropus_eq"

/-- The axioms that the proof of an equation may use. A theorem that depends on another one, such as `sorryAx`, is not taken. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Lean's kernel accepts the declarations of the current file that the theorem `thm` uses, and `thm`. With the option `debug.skipKernelTC` a file
can have a theorem that the kernel has not seen. Imported modules are trusted, as Lean does. -/
partial def kernelAccepts (thm : Name) : MetaM Bool := do
  let env ← getEnv
  let rec visit (seen : NameSet) (n : Name) : NameSet :=
    if seen.contains n || (env.getModuleIdxFor? n).isSome then seen else
    match env.find? n with
    | some ci => (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).foldl visit (seen.insert n)
    | none => seen
  (visit {} thm).toList.allM fun n => do
    let some ci := env.find? n | return false
    let some v := ci.value? (allowOpaque := true) | return true
    let ok (r : Except Kernel.Exception Bool) : Bool := r matches .ok true
    let typed : Bool := match Kernel.check env {} v with
      | .ok t => ok (Kernel.isDefEq env {} t ci.type)
      | .error _ => false
    return typed || ci.isUnsafe || ci.isPartial

/-- What stands for a constant with the level parameters `lps`: the new term, and the proof that the constant is equal to it. -/
structure Repl where
  lps : List Name
  new : Lean.Expr
  thm : Lean.Expr

/-- The settings of a run. -/
structure Ctx where
  /-- The constant is an operation of the run-time system. -/
  isExtern : Name → Bool
  /-- `e` without panics, if they are `default`. -/
  clean : Lean.Expr → Lean.Expr
  /-- The definitions that reach a function with a replacement. -/
  hot : NameSet
  /-- The functions that are not replaced although there is an equation. -/
  skip : NameSet := {}
  /-- The theorems `@f = @g` of the user are used. -/
  equations : Bool := true
  /-- The number of unfoldings for a function that Lean's kernel does not compute; 0 for none. -/
  unfold : Nat := 0
  /-- If a type or a proof depends on the use of a constant, then all its uses are replaced, those in types and proofs too. Else the constant stays there. -/
  uniform : Bool := false

structure State where
  /-- The functions that compute by unfolding. -/
  unfolded : Array Name := #[]
  /-- Their theorems `@f = F f`. -/
  unfolds : Array Name := #[]
  done : NameMap (Option Repl) := {}
  /-- The functions that are replaced, with the function that replaces them. -/
  replaced : Array (Name × Name) := #[]
  /-- The theorems `@f = @g` of these replacements. -/
  theorems : Array Name := #[]
  /-- The theorems `@d = @d._repl` of the copies. -/
  copies : Array Name := #[]
  /-- Those of them for a definition with a literal above `hugeLit`. -/
  huge : Array Name := #[]
  /-- The definitions in which a use stays, with the reason, and whether the program can take more steps for it (`costs`). -/
  kept : Array (Name × String × Bool) := #[]

abbrev M := ReaderT Ctx (StateRefT State MetaM)

/-! ## The equations -/

/-- The constants that the value of `c`, and the values of the definitions it names, name; not through an operation of the run-time system. The
values are read after `clean`. -/
partial def reach (env : Environment) (isExtern : Name → Bool) (c : Name) (seen : NameSet := {}) (clean : Lean.Expr → Lean.Expr := id) :
    NameSet :=
  if seen.contains c then seen else
  let seen := seen.insert c
  if isExtern c then seen else
  match env.find? c with
  | some (.defnInfo d) => (clean d.value).getUsedConstants.foldl (fun s n => reach env isExtern n s clean) seen
  | _ => seen

/-- A `@[csimp]` replacement of `f` by `g` makes a program faster: `f` goes through a recursive function, and `g` does not go through a function
that Lean implements in C and the run-time system does not have, such as those of `Array`, unless `f` does. Hydropus compiles the Lean definition of
such a function, and that of `Array` copies a list at each step. -/
def gains (env : Environment) (isExtern : Name → Bool) (f g : Name) : Bool :=
  let rf := (reach env isExtern f).toList
  let bad (l : List Name) : Bool := l.any fun n => Lean.isExtern env n && !isExtern n
  rf.any (fun n => !isExtern n && EqDef.recorded env n) && (bad rf || !bad (reach env isExtern g).toList)

/-- The theorem `@f = @g` with the attribute `@[hydropus_impl]` or `@[csimp]`. A `@[csimp]` target that is `@[macro_inline]` is not taken: it is
unfolded in `f`, which needs no proof (`LazyArgs.lean`). Neither is one that does not make the program faster (`gains`). -/
def equationOf (env : Environment) (isExtern : Name → Bool) (skip : NameSet) (f : Name) : Option (Name × Repl) := do
  guard (!skip.contains f)
  let some (.defnInfo _) := env.find? f | none
  let (thm, impl) ← if env.contains (implEqName f) then some (implEqName f, true) else
    ((Compiler.CSimp.ext.getState env).map.find? f).map fun e => (e.thmName, false)
  let some (.thmInfo t) := env.find? thm | none
  let some (_, .const f' us, .const g vs) := t.type.eq? | none
  guard (f' == f && f != g)
  let some (.defnInfo _) := env.find? g | none
  let lps := us.filterMap fun | .param n => some n | _ => none
  guard (lps.length == us.length && t.levelParams.all lps.contains)
  unless impl do
    guard (!Compiler.hasMacroInlineAttribute env g && !Compiler.hasMacroInlineAttribute env f)
    guard (gains env isExtern f g)
  return (g, ⟨lps, .const g vs, .const thm (t.levelParams.map .param)⟩)

/-- The target of the `@[csimp]` theorem of `f` that `equationOf` does not take, with the reason. -/
def notTaken (env : Environment) (isExtern : Name → Bool) (f : Name) : Option (Name × String) := do
  if env.contains (implEqName f) then none
  let e ← (Compiler.CSimp.ext.getState env).map.find? f
  let g := e.toDeclName
  if (equationOf env isExtern {} f).isSome then none
  if Compiler.hasMacroInlineAttribute env g || Compiler.hasMacroInlineAttribute env f then none
  let rf := (reach env isExtern f).toList
  let bad (l : List Name) : Option Name := l.find? fun n => Lean.isExtern env n && !isExtern n
  return (g, match bad (reach env isExtern g).toList, bad rf with
    | some a, none => s!"it uses `{a}`, which Lean implements in C and Hydropus compiles from its definition"
    | _, _ => if rf.any (fun n => !isExtern n && EqDef.recorded env n) then "the theorem has another form" else s!"`{f}` is not recursive")

/-- **The value of `f` goes through a recursion**: a recursive function, or the recursor of a recursive type. A `match` does not count. An operation of
the run-time system on the way does not count either, but `f` itself is looked at by its definition: that of `Nat.log2` is such a recursor. -/
partial def recurses (env : Environment) (isExtern : Name → Bool) (f : Name) : Bool := go {} (List.cons f List.nil)
where
  go (seen : NameSet) : List Name → Bool
    | [] => false
    | c :: l =>
      if seen.contains c || isCasesOnRecursor env c || (c != f && isExtern c) then go seen l else
      if EqDef.recorded env c then true else
      let seen := seen.insert c
      match env.find? c with
      | some (.defnInfo d) => go seen (d.value.getUsedConstants.toList ++ l)
      | some (.recInfo r) => (env.find? r.getMajorInduct matches some (.inductInfo { isRec := true, .. })) || go seen l
      | _ => go seen l

/-- If the constants `cs` keep their definitions, then the program can take more steps: they reach a function with an equation, and it `recurses`. -/
def costs (cs : List Name) : M Bool := do
  let { isExtern, skip, equations, .. } ← read
  let env ← getEnv
  return equations && cs.any fun c => (reach env isExtern c).toList.any fun f => (equationOf env isExtern skip f).isSome && recurses env isExtern f

/-- The definitions that `roots` reach and that reach a function with an equation (if `equations`), or one that Lean's kernel does not compute (if
`unfold`). -/
def hotNames (env : Environment) (isExtern : Name → Bool) (skip : NameSet) (clean : Lean.Expr → Lean.Expr) (roots : List Name)
    (equations : Bool := true) (unfold : Bool := false) : NameSet := Id.run do
  let mut next : NameMap (Array Name) := {}
  let mut order : Array Name := #[]
  let mut todo := roots
  let mut hot : NameSet := {}
  while true do
    let c :: rest := todo | break
    todo := rest
    if next.contains c then continue
    let some (.defnInfo d) := env.find? c | next := next.insert c #[]; continue
    if isExtern c then next := next.insert c #[]; continue
    let mut cs := (clean d.value).getUsedConstants
    if let some (g, _) := if equations then equationOf env isExtern skip c else none then
      hot := hot.insert c
      cs := cs.push g
    else if unfold && RCBDriver.Unfold.unfoldable env c then hot := hot.insert c
    next := next.insert c cs
    order := order.push c
    todo := cs.toList ++ todo
  let mut again := !hot.isEmpty
  while again do
    again := false
    for c in order.reverse do
      if !hot.contains c && ((next.find? c).getD #[]).any hot.contains then
        hot := hot.insert c
        again := true
  return hot

/-! ## The uses that are evaluated -/

/-- `e` is a type or a proof. -/
def erased (e : Lean.Expr) : MetaM Bool := do
  let t ← inferType e
  if ← isProp t then return true
  isTypeFormerType t

/-- What a constant is replaced by: the constant `old`, a variable `F`, and a variable `h : old = F`. -/
structure Hole where
  old : Lean.Expr
  F : Lean.Expr
  h : Lean.Expr
  /-- The uses in types are replaced too. -/
  types : Bool := false
  /-- All uses are replaced, those in proofs too (`Ctx.uniform`). -/
  all : Bool := false

/-- The type `e` with `F` for the constant, if the uses in types are replaced. -/
def Hole.inType (o : Hole) (e : Lean.Expr) : Lean.Expr := if o.types then e.replace fun x => if x == o.old then some o.F else none else e

/-- **The proof `pf` of `D` as a theorem of its own**, applied to the variables of the two. The semantics evaluates a proof that stands in a program, such as a field of
a constructor. A cast along an equation has no value there, and a theorem is a value. Lean's kernel checks the theorem here, whatever the user's options say (`addChecked`). If it
refuses it, which a `let` around the proof can cause, the proof stays. -/
def asTheorem (pf D : Lean.Expr) : MetaM Lean.Expr := do
  try
    let r ← Closure.mkValueTypeClosure (← instantiateMVars D) (← instantiateMVars pf) (zetaDelta := true)
    let mut i := 1
    while (← getEnv).contains (.str `_hydropus_carried (toString i)) do i := i + 1
    let name : Name := .str `_hydropus_carried (toString i)
    let d : TheoremVal := { name, levelParams := r.levelParams.toList, type := r.type, value := r.value }
    addChecked name (.thmDecl d)
    return mkAppN (.const name r.levelArgs.toList) r.exprArgs
  catch _ => return pf

/-- The proof `a` as a proof of `D`, where `a` proves `D` with `old` for `F`. -/
def Hole.carry (o : Hole) (a D : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← inferType o.F
  asTheorem (mkAppN (.const ``Eq.rec [.zero, ← getLevel ty]) #[ty, o.old, ← mkLambdaFVars #[o.F, o.h] D, a, o.F, o.h]) D

/-- `x : T` at the type `T` with `old` for `F`. -/
def Hole.back (o : Hole) (x T : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← inferType o.F
  let motive ← withLocalDeclD `G ty fun G => do
    withLocalDeclD `h (← mkEq o.F G) fun h => mkLambdaFVars #[G, h] (T.replaceFVar o.F G)
  let e := mkAppN (.const ``Eq.rec [← getLevel T, ← getLevel ty]) #[ty, o.F, motive, x, o.old, ← mkEqSymm o.h]
  if ← isProp T then asTheorem e (T.replaceFVar o.F o.old) else return e

/-- `x` at the type that it has with `old` for `F`: the type of a decision may mention the function. -/
def Hole.castBack (o : Hole) (x : Lean.Expr) : MetaM Lean.Expr := do
  unless o.types do return x
  let T ← inferType x
  if T.containsFVar o.F.fvarId! then o.back x T else return x

/-- `x : T` at the type `D`, where `T` and `D` are equal with `old` for `F`. -/
def Hole.fit (o : Hole) (x T D : Lean.Expr) : MetaM Lean.Expr := do
  let F := o.F.fvarId!
  if !(T.containsFVar F) && !(D.containsFVar F) then return x
  if ← withReducibleAndInstances <| isDefEq T D then return x
  let x ← if T.containsFVar F then o.back x T else pure x
  unless D.containsFVar F do return x
  let ty ← inferType o.F
  return mkAppN (.const ``Eq.rec [← getLevel D, ← getLevel ty]) #[ty, o.old, ← mkLambdaFVars #[o.F, o.h] D, x, o.F, o.h]

/-- `e` with `r c us` for the constants `c.{us}` of `hot` whose use is evaluated, where it is given. With a hole a proof whose statement changes
is carried along. `lets` has the variables of the `let`s around `e` whose value changes, the inner ones first, with the old and the new value: a proof
that mentions one is carried along too. -/
partial def onUses (r : Name → List Level → M (Option Lean.Expr)) (hot : NameSet) (hole? : Option Hole) (e : Lean.Expr)
    (lets : List (Lean.Expr × Lean.Expr × Lean.Expr) := []) : M Lean.Expr := do
  let onUses r hot hole? e (ls : List (Lean.Expr × Lean.Expr × Lean.Expr) := lets) := onUses r hot hole? e ls
  let oldLets (e : Lean.Expr) : Lean.Expr := lets.foldl (fun e (y, v, _) => e.replaceFVar y v) e
  let newLets (e : Lean.Expr) : Lean.Expr := lets.foldl (fun e (y, _, v) => e.replaceFVar y v) e
  let changes (e : Lean.Expr) : Bool := lets.any fun (y, _) => e.containsFVar y.fvarId!
  let cold (e : Lean.Expr) : Bool := (e.find? fun | .const c _ => hot.contains c | _ => false).isNone
  let inType (e : Lean.Expr) : Lean.Expr := (hole?.map (·.inType e)).getD e
  -- the proof `a` as a proof of `D`
  let carried (o : Hole) (a D : Lean.Expr) : MetaM Lean.Expr := do
    let (a, D) := (oldLets a, newLets D)
    if D.containsFVar o.F.fvarId! then o.carry a D else return a
  -- `x` as an element of `D`, if the uses in types are replaced
  let fitTo (o : Hole) (x D : Lean.Expr) : MetaM Lean.Expr := do
    if o.types then o.fit x (newLets (← inferType x)) (newLets D) else return x
  if cold e && !changes e then return e
  match e with
  | .const c us => return (← r c us).getD e
  | .lam n t b bi => withLocalDecl n bi (inType t) fun y => do mkLambdaFVars #[y] (← onUses r hot hole? (b.instantiate1 y))
  | .letE n t v b nd => do
    let t := inType t
    let v' ← match hole? with
      | some o => if (t.containsFVar o.F.fvarId! || changes t || changes v) && (← isProof v) then carried o v t else
          fitTo o (← onUses r hot hole? v) t
      | none => onUses r hot hole? v
    withLetDecl n t (if hole?.isSome then v' else v) fun y => do
      let b' ← onUses r hot hole? (b.instantiate1 y) (if hole?.isSome && (v' != v || changes v) then (y, v, v') :: lets else lets)
      return .letE n t v' (b'.abstract #[y]) nd
  | .mdata d b => return .mdata d (← onUses r hot hole? b)
  | .proj S i b => return .proj S i (← onUses r hot hole? b)
  | .app .. =>
    let f ← onUses r hot hole? e.getAppFn
    let mut args := #[]
    -- the type of `f` at the new arguments so far, where a hole asks for it
    let mut ty? ← match hole? with
      | some _ => some <$> inferType f
      | none => pure none
    for a in e.getAppArgs do
      if let some ty := ty? then
        unless ty.isForall do
          let ty ← whnf ty
          ty? := if ty.isForall then some ty else none
      let a' ← match hole?, ty? with
        | some o, some (.forallE _ D _ _) =>
          if (D.containsFVar o.F.fvarId! || changes D || changes a) && (← isProof a) then carried o a D
          else if ← isProof a then pure a
          else if ← erased a then pure (inType a)
          else match a, D with
            | .lam n _ b bi, .forallE _ D₁ _ _ =>
              -- the condition of a branch: the branch has the proof at the old statement
              let D' := newLets D₁
              if D'.containsFVar o.F.fvarId! && (← isProp D') then withLocalDecl n bi D₁ fun y => do
                mkLambdaFVars #[y] (← onUses r hot hole? (b.instantiate1 (← o.back y D')))
              else fitTo o (← onUses r hot hole? a) D
            | _, _ => fitTo o (← onUses r hot hole? a) D
        | _, _ =>
          if (cold a && !changes a) || (← isProof a) then pure a
          else if ← erased a then pure (inType a) else onUses r hot hole? a
      args := args.push a'
      ty? := ty?.map fun ty => ty.bindingBody!.instantiate1 a'
    return mkAppN f args
  | e => return e

/-- The constants of `e` whose use is evaluated, with their levels. -/
def usesOf (e : Lean.Expr) : M (Array (Name × List Level)) := do
  let out ← IO.mkRef #[]
  discard <| onUses (fun c us => do
    out.modify fun a => if a.contains (c, us) then a else a.push (c, us)
    return none) (← read).hot none e
  out.get

/-- `e` with `o.F` for the evaluated uses of the constant `o.old`. -/
def Hole.abstractUses (o : Hole) (e : Lean.Expr) : M Lean.Expr :=
  if o.all then return e.replace fun x => if x == o.old then some o.F else none else
  onUses (fun c us => return if o.old == .const c us then some o.F else none) (NameSet.insert {} o.old.constName!) (some o) e

/-! ## The form of a value in an equation

The proof of `@d = @d._repl` starts with `@d = v` for the value `v` of `d`, by definition. The typed environment compares `d` with `v`. It unfolds
`d`, and it has to see that the result is `v` without evaluating the program:

* It reads the literals of a declaration above 16 as variables (`Lazy.declLits`), but not those behind the unfolded `d`. So in `v` such a literal is
  a constant, `_hydropus_lit.300`, which it unfolds where the two terms differ.
* It reduces a `let` at the head of the unfolded `d`. So if `v` is `let x := a; b` and no function, then `v` becomes `d._let a` with
  `d._let := fun x => b`, which unfolds to the same term. If the types in `b` depend on `x := a`, then it is `d._let 0` with
  `d._let := fun _ : Nat => v`. In that case the check can take long if the program has a large literal.

The copies are compiled with the literals. -/

/-- The constant for a literal. -/
def litName (n : Nat) : Name := .str `_hydropus_lit (toString n)

/-- Literals up to this bound stay (`EraseProof.MachineEnv.Lit.litSmall`). -/
def smallLit : Nat := 16

/-- Above this bound a literal is too large for the comparison with a constant, which counts it down. -/
def hugeLit : Nat := 10000

def isHuge (e : Lean.Expr) : Bool := (e.find? fun | .lit (.natVal n) => n > hugeLit | _ => false).isSome

/-- `e` with constants for the literals above `smallLit`; the constants are declared. -/
def nameLits (e : Lean.Expr) : MetaM Lean.Expr := do
  let lits ← IO.mkRef #[]
  e.forEach fun
    | .lit (.natVal n) => if n > smallLit then lits.modify (·.push n) else pure ()
    | _ => pure ()
  for n in ← lits.get do
    unless (← getEnv).contains (litName n) do
      addDecl <| .defnDecl { name := litName n, levelParams := [], type := .const ``Nat [], value := .lit (.natVal n), hints := .abbrev, safety := .safe }
  return e.replace fun
    | .lit (.natVal n) => if n > smallLit then some (.const (litName n) []) else none
    | _ => none

/-- `e` with the literals again. -/
def putLits (e : Lean.Expr) : Lean.Expr := e.replace fun
  | .const (.str `_hydropus_lit s) _ => s.toNat?.map (.lit <| .natVal ·)
  | _ => none

/-- The value `v` of `d`, which is no function, without a `let` at its head: the new value, and the auxiliary function if there is one. -/
def liftLet (d : DefinitionVal) (v : Lean.Expr) : MetaM (Lean.Expr × Option Name) := do
  let .letE n t a b _ := v.consumeMData | return (v, none)
  if (← whnf d.type).isForall then return (v, none)
  let aux : Name := .str d.name "_let"
  let value : Lean.Expr := .lam n t b .default
  -- if the types in `b` depend on `x := a`, then `x` cannot be an argument
  let (value, arg) : Lean.Expr × Lean.Expr := match Kernel.check (← getEnv) {} value with
    | .ok _ => (value, a)
    | .error _ => (.lam n (.const ``Nat []) v .default, .lit (.natVal 0))
  addDecl <| .defnDecl { d with name := aux, type := .forallE n value.bindingDomain! d.type .default, value, all := [aux] }
  return (.app (.const aux (d.levelParams.map .param)) arg, some aux)

/-! ## The copies -/

/-- One replaced constant: its name, its levels, the new term, and the proof of the equation. -/
abbrev At := Name × List Level × Lean.Expr × Lean.Expr

def Repl.at (r : Repl) (c : Name) (us : List Level) : At :=
  (c, us, r.new.instantiateLevelParams r.lps us, r.thm.instantiateLevelParams r.lps us)

/-- Carries a proof along the equation of `a`. `k o` gives the new statement at a hole `o`. The result is the statement and the function
`pf ↦` its proof, from the proof `pf` of the statement before; none if the new statement does not mention the hole, and an error if it has no type. -/
def transport (a : At) (k : Hole → M Lean.Expr) : M (Option (Lean.Expr × (Lean.Expr → Lean.Expr))) := do
  let (c, us, new, thm) := a
  let old : Lean.Expr := .const c us
  let ty ← inferType old
  let motiveOf (types : Bool) (all : Bool := false) : M Lean.Expr := withLocalDeclD `F ty fun F => do
    withLocalDeclD `h (← mkEq old F) fun h => do mkLambdaFVars #[F, h] (← k ⟨old, F, h, types, all⟩)
  let typed (motive : Lean.Expr) : M Bool := return (Kernel.check (← getEnv) {} motive) matches .ok _
  let mut motive ← motiveOf false
  unless motive.bindingBody!.bindingBody!.hasLooseBVar 1 do return none
  unless ← typed motive do
    let no {α : Type} : M α := throwError "a type or a proof depends on the use of `{c}`"
    unless (← read).uniform do no
    -- without a proof that depends on the definition of the constant, the term has a type for any `F`
    motive ← motiveOf false true
    -- else the uses in types are replaced as well, with casts, which mention the constant
    unless ← typed motive do motive ← motiveOf true
    unless ← typed motive do no
  let u ← getLevel ty
  return some (motive.beta #[new, thm], fun pf => mkAppN (.const ``Eq.rec [.zero, u]) #[ty, old, motive, pf, new, thm])

/-- Why a constant stays, for a message: the first line of the exception, at most 200 characters. An error of the kernel has whole terms after it. -/
def whyOf (ex : Exception) : MetaM String := do
  let line := ((← ex.toMessageData.toString).splitOn "\n").headD ""
  return if line.length > 200 then (line.take 200).toString ++ " …" else line

/-- Replaces the constants of `rs` in the value `cur` of the definition `d`, one after the other: the new value, and the proof of `lhs = new` from
the proof `pf : lhs = cur`. A constant whose replacement has no type in `cur` stays. The Boolean is whether something changed. -/
def rewrite (d : Name) (lhs : Lean.Expr) (rs : Array At) (cur pf : Lean.Expr) : M (Lean.Expr × Lean.Expr × Bool) := do
  let mut (cur, pf, changed) := (cur, pf, false)
  for a in rs do
    try
      if let some (stmt, step) ← transport a fun o => do mkEq lhs (← o.castBack (← o.abstractUses cur)) then
        cur := stmt.appArg!
        pf := step pf
        changed := true
    catch ex =>
      let why ← whyOf ex
      let slow ← costs (List.cons a.1 List.nil)
      modify fun s => { s with kept := s.kept.push (d, why, slow) }
  return (cur, pf, changed)

/-- The theorem `c'.eq_def` of the copy `c'` of `c`, from the statement and the proof of `c.eq_def`. `self` are the equations of the block of `c`.
The Boolean is whether a constant of `rs` is replaced. -/
def copyEqDef (c c' : Name) (lps : List Name) (stmt pf : Lean.Expr) (rs self : Array At) : M Bool := do
  let mut (stmt, pf, changed) := (stmt, pf, false)
  for a in rs ++ self do
    let own := self.any (·.1 == a.1)
    try
      let r ← transport a fun o => forallTelescope stmt fun xs b => do
        let some (_, lhs, rhs) := b.eq? | throwError "another form"
        let lhs := if a.1 == c && lhs.getAppFn == o.old then mkAppN o.F lhs.getAppArgs else lhs
        mkForallFVars xs (mkAppN b.getAppFn #[b.getAppArgs[0]!, lhs, ← o.abstractUses rhs])
      if let some (stmt', step) := r then
        stmt := stmt'
        pf := step pf
        changed := changed || !own
    catch ex => if own then throw ex
  addDecl <| .thmDecl { name := .str c' "eq_def", levelParams := lps, type := stmt, value := ← instantiateMVars pf }
  return changed

/-- The statement and the proof of `c.eq_def` at the level parameters of `c`, without panics. -/
def eqDefOf (d : DefinitionVal) : M (Option (Lean.Expr × Lean.Expr)) := do
  let some eq ← EqDef.eqDefName? d.name | return none
  let t ← getConstInfo eq
  unless t.levelParams.length == d.levelParams.length do return none
  let lvls := d.levelParams.map Level.param
  let stmt := t.type.instantiateLevelParams t.levelParams lvls
  let clean := (← read).clean
  let stmt' ← forallTelescope stmt fun xs b => do
    let some (_, lhs, rhs) := b.eq? | return stmt
    mkForallFVars xs (mkAppN b.getAppFn #[b.getAppArgs[0]!, lhs, clean rhs])
  return some (stmt', ← mkExpectedTypeHint (.const eq lvls) stmt')

mutual

/-- What stands for the constant `c`: the target of its equation, or its copy. A constant that is met again below itself stays. -/
partial def replOf (c : Name) : M (Option Repl) := do
  if let some r := (← get).done.find? c then return r
  let set (r : Option Repl) : M Unit := modify fun s => { s with done := s.done.insert c r }
  set none
  let { isExtern, equations, .. } ← read
  unless (← read).hot.contains c && !isExtern c do return none
  let equation? := equationOf (← getEnv) isExtern (← read).skip c
  if let some (g, r) := equation?.filter fun _ => equations then
    let .const thm _ := r.thm | return none
    let .const _ vs := r.new | return none
    let axioms ← collectAxioms thm
    let why? ← match axioms.find? (!standardAxioms.contains ·) with
      | some a => pure (some s!"the theorem `{thm}` depends on the axiom `{a}`")
      | none => pure (if ← kernelAccepts thm then none else some s!"Lean's kernel does not accept the theorem `{thm}`")
    if let some why := why? then
      let slow ← costs (List.cons c List.nil)
      modify fun s => { s with kept := s.kept.push (c, why, slow) }
      copyBlock c
      return ((← get).done.find? c).join
    -- the target may use functions with replacements itself
    let r ← match ← replOf g with
      | some r' =>
        let (_, _, new, thm) := r'.at g vs
        pure { r with new, thm := ← mkEqTrans r.thm thm }
      | none => pure r
    set (some r)
    modify fun s => { s with replaced := s.replaced.push (c, g), theorems := s.theorems.push thm }
    return some r
  if (← read).unfold > 0 && RCBDriver.Unfold.unfoldable (← getEnv) c then
    let (env, s) := (← getEnv, ← get)
    try
      let r ← unfoldOf c
      set (some r)
      return some r
    catch ex =>
      setEnv env
      let why ← whyOf ex
      MonadState.set { s with kept := s.kept.push (c, s!"it is not unfolded: {why}", false) }
      return none
  copyBlock c
  return ((← get).done.find? c).join

/-- The function of `N` unfoldings of the body of `c`, in which the other replacements are made. -/
partial def unfoldOf (c : Name) : M Repl := do
  let d ← match (← getEnv).find? c with
    | some (.defnInfo d) => pure d
    | _ => throwError "it is no definition"
  let some (stmt, eq) ← eqDefOf d | throwError "it has no equation"
  let rs ← forallTelescope stmt fun _ b => do
    let some (_, _, rhs) := b.eq? | return #[]
    replsIn rhs [c]
  let mut m : NameMap RCBDriver.Unfold.New := {}
  for (n, _) in rs do
    if m.contains n then continue
    let some r := ((← get).done.find? n).join | continue
    let lvls := r.lps.map Level.param
    let .const g vs := r.new | throwError "the replacement of `{n}` is no constant"
    unless vs == lvls do throwError "the replacement of `{n}` has other universe parameters"
    let old : Lean.Expr := .const n lvls
    let T ← inferType old
    let u ← getLevel T
    let name := c.str s!"_hydropus_dep_{m.size + 1}"
    RCBDriver.Unfold.add name r.lps (RCBDriver.Unfold.eqT u T r.new old) (RCBDriver.Unfold.symmT u T old r.new r.thm) true
    m := m.insert n ⟨g, name⟩
  let p ← RCBDriver.Unfold.addPairs m d stmt eq (← read).unfold
  let lvls := d.levelParams.map Level.param
  let (f, g) : Lean.Expr × Lean.Expr := (.const c lvls, .const p.new.new lvls)
  modify fun s => { s with
    unfolded := s.unfolded.push c
    unfolds := s.unfolds.push p.unfold
    theorems := s.theorems ++ p.proofs }
  return ⟨d.levelParams, g, RCBDriver.Unfold.symmT (← getLevel d.type) d.type g f (.const p.new.eq lvls)⟩

/-- The replacements of the evaluated constants of `e`. -/
partial def replsIn (e : Lean.Expr) (without : List Name) : M (Array At) := do
  let mut out := #[]
  for (c, us) in ← usesOf e do
    if without.contains c then continue
    if let some r ← replOf c then out := out.push (r.at c us)
  return out

/-- Copies `c` and the definitions of its mutual block, if a use in one of them changes. -/
partial def copyBlock (c : Name) : M Unit := do
  let env ← getEnv
  let some (.defnInfo d₀) := env.find? c | return
  unless d₀.safety matches .safe do return
  if isCasesOnRecursor env c || isNoConfusion env c || (← isMatcher c) then return
  if ← isTypeFormerType d₀.type then return
  let block := if EqDef.recorded env c then EqDef.blockOf env d₀ else [c]
  let mut parts : Array (DefinitionVal × Lean.Expr × Array At × Option (Lean.Expr × Lean.Expr) × Array At) := #[]
  for m in block do modify fun s => { s with done := s.done.insert m none }
  let clean := (← read).clean
  for m in block do
    let some (.defnInfo d) := env.find? m | return
    let v := clean d.value
    let (v, aux) ← if EqDef.recorded env m then pure (v, none) else liftLet d v
    let rs ← withReader (fun c => match aux with
      | some a => { c with hot := c.hot.insert a }
      | none => c) <| replsIn v block
    let eq? ← if EqDef.recorded env m then eqDefOf d else pure none
    let rs' ← match eq? with
      | some (stmt, _) => forallTelescope stmt fun _ b => do
        let some (_, _, rhs) := b.eq? | return #[]
        replsIn rhs block
      | none => pure #[]
    parts := parts.push (d, v, rs, eq?, rs')
  if parts.all fun (_, _, rs, _, rs') => rs.isEmpty && rs'.isEmpty then return
  let saved ← getEnv
  let copy (m : Name) : Name := .str m "_repl"
  try
    let mut repls : Array (Name × Repl) := #[]
    let mut changed := false
    for (d, v, rs, _, _) in parts do
      let lvls := d.levelParams.map Level.param
      let c' := copy d.name
      let lhs : Lean.Expr := .const d.name lvls
      let named ← nameLits v
      let (new, pf, ch) ← rewrite d.name lhs rs named (← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs named))
      changed := changed || ch
      addDecl <| .defnDecl { d with name := c', value := putLits new, all := block.map copy }
      if Compiler.hasMacroInlineAttribute env d.name then
        if let .ok env := Compiler.setInlineAttribute (← getEnv) c' .macroInline then setEnv env
      addDecl <| .thmDecl { name := .str d.name "_repl_eq", levelParams := d.levelParams, value := ← instantiateMVars pf
                            type := ← mkEq lhs (.const c' lvls) }
      repls := repls.push (d.name, ⟨d.levelParams, .const c' lvls, .const (.str d.name "_repl_eq") lvls⟩)
    for (d, _, _, eq?, rs') in parts do
      let some (stmt, pf) := eq? | continue
      let self ← forallTelescope stmt fun _ b => do
        let some (_, lhs, rhs) := b.eq? | return #[]
        let hot : NameSet := block.foldl (·.insert ·) {}
        let us ← withReader ({ · with hot }) <| usesOf rhs
        let lhs := lhs.getAppFn
        let us := if us.contains (lhs.constName!, lhs.constLevels!) then us else us.push (lhs.constName!, lhs.constLevels!)
        return us.filterMap fun (n, us) => (repls.find? (·.1 == n)).map fun (_, r) => r.at n us
      let ch ← copyEqDef d.name (copy d.name) d.levelParams stmt pf rs' self
      changed := changed || ch
      modifyEnv (EqDef.etaCopyExt.tag · (copy d.name))
    if changed then
      let eqs := repls.map fun (n, _) => Name.str n "_repl_eq"
      let huge := parts.any fun (_, v, _) => isHuge v
      modify fun s => { s with
        done := repls.foldl (fun m (n, r) => m.insert n (some r)) s.done
        copies := s.copies ++ eqs
        huge := if huge then s.huge ++ eqs else s.huge }
    else setEnv saved
  catch ex =>
    setEnv saved
    let why ← whyOf ex
    let slow ← costs (parts.toList.flatMap fun (_, _, rs, _, rs') => (rs ++ rs').toList.map (·.1))
    modify fun s => { s with kept := s.kept.push (c, why, slow) }

end

/-- The name of the user's main term, if it is no constant. -/
def mainName : Name := `_hydropus_main

/-- A closed term with replacements. -/
structure Result where
  /-- The user's main term: the constant that it is, or a constant `mainName` that is defined as this term. -/
  user : Lean.Expr
  /-- The new term. -/
  new : Lean.Expr
  /-- The proof that the old term is equal to it. -/
  proof : Lean.Expr
  /-- The functions that are replaced, with the function that replaces them. -/
  replaced : List (Name × Name)
  /-- The theorems `@f = @g` of these replacements. -/
  theorems : List Name
  /-- The theorems `@d = @d._repl` of the copies. -/
  copies : List Name
  /-- Those of them that the typed environment cannot check, since the definition has a literal above `hugeLit`. -/
  huge : List Name
  /-- The definitions in which a use stays, as in `State.kept`. -/
  kept : List (Name × String × Bool)
  /-- The functions that compute by unfolding, which Lean's kernel does not compute as they are. -/
  unfolded : List Name
  /-- Their theorems `@f = F f`, which the typed environment cannot check. -/
  unfolds : List Name

/-- **The program with the replacements and its proof**; none if nothing is replaced. The functions `skip` stay. The copies are in the environment
afterwards. The second component is `Result.kept`, also if nothing is replaced. With `equations := false` no theorem of the user is used. `unfold` is the
number of unfoldings for a function that Lean's kernel does not compute, 0 for none. -/
def replace (e : Lean.Expr) (isExtern : Name → Bool) (clean : Lean.Expr → Lean.Expr) (skip : NameSet := {}) (equations : Bool := true)
    (unfold : Nat := 0) (uniform : Bool := false) : MetaM (Option Result × List (Name × String × Bool)) := do
  let hot := hotNames (← getEnv) isExtern skip clean (clean e).getUsedConstants.toList equations (unfold > 0)
  if hot.isEmpty then return (none, [])
  let c ← match e with
    | .const c [] => pure c
    | _ =>
      addDecl <| .defnDecl { name := mainName, levelParams := [], type := ← inferType e, value := e, hints := .abbrev, safety := .safe }
      pure mainName
  let (r, s) ← withOptions (Elab.async.set · false) <| ((replOf c).run { isExtern, clean, hot := hot.insert c, skip, equations, unfold, uniform }).run {}
  let kept := s.kept.toList.eraseDups
  return (r.map fun r =>
    { user := .const c [], new := r.new, proof := r.thm, replaced := s.replaced.toList, theorems := s.theorems.toList
      copies := s.copies.toList, huge := s.huge.toList, kept, unfolded := s.unfolded.toList, unfolds := s.unfolds.toList }, kept)

end Middle.Inline.Hyd.Repl
