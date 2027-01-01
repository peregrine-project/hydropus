import Lean

/-!
# What the proofs of a program rest on

The typed environment of the compiler theorem holds a theorem by its statement (`EraseProof.ProgEnv.thm`), and the program of the
theorem does not hold what only proofs mention (`RCBDriver.srcNames`). So neither shows an axiom that a proof uses, and neither says that the
proof is one. This module looks at that in Lean's environment, before the program is shortened:

* `report env roots main?`: everything that the names `roots` and the main term reach, through types, values and proofs;
* `Report.axioms`: the axioms among it, except `propext`, `Quot.sound` and `Classical.choice`, each with the declarations that mention it;
* `Report.rejected`: the declarations that Lean's kernel does not accept when it is asked again, those that rest on themselves, and the theorems
  whose proof is not available. A declaration can enter Lean's environment without the kernel (`debug.skipKernelTC`, `addDeclCore` with
  `doCheck := false`), and the environment has no mark for it. So the kernel is asked here.

**The second check.** It starts from an empty environment of the kernel and adds what the search reaches, each declaration after those that it
mentions, by Lean's own `Kernel.Environment.replay`: definitions, theorems, inductive types (whose constructors and recursors must come out as
they were), and at the end the main term as a definition. Nothing is taken over from the user's environment without a check, except axioms.
`unsafe` and `partial` declarations cannot be checked in this way; `Report.unchecked` has them.

**Which declaration a name stands for.** The search reads the environment of the kernel, not the one of the elaborator; where both have the
name and differ, the declaration is rejected (`Lookup.find`). In a `module` Lean gives an imported theorem as an axiom, and most definitions
without their values. Then the imports are loaded a second time with their private parts (`Lookup.make`), and the declarations come from there.

**The three usual axioms** are known by their names and by their statements, with the inductive types that the statements mention
(`usualTable`, made from Lean's own library when this file is compiled). An axiom of the user's with such a name is reported.

**What replaces a definition in compiled code** (`replaced`): `@[csimp]` theorems, `@[implemented_by]`, and the constants `f._unsafe_rec`. No
term of the program mentions them.

The functions are not part of a theorem. The module imports only Lean.
-/

open Lean Meta

namespace RCBDriver.Proofs

/-! ## Constants of terms and declarations -/

/-- The constants that the kernel may need for a term: those that occur, the structures of projections, and what a literal stands for. -/
partial def constants (e : Expr) (s : Std.HashSet Expr × NameSet := ({}, {})) : Std.HashSet Expr × NameSet :=
  match e with
  | .const n _ => (s.1, s.2.insert n)
  | .bvar _ | .fvar _ | .mvar _ | .sort _ => s
  | _ =>
    if s.1.contains e then s else
    let s := (s.1.insert e, s.2)
    match e with
    | .app f a => constants a (constants f s)
    | .lam _ t b _ | .forallE _ t b _ => constants b (constants t s)
    | .letE _ t v b _ => constants b (constants v (constants t s))
    | .mdata _ b => constants b s
    | .proj S _ b => constants b (s.1, s.2.insert S)
    | .lit (.natVal _) => (s.1, s.2.insert ``Nat)
    -- the kernel reads a string literal as `String.ofList` of the list of its characters
    | .lit (.strVal _) => (s.1, [``String, ``String.ofList, ``List, ``Char.ofNat].foldl (·.insert ·) s.2)
    | _ => s

/-- The constants of a declaration, with those of its value or proof. -/
def mentioned (ci : ConstantInfo) : NameSet :=
  let s := constants ci.type
  let s := match ci with
    | .defnInfo d => constants d.value s
    | .thmInfo t => constants t.value s
    | .opaqueInfo o => constants o.value s
    | .recInfo r => r.rules.foldl (fun s (rule : RecursorRule) => constants rule.rhs s) s
    | _ => s
  s.2

/-- The kernel checks no such declaration: it is `unsafe` or `partial`. -/
def unsafeOrPartial (ci : ConstantInfo) : Bool := ci.isUnsafe || ci.isPartial

/-- Two kinds of declaration are the same. -/
def sameKind : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo _, .axiomInfo _ | .defnInfo _, .defnInfo _ | .thmInfo _, .thmInfo _ | .opaqueInfo _, .opaqueInfo _ | .quotInfo _, .quotInfo _
  | .inductInfo _, .inductInfo _ | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _ => true
  | _, _ => false

/-- The same statement: the type, with the names of its universe parameters. -/
def sameType (a b : ConstantInfo) : Bool := a.levelParams == b.levelParams && a.type == b.type

/-- The same declaration, except for the proof of a theorem. -/
def same (a b : ConstantInfo) : Bool := sameKind a b && sameType a b && match a, b with
  | .defnInfo a, .defnInfo b => a.value == b.value
  | .opaqueInfo a, .opaqueInfo b => a.value == b.value
  | .inductInfo a, .inductInfo b => a.ctors == b.ctors && a.numParams == b.numParams && a.all == b.all
  | _, _ => true

/-! ## The usual axioms -/

/-- The axioms that Lean's library uses. -/
def usual : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- What fixes the meaning of an axiom of Lean's, or of an inductive type in its statement. -/
structure Statement where
  name : Name
  levelParams : List Name
  type : Expr
  /-- For an inductive type: the number of its parameters and its constructors. -/
  induct? : Option (Nat × List Name)

/-- The declaration has the statement. -/
def Statement.fits (s : Statement) (ci : ConstantInfo) : Bool :=
  s.levelParams == ci.levelParams && s.type == ci.type && s.induct? == match ci with
    | .inductInfo i => some (i.numParams, i.ctors)
    | _ => none

/-- The axiom `n` and what its statement mentions, in Lean's library. -/
partial def statementsOf (find? : Name → Option ConstantInfo) : List Name → NameSet → List Statement → List Statement
  | [], _, l => l
  | n :: todo, seen, l => if seen.contains n then statementsOf find? todo seen l else
    match find? n with
    | none => statementsOf find? todo (seen.insert n) l
    | some ci =>
      let (ind, more) := match ci with
        | .inductInfo i => (some (i.numParams, i.ctors), i.ctors)
        | _ => (none, [])
      statementsOf find? ((mentioned (.axiomInfo { name := n, levelParams := ci.levelParams, type := ci.type, isUnsafe := false })).toList ++ more ++ todo)
        (seen.insert n) (⟨n, ci.levelParams, ci.type, ind⟩ :: l)

/-- A level as a term that gives it. -/
partial def quoteLevel : Level → Expr
  | .zero => mkConst ``Level.zero
  | .succ u => mkApp (mkConst ``Level.succ) (quoteLevel u)
  | .max u v => mkApp2 (mkConst ``Level.max) (quoteLevel u) (quoteLevel v)
  | .imax u v => mkApp2 (mkConst ``Level.imax) (quoteLevel u) (quoteLevel v)
  | .param n => mkApp (mkConst ``Level.param) (toExpr n)
  | .mvar _ => mkConst ``Level.zero

/-- A closed type as a term that gives it. The names and the kinds of the binders are left out, as `==` does not compare them. -/
partial def quoteType : Expr → MetaM Expr
  | .bvar i => return mkApp (mkConst ``Expr.bvar) (toExpr i)
  | .sort u => return mkApp (mkConst ``Expr.sort) (quoteLevel u)
  | .const n us => do
    return mkApp2 (mkConst ``Expr.const) (toExpr n) (← mkListLit (mkConst ``Level) (us.map quoteLevel))
  | .app f a => return mkApp2 (mkConst ``Expr.app) (← quoteType f) (← quoteType a)
  | .forallE _ t b _ => return mkApp4 (mkConst ``Expr.forallE) (toExpr `x) (← quoteType t) (← quoteType b) (mkConst ``BinderInfo.default)
  | .lam _ t b _ => return mkApp4 (mkConst ``Expr.lam) (toExpr `x) (← quoteType t) (← quoteType b) (mkConst ``BinderInfo.default)
  | .mdata _ e => quoteType e
  | e => throwError "a statement with the term {e}"

/-- `statements_of% ax`: the statements behind the axiom `ax` of Lean's library, as they are when this file is compiled. -/
elab "statements_of% " n:ident : term => do
  let env ← getEnv
  let l := statementsOf env.find? [n.getId] {} []
  let l ← l.mapM fun s => return mkApp4 (mkConst ``Statement.mk) (toExpr s.name) (toExpr s.levelParams) (← quoteType s.type) (toExpr s.induct?)
  mkListLit (mkConst ``Statement) l

/-- The statements of the usual axioms, each with the types that it mentions and their constructors. -/
def usualTable : List (Name × List Statement) :=
  [(``propext, statements_of% propext), (``Quot.sound, statements_of% Quot.sound), (``Classical.choice, statements_of% Classical.choice)]

/-! ## The declaration that a name stands for -/

/-- Where declarations come from. -/
structure Lookup where
  /-- The user's environment, seen from inside its file. -/
  env : Environment
  /-- The environment of the kernel. -/
  kernel : Kernel.Environment
  /-- For a `module`: its imports with their private parts, or why they cannot be read. -/
  full? : Option (Except String Environment)

/-- The imports that `fullImports` has read last, for the next command of the same file. The command `#hydropus` runs the initialiser itself
(`Hydropus.initialised`). -/
initialize fullRef : IO.Ref (Option (Array Name × Environment)) ← IO.mkRef none

/-- The modules with their private parts, as a file that is no `module` imports them. -/
def fullImports (ms : Array Name) : IO Environment := do
  if let some (ms', e) ← fullRef.get then if ms' == ms then return e
  let e ← importModules (ms.map fun m => { module := m, importAll := true }) {} (leakEnv := true)
  fullRef.set (some (ms, e))
  return e

/-- The lookup of an environment. For a `module` the imports are read again, now with their private parts. -/
def Lookup.make (env : Environment) (old? : Option Lookup := none) : IO Lookup := do
  let env := env.setExporting false
  let full? ← match old? with
    | some o => pure o.full?
    | none =>
      if !env.header.isModule then pure none else
        try some <$> .ok <$> fullImports (env.header.imports.map (·.module))
        catch ex => pure (some (.error (toString ex)))
  return { env, kernel := env.toKernelEnv, full? }

/-- The kinds with which Lean has recorded `n`, in the user's environment and in that of the private parts. -/
def Lookup.kinds (L : Lookup) (n : Name) : List ConstantKind :=
  (getOriginalConstKind? L.env n).toList ++ match L.full? with
    | some (.ok f) => (getOriginalConstKind? f n).toList
    | _ => []

/-- Lean knows the axiom `n` as a declaration of another kind: only its statement is there. -/
def Lookup.isStub (L : Lookup) (n : Name) : Bool := (L.kinds n).any fun k => !(k matches .axiom)

/-- Lean knows `n` as a theorem. -/
def Lookup.wasTheorem (L : Lookup) (n : Name) : Bool := (L.kinds n).any (· matches .thm)

/-- **The declaration of a name**, with its proof; or nothing if there is none; or why it cannot be used. -/
def Lookup.find (L : Lookup) (n : Name) : Except String (Option ConstantInfo) := do
  let shown := L.env.find? n
  let some c := L.kernel.find? n
    | -- a name of the private part of an import, or a declaration that has not reached the kernel: it is checked below in any case
      if let some (.ok f) := L.full? then if let some c := f.find? n then return some c
      return shown
  if let some e := shown then unless same e c do throw "the kernel of Lean has another declaration with this name"
  let c ← match L.full? with
    | some (.ok f) =>
      if (L.env.getModuleIdxFor? n).isNone then pure c else
      match f.find? n with
      | none => pure c
      | some c' => if sameType c c' then pure c' else throw "the file of its module has another statement"
    | _ => pure c
  if c matches .axiomInfo _ then
    if L.isStub n then
      let why := match L.full? with
        | some (.error m) => s!": {m}"
        | _ => " in the files of its module"
      let what := if L.wasTheorem n then "proof" else "value"
      throw s!"its {what} is not available{why}. Inside a `module` Lean gives an imported declaration without it"
  return some c

/-- The declaration, where it can be used. -/
def Lookup.find? (L : Lookup) (n : Name) : Option ConstantInfo := (L.find n).toOption.join

/-- `n` is one of the usual axioms, with Lean's statement. -/
def Lookup.isUsual (L : Lookup) (n : Name) : Bool := match usualTable.lookup n with
  | some l => l.all fun s => ((L.find? s.name).map s.fits).getD false
  | none => false

/-! ## The search and the second check -/

/-- The name of the main term in the second check. -/
def mainName : Name := `_hydropus_main

/-- What the search has found so far. -/
structure Search where
  L : Lookup
  /-- The environment of the second check. -/
  checker : Kernel.Environment
  /-- The names that the search has met. A block of inductive types is met as a whole. -/
  seen : NameSet := {}
  /-- Those of them that it has not left yet. -/
  isOpen : NameSet := {}
  /-- The declarations that are rejected, or mention one that is. -/
  bad : NameSet := {}
  /-- The number of declarations that the kernel has accepted. -/
  checked : Nat := 0
  axioms : Std.HashMap Name (Array Name) := {}
  rejected : Array (Name × String) := #[]
  unchecked : Array Name := #[]
  /-- The functions of the compiled program that no term mentions, each with a function that calls it (`replacedAtAnyTime`). -/
  strangers : Array (Name × Name) := #[]
  /-- Theorems that may have replaced a function when Lean compiled another one, with the reason to think so (`replacedAtAnyTime`). -/
  unseen : Array (Name × String) := #[]

/-- The names of the declarations that enter the kernel together with `n`: a family of inductive types with its constructors and recursors, the
constants of quotient types, or `n` alone. -/
def blockNames (L : Lookup) (n : Name) : List Name :=
  let types (all : List Name) := all.flatMap fun i => match L.find? i with
    | some (.inductInfo v) => i :: v.ctors ++ mkRecName i :: (List.range v.numNested).map fun k => i.str s!"rec_{k + 1}"
    | _ => [i]
  let l := match L.find? n with
    | some (.inductInfo i) => types i.all
    | some (.ctorInfo c) => match L.find? c.induct with
      | some (.inductInfo i) => types i.all
      | _ => []
    | some (.recInfo r) => types r.all
    | some (.quotInfo _) => [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
    | _ => []
  if l.contains n then l else n :: l

/-- Gives declarations to the kernel. The options of the user, such as `debug.skipKernelTC`, have no effect. -/
def Search.give (s : Search) (n : Name) (l : List (Name × ConstantInfo)) : IO Search := do
  try
    let checker ← s.checker.replay (.ofList l)
    return { s with checker, checked := s.checked + l.length }
  catch ex =>
    let m := toString ex
    -- without the line that Lean's function puts before the message of the kernel
    let m := if m.startsWith "while replaying" then "\n".intercalate ((m.splitOn "\n").drop 1) else m
    return { s with bad := l.foldl (fun b d => b.insert d.1) (s.bad.insert n), rejected := s.rejected.push (n, (m.take 300).toString) }

/-- Notes the use of `m` by `n`: an axiom, or a declaration that the search has not left yet. -/
def Search.use (s : Search) (n m : Name) : Search :=
  match s.L.find? m with
  | some (.axiomInfo _) =>
    if s.L.isUsual m then s else
      let by' := s.axioms.getD m #[]
      { s with axioms := s.axioms.insert m (if by'.contains n then by' else by'.push n) }
  | some c =>
    if s.isOpen.contains m && !unsafeOrPartial c && !s.bad.contains m then
      { s with bad := s.bad.insert m, rejected := s.rejected.push (m, "it rests on itself") }
    else s
  | none => s

/-- The declaration belongs to a block, and may mention the others of it. -/
def hasBlock : ConstantInfo → Bool
  | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => true
  | _ => false

/-- Enters the block of a name that the search has not met. Returns the names that it mentions. -/
def Search.enter (s : Search) (n : Name) : Search × List Name := Id.run do
  let own : NameSet := (blockNames s.L n).foldl (·.insert ·) {}
  let mut s := { s with seen := own.foldl (·.insert ·) s.seen, isOpen := own.foldl (·.insert ·) s.isOpen }
  let mut next : List Name := []
  for m in own do
    match s.L.find m with
    | .error why => s := { s with bad := s.bad.insert m, rejected := s.rejected.push (m, why) }
    | .ok none => pure ()
    | .ok (some ci) =>
      let mut used := mentioned ci
      -- the kernel wants equality before the quotients
      if ci matches .quotInfo _ then used := used.insert ``Eq
      for c in used do
        if own.contains c && hasBlock ci then continue
        s := s.use m c
        next := c :: next
  return (s, next)

/-- Leaves the block of a name: what it mentions has been given to the kernel, and now the kernel is asked about the block. -/
def Search.leave (s : Search) (n : Name) : IO Search := do
  let own := blockNames s.L n
  let b := own.filterMap fun m => (s.L.find? m).map (m, ·)
  let s := { s with isOpen := own.foldl (·.erase ·) s.isOpen }
  if own.any s.bad.contains || b.any fun d => (mentioned d.2).any s.bad.contains then
    return { s with bad := own.foldl (·.insert ·) s.bad }
  if b.any fun d => unsafeOrPartial d.2 then return { s with unchecked := s.unchecked.push n }
  -- a name without a declaration: the kernel refuses what mentions it
  if b.isEmpty then return s
  s.give n b

/-- Depth first, with a list of what is left to do: `(n, true)` enters `n`, and `(n, false)` leaves it. -/
def Search.run (s : Search) (todo : List Name) : IO Search := do
  let mut s := s
  let mut todo : List (Name × Bool) := todo.map (·, true)
  repeat
    match todo with
    | [] => break
    | (n, false) :: rest =>
      s ← s.leave n
      todo := rest
    | (n, true) :: rest =>
      if s.seen.contains n then todo := rest else
        let (s', next) := s.enter n
        s := s'
        todo := next.map (·, true) ++ (n, false) :: rest
  return s

/-- What `report` says. -/
structure Report where
  /-- The state of the search, for `Report.more`. -/
  search : Search

/-- The number of declarations that the kernel has accepted now. -/
def Report.checked (r : Report) : Nat := r.search.checked

/-- The declarations that are not accepted, with the reason. -/
def Report.rejected (r : Report) : List (Name × String) := r.search.rejected.toList

/-- The `unsafe` and `partial` declarations that the search has met. The kernel does not check them. -/
def Report.unchecked (r : Report) : List Name := r.search.unchecked.toList

/-- The axioms that are not `usual`, each with the declarations that mention it; none for one that is only in the list of roots. -/
def Report.axioms (r : Report) : List (Name × List Name) :=
  (r.search.axioms.toArray.qsort fun a b => Name.lt a.1 b.1).toList.map fun (n, by') => (n, (by'.qsort Name.lt).toList)

/-- Adds names, and what they reach. -/
def Search.roots (s : Search) (roots : List Name) : IO Search := do
  let own := roots.filter fun n => !s.L.isUsual n && (s.L.find? n matches some (.axiomInfo _))
  let s := { s with axioms := own.foldl (fun m n => m.insertIfNew n #[]) s.axioms }
  s.run roots

/-- **What the names `roots` and the main term `main?`, with its type, rest on.** -/
def report (env : Environment) (roots : List Name) (main? : Option (Expr × Expr) := none) : IO Report := do
  let s : Search := { L := ← Lookup.make env, checker := (← mkEmptyEnvironment).toKernelEnv }
  let s ← s.roots roots
  let some (e, type) := main? | return ⟨s⟩
  let d : ConstantInfo := .defnInfo { name := mainName, levelParams := [], type, value := e, hints := .opaque, safety := .safe, all := [mainName] }
  let used := (mentioned d).toList
  let s := used.foldl (·.use mainName ·) s
  let s ← s.run used
  if used.any s.bad.contains then return ⟨{ s with bad := s.bad.insert mainName }⟩
  if used.any fun c => (s.L.find? c).any unsafeOrPartial then return ⟨{ s with unchecked := s.unchecked.push mainName }⟩
  return ⟨← s.give mainName [(mainName, d)]⟩

/-- The report about `r` and more names. `env` may have grown since: the equations `f.eq_def` are made when they are asked for. -/
def Report.more (r : Report) (env : Environment) (roots : List Name) : IO Report := do
  return ⟨← { r.search with L := ← Lookup.make env (some r.search.L) }.roots roots⟩

/-! ## What replaces a definition in compiled code -/

/-- The constants of a term that code may come from: those outside the types of its binders, and outside the scripts of default proofs, which
the types `autoParam P s` have. -/
partial def codeConstants (e : Expr) (s : Std.HashSet Expr × NameSet := ({}, {})) : Std.HashSet Expr × NameSet :=
  if e.isAppOfArity ``autoParam 2 then codeConstants e.appFn!.appArg! s else
  match e with
  | .const n _ => (s.1, s.2.insert n)
  | .app .. | .lam .. | .letE .. | .mdata .. | .proj .. =>
    if s.1.contains e then s else
    let s := (s.1.insert e, s.2)
    match e with
    | .app f a => codeConstants a (codeConstants f s)
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => codeConstants b s
    | .letE _ _ v b _ => codeConstants b (codeConstants v s)
    | _ => s
  | _ => s

/-- The names of `codeConstants` in the value of a declaration, after the change `prep`. -/
def codeOf (prep : Expr → Expr) (ci : ConstantInfo) : List Name :=
  ((ci.value? (allowOpaque := true)).map fun v => (codeConstants (prep v)).2.toList).getD []

/-- What `replaced` finds. -/
structure Replaced where
  seen : NameSet := {}
  /-- The `@[csimp]` theorems `@f = @g`. -/
  csimp : Array Name := #[]
  /-- `f` and the `g` of `@[implemented_by g]`. -/
  impl : Array (Name × Name) := #[]
  /-- The functions `f` with a constant `f._unsafe_rec`. -/
  recs : Array Name := #[]

/-- **The replacements that Lean's compiler makes** in what `todo` reaches through values: it takes `g` for `f` by a `@[csimp]` theorem or by
`@[implemented_by g]`, and the value of `f._unsafe_rec` for that of `f`. With `all := false` only the last, which the eraser reads too. The
search goes through the replacement; behind a `@[csimp]` theorem also through `f`, since the theorem may be local to a file. It does not enter
proofs and external functions. `prep` is what the command does to a value before it compiles it: a panic is `default`, and what builds its
message is no code. The search may find more than the compiler uses, since it does not know which code is unreachable. -/
partial def replaced (L : Lookup) (all : Bool) (prep : Expr → Expr) : List Name → Replaced → Replaced
  | [], r => r
  | c :: todo, r =>
    let next := replaced L all prep
    if r.seen.contains c then next todo r else
    let r := { r with seen := r.seen.insert c }
    match L.find? c with
    | none | some (.thmInfo _) => next todo r
    | some ci =>
      if isExtern L.env c then next todo r else
      match if all then Compiler.getImplementedBy? L.env c else none with
      | some g => next (g :: todo) { r with impl := r.impl.push (c, g) }
      | none =>
        let (todo, r) := match if all then (Compiler.CSimp.ext.getState L.env).map.find? c else none with
          | some e => (e.toDeclName :: todo, { r with csimp := r.csimp.push e.thmName })
          | none => (todo, r)
        match L.find? (Compiler.mkUnsafeRecName c) with
        | some u =>
          next ((codeOf prep u).map (fun m => (Compiler.isUnsafeRecName? m).getD m) ++ todo) { r with recs := r.recs.push c }
        | none => next (codeOf prep ci ++ todo) r

/-! ### Replacements that are not in the table any more

Lean replaces `f` by `g` when it compiles a function, by the `@[csimp]` theorems that are active there. A `local` or `scoped` one is not in the
table at the time of the command, and Lean keeps no record that it was used. The code that Lean has stored is the evidence, in two ways: it calls
a function that no term of the program mentions; or it does not call a function that the term mentions, and there is a theorem that could have
replaced it. The second sees a replacement whose target Lean has inlined, so that no call of it is left. -/

/-- The functions that LCNF code calls, without constructors. -/
partial def calls (L : Lookup) (c : Compiler.LCNF.Code .pure) (s : NameSet) : NameSet :=
  match c with
  | .let d k =>
    let s := match d.value with
      | .const n _ _ _ => if L.kernel.find? n matches some (.ctorInfo _) then s else s.insert n
      | _ => s
    calls L k s
  | .fun d k _ | .jp d k => calls L k (calls L d.value s)
  | .cases c => c.alts.foldl (init := s) fun s a => match a with
    | .alt _ _ k _ | .default k => calls L k s
    | _ => s
  | _ => s

/-- The calls of the functions that a compiled program reaches; nothing for a function without stored code. -/
abbrev Graph := Std.HashMap Name (Option NameSet)

/-- The calls in the code that Lean has stored for `todo` and for what that calls. -/
partial def Graph.add (L : Lookup) : List Name → Graph → CoreM Graph
  | [], g => return g
  | n :: todo, g => do
    if g.contains n then Graph.add L todo g else
      let own : Option NameSet := match ← Compiler.LCNF.getBaseDecl? n with
        | some { value := .code c, .. } => some (calls L c {})
        | _ => none
      Graph.add L ((own.map (·.toList)).getD [] ++ todo) (g.insert n own)

/-- What the code of `n` calls, also through the functions that the compiler has made (specialisations, lifted `fun`s): those are no
declarations. -/
partial def Graph.callsOf (g : Graph) (L : Lookup) (n : Name) : NameSet :=
  let rec go : List Name → NameSet → NameSet
    | [], s => s
    | m :: todo, s => if s.contains m then go todo s else
      go (if (L.find? m).isNone then ((g.getD m none).map (·.toList)).getD [] ++ todo else todo) (s.insert m)
  go (((g.getD n none).map (·.toList)).getD []) {}

/-- A theorem `@f = @g`, which `@[csimp]` accepts. -/
structure Equation where
  thm : Name
  f : Name
  g : Name

/-- All theorems `@f = @g` that the program can have been compiled with. Lean's library has about a hundred. -/
def equations (L : Lookup) : Array Equation :=
  let add (l : Array Equation) (n : Name) (ci : ConstantInfo) : Array Equation := match ci.type with
    | .app (.app (.app (.const ``Eq _) _) (.const f _)) (.const g _) => l.push ⟨n, f, g⟩
    | _ => l
  let l := L.kernel.constants.fold add #[]
  match L.full? with
  | some (.ok e) => e.constants.fold (fun l n ci => if L.kernel.find? n |>.isSome then l else add l n ci) l
  | _ => l

/-- A theorem that is not in the table, and a function `by'` whose code does not call `f` although its term mentions it. -/
structure Unseen extends Equation where
  by' : Name

/-- What the compiled program calls and no term mentions, each with a function that calls it. -/
def Replaced.strangers (r : Replaced) (L : Lookup) (G : Graph) : Array (Name × Name) :=
  let l := G.fold (init := (#[] : Array (Name × Name))) fun l n own => match own with
    | none => l
    | some own => own.foldl (init := l) fun l m =>
      if r.seen.contains m || (L.find? m).isNone || l.any (·.1 == m) then l else l.push (m, n)
  l.qsort fun a b => Name.lt a.1 b.1

/-- `n` is from `Init`, the part of Lean's library that its compiler knows. What the compiler writes by itself, without a theorem, is from there:
`Array.mkEmpty` for the literal of an array, `Quot.lcInv` for the elimination of a quotient. -/
def Lookup.ofInit (L : Lookup) (n : Name) : Bool := ((L.env.getModuleIdxFor? n).bind (L.env.header.moduleNames[·]?)).any (·.getRoot == `Init)

/-- Lean's compiler takes one operation of the run-time system for another without a theorem, as `Nat.shiftRight` for a division by a power of
two. `m` can be the result of that: it is external, from the library of Lean, and the program has another external function with its type. A
theorem `@f = @m` counts all the same (`replacedAtAnyTime` looks for it first). -/
def Replaced.isArithmetic (r : Replaced) (L : Lookup) (m : Name) : Bool :=
  let builtin (n : Name) : Bool := isExtern L.env n && L.ofInit n
  builtin m && match L.find? m with
    | some c => r.seen.any fun f => builtin f && ((L.find? f).any (·.type == c.type))
    | none => false

/-- **`replaced`, with the replacements that are not in the table any more**, for the program with the functions `roots`. A theorem `@f = @g` may
have been used if the program calls `g` and no term mentions `g`, or if the term of a function mentions `f` and its code calls neither `f` nor
what the table has for `f`. Returns also the theorems that were added in the second way, and the strangers that are left. -/
partial def replacedAtAnyTime (L : Lookup) (prep : Expr → Expr) (roots : List Name) :
    CoreM (Replaced × Array Unseen × Array (Name × Name)) := do
  let eqs := equations L
  let table := (Compiler.CSimp.ext.getState L.env).map
  let sources : NameSet := eqs.foldl (fun s e => s.insert e.f) {}
  let rec go (todo : List Name) (r : Replaced) (unseen : Array Unseen) (G : Graph)
      (used : Std.HashMap Name (List (Name × List Name))) :
      CoreM (Replaced × Array Unseen × Array (Name × Name)) := do
    let old := r.seen
    let r := replaced L true prep todo r
    let G ← Graph.add L (r.seen.toList.filter (!old.contains ·)) G
    -- the functions whose terms mention a source `f` of an equation
    let used := r.seen.foldl (init := used) fun used c =>
      if old.contains c || isExtern L.env c then used else
      match L.find? c with
      | none | some (.thmInfo _) => used
      | some ci =>
        let term := codeOf prep ((L.find? (Compiler.mkUnsafeRecName c)).getD ci)
        term.foldl (init := used) fun used m => if sources.contains m then used.insert m ((c, term) :: used.getD m []) else used
    let strangers := r.strangers L (← Graph.add L roots {})
    let more := eqs.filterMap fun e =>
      if !r.seen.contains e.f || r.csimp.contains e.thm || (table.find? e.f).any (·.thmName == e.thm) then none else
      -- where the code calls the other side of one theorem about `f`, which the term does not mention, the other theorems were not used
      let others := (table.find? e.f).toList.map (·.toDeclName) ++ ((eqs.filter (·.f == e.f)).map (·.g)).toList.filter (· != e.g)
      let silent := (used.getD e.f []).find? fun (c, term) =>
        let own := G.callsOf L c
        !own.contains e.f && (own.contains e.g || !others.any fun g => own.contains g && !term.contains g)
      match silent with
      | some (c, _) => some (e, some c)
      | none => if strangers.any (·.1 == e.g) then some (e, none) else none
    if more.isEmpty then return (r, unseen, strangers.filter fun s => !r.isArithmetic L s.1) else
    let unseen := more.foldl (init := unseen) fun l (e, c?) => match c? with
      | some c => l.push { e with by' := c }
      | none => l
    go (more.toList.map (·.1.g)) { r with csimp := r.csimp ++ more.map (·.1.thm) } unseen G used
  go roots {} #[] {} {}

/-- A theorem about compiled code: its universe parameters, its statement and its proof. -/
abbrev Claim := List Name × Expr × Expr

/-- The kernel accepts the claim in the environment of the second check, after everything that it mentions. Returns the search with that, or
nothing: what a claim that fails mentions does not count. -/
def Search.prove (s : Search) : Option Claim → IO (Option Search)
  | none => return none
  | some (levelParams, type, value) => do
    let name := `_hydropus_replaced
    let d : ConstantInfo := .thmInfo { name, levelParams, type, value, all := [name] }
    let used := (mentioned d).toList
    let s' ← { s with L := ← Lookup.make s.L.env (some s.L) }.roots used
    if used.any fun c => s'.bad.contains c || (s'.L.find? c).any unsafeOrPartial then return none
    let t ← s'.give name [(name, d)]
    return if t.rejected.size == s.rejected.size then some s' else none

/-- The value of `f._unsafe_rec` satisfies the equation of `f`. The claim is `∀ xs, f xs = v xs`, where `v` is that value with calls of `f` for
the calls of `f._unsafe_rec`, and the proof is Lean's `f.eq_def : ∀ xs, f xs = e`. So the companion that Lean makes for a recursive function is
known by what it is, and not by its name. -/
def recClaim (L : Lookup) (f : Name) : MetaM (Option Claim) := do
  try
    let some u := L.find? (Compiler.mkUnsafeRecName f) | return none
    let some v := u.value? (allowOpaque := true) | return none
    let some eq ← getUnfoldEqnFor? f (nonRec := true) | return none
    let some eqn := (← getEnv).find? eq | return none
    let us := eqn.levelParams.map mkLevelParam
    let v := v.replace fun
      | .const c us => (Compiler.isUnsafeRecName? c).map (.const · us)
      | _ => none
    let v := v.instantiateLevelParams u.levelParams us
    let type ← forallTelescope eqn.type fun xs t => do
      let some (_, l, _) := t.eq? | throwError "no equation"
      mkForallFVars xs (← mkEq l (v.beta xs))
    return some (eqn.levelParams, type, .const eq us)
  catch _ => return none

/-- `@f = @g` holds by definition. -/
def implClaim (f g : Name) : MetaM (Option Claim) := do
  try
    let ci ← getConstInfo f
    let us := ci.levelParams.map mkLevelParam
    let type ← mkEq (.const f us) (.const g us)
    return some (ci.levelParams, type, ← mkEqRefl (.const f us))
  catch _ => return none

/-! ## Messages -/

/-- A name for a message. -/
def showName (n : Name) : String := if n == mainName then "the main term" else s!"`{n}`"

/-- Names for a message, at most eight. -/
def showNames (l : List Name) : String :=
  ", ".intercalate ((l.take 8).map showName) ++ (if l.length > 8 then s!" and {l.length - 8} more" else "")

/-- The report with the replacements in the code of the term `e`, and a line for each of them of which the kernel does not see that it is right.
The `@[csimp]` theorems and the equations of recursive functions are checked and searched for axioms as the proofs of the program are. For `all`
and `prep` see `replaced`. -/
def Report.withReplaced (r : Report) (all : Bool) (e : Expr) (prep : Expr → Expr := id) : MetaM (Report × List String) := do
  let roots := (codeConstants (prep e)).2.toList
  let (found, unseen, strangers) ← if all then replacedAtAnyTime r.search.L prep roots
    else pure (replaced r.search.L all prep roots {}, #[], #[])
  let mut s := (← r.more (← getEnv) found.csimp.toList).search
  s := { s with strangers, unseen := unseen.map fun u => (u.thm, s!"`{u.thm}` says that `{u.f}` is `{u.g}`, and the code that Lean has stored \
    for `{u.by'}` does not call `{u.f}`, which its definition mentions: Lean may have used the theorem there") }
  let mut lines : Array String := #[]
  for (f, g) in found.impl do
    match ← s.prove (← implClaim f g) with
    | some s' => s := s'
    | none => lines := lines.push s!"the compiled code uses `{g}` in place of `{f}` (`implemented_by`), and no theorem says that they are equal"
  for f in found.recs do
    let claim ← recClaim s.L f
    -- the equation of `f` may be new in the environment
    s := { s with L := ← Lookup.make (← getEnv) (some s.L) }
    match ← s.prove claim with
    | some s' => s := s'
    | none => lines := lines.push s!"the compiled code of `{f}` is that of `{Compiler.mkUnsafeRecName f}`, and the kernel does not see that it \
        satisfies the equation of `{f}`"
  return (⟨s⟩, lines.toList)

/-- `sorry` is among the axioms. -/
def Report.hasSorry (r : Report) : Bool := r.search.axioms.contains ``sorryAx

/-- For the users `by'` of an axiom: why the search looks at a theorem that is not in the table of `@[csimp]`. -/
def Report.whyUnseen (r : Report) (by' : List Name) : String :=
  String.join ((r.search.unseen.toList.filter fun u => by'.contains u.1).take 2 |>.map fun u => s!"; {u.2}")

/-- What the message says about the functions `l` that only the compiled code has. -/
def strangeCode (l : List (Name × Name)) : String :=
  s!"the compiled code calls {", ".intercalate ((l.take 4).map fun (f, by') => s!"`{f}` (in `{by'}`)")}\
    {if l.length > 4 then s!" and {l.length - 4} more" else ""}, which no definition of the program mentions, and no theorem says what it replaces"

/-- A line for each axiom that is not `usual`, one for what the kernel does not check, and one for functions that only the compiled code has. -/
def Report.lines (r : Report) : List String :=
  (r.axioms.map fun (n, by') => s!"the program rests on the axiom `{n}`" ++
    (if usual.contains n then ", which has not the statement of Lean's axiom of this name" else "") ++
    (if by'.isEmpty then "" else s!", used by {showNames by'}") ++ r.whyUnseen by') ++
  (if r.unchecked.isEmpty then [] else [s!"Lean's kernel does not check {showNames r.unchecked} (`unsafe` or `partial`)"]) ++
  if r.search.strangers.isEmpty then [] else [strangeCode r.search.strangers.toList]

/-- What the kernel has checked, for `validate`. -/
def Report.verdict (r : Report) : String :=
  if !r.rejected.isEmpty then s!"Lean's kernel has not accepted {showNames (r.rejected.map (·.1))}."
  else if !r.unchecked.isEmpty then s!"Lean's kernel has not checked {showNames r.unchecked}. It accepts the rest: the proofs, the definitions \
    and the inductive types."
  else s!"Lean's kernel accepts their proofs{if r.hasSorry then ", some of them by `sorry`" else ""}, the definitions, the inductive types and \
    the main term."

/-- **Why the program is refused**, if it is: the kernel does not accept a declaration, or a proof is not available; or `allowSorry` is false, and
a proof uses `sorry` or the compiled code has a function that nothing explains. A function from `Init` that nothing explains has only a line in
`Report.lines`, since Lean's compiler writes such calls itself. -/
def Report.refusal (r : Report) (allowSorry : Bool) : Option String :=
  if !r.rejected.isEmpty then
    some ("Lean's kernel does not accept " ++ "; ".intercalate ((r.rejected.take 4).map fun (n, m) => s!"{showName n}: {m}"))
  else if r.hasSorry && !allowSorry then
    let users := ((r.axioms.find? (·.1 == ``sorryAx)).map (·.2)).getD []
    some (s!"`sorry` is used" ++ (if users.isEmpty then "" else s!" by {showNames users}") ++ " (option `allowSorry`)" ++ r.whyUnseen users)
  else
    let l := r.search.strangers.toList.filter fun (f, _) => !r.search.L.ofInit f
    if l.isEmpty || allowSorry then none else some (strangeCode l ++ " (option `allowSorry`)")

end RCBDriver.Proofs
