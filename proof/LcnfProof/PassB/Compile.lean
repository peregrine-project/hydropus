import LcnfProof.Impure.Semantics
import LcnfProof.LBEnv.Semantics

/-!
# Pass B: λ□env to λpure

An executable compiler from λ□ programs (`GlobalDeclarations` and a main term), read with the
environment semantics `EvalEnv` of λ□env, to λpure (`Code .impure` at the `toImpure` stage, with
the semantics `LcnfProof.Impure.evalCode`). This file gives the translation of terms and the globals
that every output contains; `compileProgramM` for whole programs is in `PassBN/Compile.lean`.

The translation, by cases on the term (`compileTerm Γ t`, where `Γ[i]` is the λpure variable
holding the value of the de Bruijn index `i`):
* A term is put in A-normal form: the code computes the values of the subterms left to right, in
  the order of `EvalEnv`, binding each to a fresh variable (`let`). The compilation of a term is a
  context `Ctx` (code with a hole for the rest) and the variable that holds its value.
* `λ b` becomes a lifted global `f` whose parameters are the variables free in `λ b` (in the order
  of their indices) followed by the argument, and the value is `pap f [free variables]`.
* `fix mfix idx` becomes one global per definition, sharing the free variables of the block as
  leading parameters, followed by the argument. The global of definition `i` evaluates the body of
  `i` in the environment of `fixEnv` (the fixpoint values are `pap`s of the globals of the block),
  and applies the result to the argument (`ApplyV.cfix`); when the body is a `λ`, the λ is
  entered directly. The value of `fix mfix idx` is `pap f_idx [free variables]`.
* A constructor applied to as many arguments as its arity (parameters and fields of the
  constructor in the λ□ environment) is `ctor` with `CtorInfo` (tag = the index of the
  constructor in the λ□ environment, `size` = the arity, no scalar field). A constructor applied
  to fewer arguments is `pap` of a wrapper global of that arity whose body is the `ctor`.
* `case` on an inductive that is not a proposition is `cases` on the tag, with one `ctorAlt` per
  branch, which projects the fields after the parameters (`oproj (pars + j)`). The rest of the
  code after the `case` is a join point. A `case` on a propositional inductive (one branch,
  `caseBox`) is resolved statically: the discriminant is evaluated and the fields are `□`. With
  another number of branches λ□env has no rule (the case is stuck); the code evaluates the
  discriminant and is then `unreach`, which is stuck in λpure.
* `□` is `pap boxName []`. The global `boxName` has one parameter and returns `pap boxName []`:
  applied to anything, `□` gives `□`.
* `proj` is `oproj (pars + field)`, or `□` on a propositional inductive.
* A constant is a global without parameters, called with `fap` (evaluated at each use, as
  `EvalEnv.const`).
* Outside the fragment, with an error naming the construct: `fvar`, `prim` (primitive integers),
  `construct` with block arguments, a constant without body, a `case` on an unknown inductive or
  with a number of parameters that differs from the declaration.

Every binder of the output has the impure type `tobj`. The variables are numbered by one counter
per program (the name `_pb` extended by the value of the counter), so they are unique.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB

open LcnfProof.LBEnv LcnfProof.Impure

/-- An error of pass B: a construct outside the fragment, or an inconsistency of the input. -/
inductive PassBError where
  | unsupported (what : String)
  | malformed (what : String)
  deriving Inhabited, Repr

instance : ToString PassBError where
  toString
    | .unsupported w => s!"unsupported: {w}"
    | .malformed w => s!"malformed: {w}"

/-! ## Names -/

def mpName : ModPath → Name
  | .MPfile dp => dp.foldr (fun s n => Name.str n s) .anonymous
  | .MPdot mp id => .str (mpName mp) id

/-- The position of the first declaration named `kn` in `lenv` (`lenv.length` if none). -/
def lenvIdx (lenv : GlobalDeclarations) (kn : Kername) : Nat := lenv.findIdx (·.1 == kn)

/-- The global of the constant `kn`: its position in `lenv` (which makes the name injective on
the constants of `lenv`), then its identifier for readability. -/
def constName (lenv : GlobalDeclarations) (kn : Kername) : Name :=
  .str (.num `passB.c (lenvIdx lenv kn)) kn.id

/-- The global whose partial application to no argument, `pap boxName []`, represents `□`. -/
def boxName : Name := `passB.box

/-- The entry of the program: a global without parameters whose body is the main term. -/
def mainName : Name := `passB.main

/-- The wrapper global of constructor `c` of `ind`, for partial applications: the position of the
block in `lenv`, the index of the inductive in the block, the constructor. -/
def ctorWrapName (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) : Name :=
  .num (.num (.num `passB.ctor (lenvIdx lenv ind.mutualBlockName)) ind.idx) c

/-- The impure type of every binder. -/
def tobjTy : Expr := .const `tobj []

/-! ## The compilation monad -/

/-- The source of a lifted global: the body `b` of a `λ` compiled in an environment of length `n`,
or definition `i` of the fixpoint block `mfix` compiled in an environment of length `n`. The
relation `W` between λ□env and λpure values (`PassBN/Spec.lean`) relates a closure to a `pap` of
the global lifted from its code. -/
inductive Origin where
  | lam (n : Nat) (b : LBTerm)
  | fix (n : Nat) (mfix : List (@FixDef LBTerm)) (i : Nat)
  deriving Inhabited

structure St where
  nextVar : Nat := 0
  nextFun : Nat := 0
  /-- The lifted globals produced so far. -/
  decls : Array (Decl .impure) := #[]
  /-- The source of each lifted global. -/
  origins : List (Name × Origin) := []

abbrev M := StateT St (ReaderT GlobalDeclarations (Except PassBError))

def freshVar : M FVarId := modifyGet fun s => (⟨.num `_pb s.nextVar⟩, { s with nextVar := s.nextVar + 1 })

def freshFun (hint : Name) : M Name :=
  modifyGet fun s => (.num hint s.nextFun, { s with nextFun := s.nextFun + 1 })

def emitDecl (d : Decl .impure) : M Unit := modify fun s => { s with decls := s.decls.push d }

def recordOrigin (f : Name) (o : Origin) : M Unit :=
  modify fun s => { s with origins := (f, o) :: s.origins }

def mkParam (x : FVarId) : Param .impure := { fvarId := x, binderName := `x, type := tobjTy, borrow := false }

def mkDecl (f : Name) (ps : List FVarId) (body : Code .impure) : Decl .impure :=
  { name := f, levelParams := [], type := tobjTy, params := (ps.map mkParam).toArray,
    value := .code body, inlineAttr? := none }

/-- Code with a hole for the rest of the computation. -/
abbrev Ctx := Code .impure → Code .impure

def letV (x : FVarId) (v : LetValue .impure) : Ctx :=
  fun k => .let { fvarId := x, binderName := `x, type := tobjTy, value := v } k

/-- Bind a fresh variable to a value. -/
def bindV (v : LetValue .impure) : M (Ctx × FVarId) := do
  let x ← freshVar
  return (letV x v, x)

def args (xs : List FVarId) : Array (Arg .impure) := (xs.map Arg.fvar).toArray

/-- The `CtorInfo` of constructor `c` of a constructor with `arity` object fields. -/
def ctorInfo (ind : InductiveId) (c arity : Nat) : CtorInfo :=
  { name := Name.str (Name.str (mpName ind.mutualBlockName.mp) ind.mutualBlockName.id) s!"c{c}",
    cidx := c, size := arity, usize := 0, ssize := 0 }

/-- The arity of constructor `c` of `ind` in the λ□ environment: parameters and fields. -/
def ctorArity (ind : InductiveId) (c : Nat) : M Nat := do
  match lookupCtor (← read) ind c with
  | some (mib, _, cb) => return mib.npars + cb.nargs
  | none => throw (.malformed s!"unknown constructor {c} of {repr ind}")

/-! ## Free variables -/

mutual
/-- `occ k t`: the de Bruijn index `k` is free in `t`. -/
def occ (k : Nat) : LBTerm → Bool
  | .bvar i => i == k
  | .lambda _ b => occ (k + 1) b
  | .letIn _ b0 b1 => occ k b0 || occ (k + 1) b1
  | .app f a => occ k f || occ k a
  | .construct _ _ as => occL k as
  | .case _ d brs => occ k d || occB k brs
  | .proj _ d => occ k d
  | .fix defs _ => occD (k + defs.length) defs
  | .box | .fvar _ | .const _ | .prim _ => false
def occL (k : Nat) : List LBTerm → Bool
  | [] => false
  | t :: ts => occ k t || occL k ts
def occB (k : Nat) : List (List BinderName × LBTerm) → Bool
  | [] => false
  | (ns, t) :: bs => occ (k + ns.length) t || occB k bs
def occD (k : Nat) : List (@FixDef LBTerm) → Bool
  | [] => false
  | d :: ds => occ k d.body || occD k ds
end

/-- The indices `i < n` such that `i + d` is free in `t`, in increasing order. -/
def freeAbove (n d : Nat) (t : LBTerm) : List Nat := (List.range n).filter fun i => occ (i + d) t

/-- The indices `i < n` such that `i + d` is free in a fixpoint block (bodies under `d` binders,
the fixpoints included). -/
def freeAboveD (n d : Nat) (defs : List (@FixDef LBTerm)) : List Nat :=
  (List.range n).filter fun i => occD (i + d) defs

mutual
/-- The constants that a term refers to. -/
def constsOf : LBTerm → List Kername
  | .const kn => [kn]
  | .lambda _ b => constsOf b
  | .letIn _ b0 b1 => constsOf b0 ++ constsOf b1
  | .app f a => constsOf f ++ constsOf a
  | .construct _ _ as => constsOfL as
  | .case _ d brs => constsOf d ++ constsOfB brs
  | .proj _ d => constsOf d
  | .fix defs _ => constsOfD defs
  | .box | .bvar _ | .fvar _ | .prim _ => []
def constsOfL : List LBTerm → List Kername
  | [] => []
  | t :: ts => constsOf t ++ constsOfL ts
def constsOfB : List (List BinderName × LBTerm) → List Kername
  | [] => []
  | (_, t) :: bs => constsOf t ++ constsOfB bs
def constsOfD : List (@FixDef LBTerm) → List Kername
  | [] => []
  | d :: ds => constsOf d.body ++ constsOfD ds
end

/-! ## Compilation of terms -/

/-- The result of compiling a term: a variable holding the value, or a constructor applied to
fewer arguments than its arity, not yet allocated (it becomes `ctor` when it is saturated by
further applications, and `pap` of the wrapper when it is used otherwise). -/
inductive Atom where
  | var (x : FVarId)
  | pctor (ind : InductiveId) (c arity : Nat) (xs : List FVarId)

/-- The variable of an atom: a pending constructor becomes `pap` of its wrapper (or `ctor` when
its arity is `0`). -/
def materialize : Atom → M (Ctx × FVarId)
  | .var x => return (id, x)
  | .pctor ind c arity xs => do
    if arity == 0 then
      bindV (.ctor (ctorInfo ind c 0) #[])
    else
      bindV (.pap (ctorWrapName (← read) ind c) (args xs))

/-- The value `□`. -/
def boxV : M (Ctx × FVarId) := bindV (.pap boxName #[])

/-- `n` fresh variables bound to `□`. -/
def boxes : Nat → M (Ctx × List FVarId)
  | 0 => return (id, [])
  | n + 1 => do
    let (c, x) ← boxV
    let (cs, xs) ← boxes n
    return (c ∘ cs, x :: xs)

/-- `Γ[i]` for each index `i` of `is`. -/
def lookupAll (Γ : List FVarId) (is : List Nat) : M (List FVarId) :=
  is.mapM fun i => match Γ[i]? with
    | some x => pure x
    | none => throw (.malformed s!"unbound index {i}")

/-- A dummy variable for the indices that a lifted body does not use. -/
def deadVar : FVarId := ⟨`_pb.dead⟩

/-- The environment of a lifted body: index `i` (below `n`) is `ps[j]` if `i = fvs[j]`, and
`deadVar` otherwise. -/
def liftEnv (n : Nat) (fvs : List Nat) (ps : List FVarId) : List FVarId :=
  (List.range n).map fun i => match fvs.idxOf? i with
    | some j => ps.getD j deadVar
    | none => deadVar

/-- The fixpoint values of a block inside one of its globals: `pap f_j qs` for the index of each
fixpoint (index `i` of the body is fixpoint `n - 1 - i`). -/
def fixVals (fs : List Name) (qs : List FVarId) : M (Ctx × List FVarId) := do
  let n := fs.length
  let mut c : Ctx := id
  let mut ys : List FVarId := []
  for i in List.range n do
    let f := fs.getD (n - 1 - i) .anonymous
    let (c', y) ← bindV (.pap f (args qs))
    c := c ∘ c'
    ys := ys ++ [y]
  return (c, ys)

/-- The variable of a compiled term (allocating a pending constructor). -/
def mat : Ctx × Atom → M (Ctx × FVarId)
  | (c, a) => do
    let (c', x) ← materialize a
    return (c ∘ c', x)

/-- The start of the global of a fixpoint definition: its parameters `qs` (the free variables of
the block) and `x` (the argument), the fixpoint values bound to `ys`, and the environment of the
body, `ys` followed by the free variables. -/
def fixPrelude (n : Nat) (fvs : List Nat) (fs : List Name) :
    M (List FVarId × FVarId × Ctx × List FVarId) := do
  let qs ← fvs.mapM fun _ => freshVar
  let x ← freshVar
  let (cv, ys) ← fixVals fs qs
  return (qs, x, cv, ys ++ liftEnv n fvs qs)

mutual
/-- Compile `t` in the environment `Γ`: a context and the atom holding the value of `t`. -/
def compileTerm (Γ : List FVarId) : LBTerm → M (Ctx × Atom)
  | .box => do let (c, x) ← boxV; return (c, .var x)
  | .bvar i => match Γ[i]? with
    | some x => return (id, .var x)
    | none => throw (.malformed s!"unbound index {i}")
  | .fvar _ => throw (.unsupported "fvar")
  | .prim _ => throw (.unsupported "prim (primitive integer)")
  | .lambda _ b => do
    let fvs := freeAbove Γ.length 1 b
    let us ← lookupAll Γ fvs
    let f ← freshFun `passB.lam
    recordOrigin f (.lam Γ.length b)
    let ps ← fvs.mapM fun _ => freshVar
    let x ← freshVar
    let (cb, r) ← mat (← compileTerm (x :: liftEnv Γ.length fvs ps) b)
    emitDecl (mkDecl f (ps ++ [x]) (cb (.return r)))
    let (c, y) ← bindV (.pap f (args us))
    return (c, .var y)
  | .letIn _ b0 b1 => do
    let (c0, x) ← mat (← compileTerm Γ b0)
    let (c1, a) ← compileTerm (x :: Γ) b1
    return (c0 ∘ c1, a)
  | .app f a => do
    let (cf, af) ← compileTerm Γ f
    let (ca, xa) ← mat (← compileTerm Γ a)
    match af with
    | .pctor ind c arity xs =>
      if xs.length + 1 == arity then do
        let (cc, y) ← bindV (.ctor (ctorInfo ind c arity) (args (xs ++ [xa])))
        return (cf ∘ ca ∘ cc, .var y)
      else if xs.length + 1 < arity then
        return (cf ∘ ca, .pctor ind c arity (xs ++ [xa]))
      else throw (.malformed "constructor applied to too many arguments")
    | .var xf => do
      let (cr, r) ← bindV (.fvar xf (args [xa]))
      return (cf ∘ ca ∘ cr, .var r)
  | .const kn => do
    match lookupConst (← read) kn with
    | some { cst_body := some _ } => do
      let (c, y) ← bindV (.fap (constName (← read) kn) #[])
      return (c, .var y)
    | some { cst_body := none } => throw (.unsupported s!"constant without body {repr kn}")
    | none => throw (.malformed s!"unknown constant {repr kn}")
  | .construct ind c [] => do
    let arity ← ctorArity ind c
    return (id, .pctor ind c arity [])
  | .construct _ _ (_ :: _) => throw (.unsupported "construct with block arguments")
  | .proj p d => do
    let (cd, x) ← mat (← compileTerm Γ d)
    match indIsPropAndPars (← read) p.indType with
    | some (true, _) => do let (cb, y) ← boxV; return (cd ∘ cb, .var y)
    | some (false, _) => do
      let (cp, y) ← bindV (.oproj (p.paramCount + p.fieldIdx) x)
      return (cd ∘ cp, .var y)
    | none => throw (.malformed s!"projection of an unknown inductive {repr p.indType}")
  | .case (ind, pars) d brs => do
    let (cd, x) ← mat (← compileTerm Γ d)
    match indIsPropAndPars (← read) ind with
    | some (true, pars') =>
      if pars' != pars then throw (.malformed "case: number of parameters") else
      match brs with
      | [(ns, f)] => do
        let (cb, ys) ← boxes ns.length
        let (cf, a) ← compileTerm (ys ++ Γ) f
        return (cd ∘ cb ∘ cf, a)
      | _ =>
        -- `EvalEnv` has no rule: the case is stuck in λ□env, and `unreach` is stuck in λpure.
        return (cd ∘ fun _ => .unreach tobjTy, .var deadVar)
    | some (false, pars') =>
      if pars' != pars then throw (.malformed "case: number of parameters") else do
      let j ← freshVar
      let r ← freshVar
      let alts ← compileAlts Γ ind pars x j 0 brs
      let cases : Code .impure := .cases ⟨`passB, tobjTy, x, alts.toArray⟩
      let c : Ctx := fun k => .jp (.mk j `jp #[mkParam r] tobjTy k) cases
      return (cd ∘ c, .var r)
    | none => throw (.malformed s!"case on an unknown inductive {repr ind}")
  | .fix defs idx => do
    let fvs := freeAboveD Γ.length defs.length defs
    let us ← lookupAll Γ fvs
    let fs ← defs.mapM fun _ => freshFun `passB.fix
    for (f, i) in fs.zip (List.range fs.length) do recordOrigin f (.fix Γ.length defs i)
    compileFix Γ.length fvs fs 0 defs
    match fs[idx]? with
    | some f => do let (c, y) ← bindV (.pap f (args us)); return (c, .var y)
    | none => throw (.malformed "fix: index out of range")

/-- The alternatives of a `case` on the variable `x`, from the constructor `c` on. Each projects
the fields after the `pars` parameters and ends with a jump to the join point `j`, which the caller
binds. -/
def compileAlts (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId) (c : Nat) :
    List (List BinderName × LBTerm) → M (List (Alt .impure))
  | [] => return []
  | (ns, t) :: brs => do
    let ys ← ns.mapM fun _ => freshVar
    let proj : Ctx := ((List.range ns.length).zip ys).foldr
      (fun (i, y) acc => letV y (.oproj (pars + i) x) ∘ acc) id
    let (ct, r) ← mat (← compileTerm (ys.reverse ++ Γ) t)
    let rest ← compileAlts Γ ind pars x j (c + 1) brs
    return .ctorAlt (ctorInfo ind c (pars + ns.length)) (proj (ct (.jmp j #[.fvar r]))) :: rest

/-- The globals of a fixpoint block: definition `i` onwards. `n` is the length of the enclosing
environment, `fvs` the free indices of the block, `fs` the globals of the block. -/
def compileFix (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    List (@FixDef LBTerm) → M Unit
  | [] => return ()
  | ⟨_, .lambda _ b, _⟩ :: ds => do
    let (qs, x, cv, Γ') ← fixPrelude n fvs fs
    let (cb, r) ← mat (← compileTerm (x :: Γ') b)
    emitDecl (mkDecl (fs.getD i .anonymous) (qs ++ [x]) (cv (cb (.return r))))
    compileFix n fvs fs (i + 1) ds
  | d :: ds => do
    let (qs, x, cv, Γ') ← fixPrelude n fvs fs
    let (cb, v) ← mat (← compileTerm Γ' d.body)
    let (ca, r) ← bindV (.fvar v (args [x]))
    emitDecl (mkDecl (fs.getD i .anonymous) (qs ++ [x]) (cv (cb (ca (.return r)))))
    compileFix n fvs fs (i + 1) ds
end

/-! ## Programs -/

/-- The constants of the bodies of `kns`, with `kns`. -/
def reachStep (lenv : GlobalDeclarations) (kns : List Kername) : List Kername :=
  kns.foldl (fun acc kn =>
    let refs := match lookupConst lenv kn with
      | some { cst_body := some b } => constsOf b
      | _ => []
    refs.foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) acc) kns

/-- The constants reachable from `t` (iterated `lenv.length + 1` times, enough for a fixed
point: each round that changes the list adds a constant of `lenv`). -/
def reachable (lenv : GlobalDeclarations) (t : LBTerm) : List Kername :=
  let start := (constsOf t).foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) []
  (List.range (lenv.length + 1)).foldl (fun acc _ => reachStep lenv acc) start

/-- The declaration of the global `boxName`: one parameter, and the result `pap boxName []`. -/
def boxDecl : M (Decl .impure) := do
  let x ← freshVar
  let (c, y) ← bindV (.pap boxName #[])
  return mkDecl boxName [x] (c (.return y))

/-- The wrapper global of a constructor: its arity as parameters, the `ctor` as body. -/
def wrapDecl (ind : InductiveId) (c : Nat) : M (Decl .impure) := do
  let arity ← ctorArity ind c
  let ps ← (List.range arity).mapM fun _ => freshVar
  let (cc, y) ← bindV (.ctor (ctorInfo ind c arity) (args ps))
  return mkDecl (ctorWrapName (← read) ind c) ps (cc (.return y))

/-- Compile the program `(lenv, t)`: the reachable constants, the main term as `mainName`,
`boxfn`, the lifted globals, and the wrapper of every constructor of positive arity of `lenv`
(so that every partial constructor value has its wrapper in the program). -/
def compileProgramM (t : LBTerm) : M Unit := do
  let lenv ← read
  for kn in reachable lenv t do
    match lookupConst lenv kn with
    | some { cst_body := some b } => do
      let (c, x) ← mat (← compileTerm [] b)
      emitDecl (mkDecl (constName lenv kn) [] (c (.return x)))
    | some { cst_body := none } => throw (.unsupported s!"constant without body {repr kn}")
    | none => throw (.malformed s!"unknown constant {repr kn}")
  let (c, x) ← mat (← compileTerm [] t)
  emitDecl (mkDecl mainName [] (c (.return x)))
  emitDecl (← boxDecl)
  -- the wrapper of every constructor of positive arity of `lenv`
  let mut done : List Name := []
  for (kn, d) in lenv do
    if let .inductiveDecl mib := d then
      for (oib, j) in mib.bodies.zip (List.range mib.bodies.length) do
        for c in List.range oib.ctors.length do
          let ind : InductiveId := ⟨kn, j⟩
          let n := ctorWrapName lenv ind c
          if !done.contains n && (← ctorArity ind c) != 0 then
            emitDecl (← wrapDecl ind c)
            done := n :: done

/-- The output of pass B: the λpure declarations and the source of each lifted global. -/
structure PassBOut where
  decls : Array (Decl .impure)
  origins : List (Name × Origin)

/-- Pass B with the sources of the lifted globals. -/
def passBOut (lenv : GlobalDeclarations) (t : LBTerm) : Except PassBError PassBOut :=
  (((compileProgramM t).run {}).run lenv).map fun (_, s) => ⟨s.decls, s.origins⟩

/-- The λpure declarations of a λ□ program. -/
def passBDecls (lenv : GlobalDeclarations) (t : LBTerm) : Except PassBError (Array (Decl .impure)) :=
  (passBOut lenv t).map (·.decls)

/-- The λpure program of a list of declarations (no builtin); the first declaration of a name
counts. A linear search: the kernel evaluates it (a `NameMap` orders names by `String.hash`,
which the kernel does not reduce). -/
def progOfDecls (ds : Array (Decl .impure)) : IProg where
  decl? n := ds.find? (·.name == n)
  prim? _ := none

/-- `progOfDecls` with a `NameMap`: the same lookup (the first declaration of a name). -/
def progOfDeclsFast (ds : Array (Decl .impure)) : IProg :=
  let m : NameMap (Decl .impure) := ds.foldr (fun d m => m.insert d.name d) {}
  { decl? := fun n => m.find? n, prim? := fun _ => none }

/-- Pass B: a λ□ program (environment and main term) to a λpure program whose entry is
`mainName`. -/
def passB (p : GlobalDeclarations × LBTerm) : Except PassBError IProg :=
  progOfDecls <$> passBDecls p.1 p.2

end LcnfProof.PassB
