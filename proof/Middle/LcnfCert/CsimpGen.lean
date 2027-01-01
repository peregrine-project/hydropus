import Middle.LcnfCert.Csimp
import Middle.Inline.Hyd.LcnfMode
import Middle.LcnfCert.Search
import Middle.FrontProg.EqDef

/-!
# The replaced program and the proof of its equation

`replace f` makes, from the `@[csimp]` theorems of the environment, the program with the replacements and a proof that it is equal to `f`.
Nothing here is trusted: `repl?` (`Csimp.lean`) checks the result, and `addDecl` the added declarations.

* For each definition `c` below `f` whose value has a function with a `@[csimp]` theorem, or a definition that has a copy: a copy
  `c._repl` with the other functions in it, and the theorem `c._repl_eq : @c = @c._repl`, by congruence: the value is a function of the
  constants that change. So a replacement under a binder or inside a recursive definition needs nothing special.
* The compiled form of a recursive definition (`_unsafe_rec`), from which the kernel front makes its fixpoint, is copied as well.
* Which functions: those whose target the LCNF program calls (`all := false`), or all. A function that the LCNF declaration of `c` still
  calls stays in `c`.
-/

open Lean Meta Erasure Middle.FrontProg.Closed Middle.Inline.Hyd

namespace LcnfGen.CsimpGen

local notation "[]" => List.nil

abbrev Expr := Lean.Expr

def copyName (n : Name) : Name := n ++ `_repl
def eqName (n : Name) : Name := n ++ `_repl_eq

/-- The definition of which `n` is a copy. -/
def origName (n : Name) : Name := match n with
  | .str p "_repl" => p
  | _ => n

/-- A name and its prefixes. -/
def prefixes : Name → NameSet → NameSet
  | .anonymous, s => s
  | .str p x, s => prefixes p (s.insert (.str p x))
  | .num p i, s => prefixes p (s.insert (.num p i))

/-- The functions of which the LCNF function `c` may be a part: the prefixes of the function that it specialises, also without the prefix of a
private name (the loop of `Nat.repeatTR` is private). -/
def partOf (c : Name) (s : NameSet) : NameSet :=
  let b := Search.baseName c
  prefixes (privateToUserName b) (prefixes b s)

/-- What stands for a constant: another constant with the same level parameters, and the theorem `@old = @new`. -/
structure Repl where
  new : Name
  thm : Name

/-- Do the definitions below `todo` use `src`? -/
def reaches (env : Environment) (src : Name) (todo : List Name) (seen : NameSet) : Nat → Bool
  | 0 => true
  | f + 1 => match todo with
    | [] => false
    | n :: rest =>
      if n == src then true else if seen.contains n then reaches env src rest seen f else
      let us := ((env.find? n).bind (·.value? (allowOpaque := true))).map (·.getUsedConstants.toList) |>.getD []
      reaches env src (us ++ rest) (seen.insert n) f

/-- The theorems of `@[csimp]` for the functions that satisfy `p`; not those whose target uses the function itself. -/
def csimpRepls (env : Environment) (names : List Name) (p : Name → Bool) : NameMap Repl :=
  let m := (Lean.Compiler.CSimp.ext.getState env).map
  names.foldl (init := {}) fun r n => match m.find? n with
    | some e => if p e.toDeclName && !reaches env n (e.toDeclName :: []) {} 20000 then r.insert n ⟨e.toDeclName, e.thmName⟩ else r
    | none => r

/-- The proof of `@c.{us} = @new.{us}` from the theorem. -/
def eqProof (r : Repl) (c : Name) (us : List Level) : MetaM Expr := do
  let info ← getConstInfo r.thm
  -- the level parameters of the theorem in the order of the constant
  let some (_, lhs, _) := info.type.eq? | throwError "{r.thm} is not an equation"
  let .const c' ls := lhs.getAppFn | throwError "{r.thm} is not about a constant"
  unless c' == c && lhs.isConst do throwError "{r.thm} is not about the constant {c}"
  let sub := info.levelParams.map fun p => match (ls.zip us).find? (·.1 == .param p) with
    | some (_, u) => u
    | none => .param p
  return .const r.thm sub

/-- The constants that change in `v`, each once. -/
def changing (m : NameMap Repl) (keep : Name → Bool) (v : Expr) : List (Name × List Level) :=
  let (_, r) := (go v).run ({}, #[])
  r.2.toList
where
  go (e : Expr) : StateM (Std.HashSet Expr × Array (Name × List Level)) Unit := do
    if (← get).1.contains e then return
    modify fun (s, a) => (s.insert e, a)
    match e with
    | .const n us => if m.contains n && !keep n then
        unless (← get).2.contains (n, us) do modify fun (s, a) => (s, a.push (n, us))
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ e | .proj _ _ e => go e
    | _ => pure ()

/-- `v` with the new constants. -/
def swap (m : NameMap Repl) (keep : Name → Bool) (v : Expr) : Expr := v.replace fun
  | .const n us => if keep n then none else (m.find? n).map fun r => .const r.new us
  | _ => none

/-- The type without the default values: `optParam T v` is `T`, up to `rfl`. -/
partial def dropOpt (e : Expr) : Expr := e.replace fun
  | .app (.app (.const ``optParam _) t) _ => some (dropOpt t)
  | _ => none

/-- `congrArg f p`, also for a function whose result type depends on the argument only in the default value of another argument
(`stop : optParam Nat as.size`). It throws if the type depends in another way. -/
def congrArg' (f p : Expr) : MetaM Expr := do
  let some (A, a, a') := (← instantiateMVars (← inferType p)).eq? | throwError "no equation"
  let .forallE _ _ b _ ← whnf (← inferType f) | throwError "no function"
  let B := dropOpt b
  if B.hasLooseBVars then throwError "the type depends on the part that changes"
  return mkAppN (.const ``congrArg ((← getLevel A) :: (← getLevel B) :: [])) #[A, B, a, a', f, p]

/-- A proof of `v = swap v`, one constant after the other. -/
def swapProof (m : NameMap Repl) (cs : List (Name × List Level)) (v : Expr) : MetaM Expr := do
  let mut v := v
  let mut pf ← mkEqRefl v
  let mut first := true
  for (n, us) in cs do
    let some r := m.find? n | continue
    let old : Expr := .const n us
    let b := v.replace fun e => if e == old then some (.fvar ⟨`_x⟩) else none
    let T ← inferType old
    let f : Expr := .lam `x T (b.abstract #[.fvar ⟨`_x⟩]) .default
    let p ← congrArg' f (← eqProof r n us)
    let v' := b.replaceFVar (.fvar ⟨`_x⟩) (.const r.new us)
    pf ← if first then pure p else mkEqTrans pf p
    first := false
    v := v'
  return pf

/-- A proof of `v = swap v` along the structure of `v`, `none` if nothing changes. The types of the steps have no redex, so the type checker
compares them without computing the program. Where a type depends on the part that changes, `swapProof` is used. -/
partial def congProof (m : NameMap Repl) (keep : Name → Bool) (v : Expr) : MetaM (Option Expr) := do
  let new := swap m keep v
  if new == v then return none
  let whole := do return some (← swapProof m (changing m keep v) v)
  match v with
  | .const n us => match m.find? n with
    | some r => return some (← eqProof r n us)
    | none => return none
  | .mdata _ e => congProof m keep e
  | .app f a =>
    -- where the type of `f` changes (`@ite T c` and the instance for `c`), the step is made at a larger application
    let some pf ← (try some <$> congProof m keep f catch _ => pure none) | whole
    let some pa ← (try some <$> congProof m keep a catch _ => pure none) | whole
    match pa with
    | none => match pf with
      | some pf => return some (← mkAppM ``congrFun #[pf, a]) -- `mkCongrFun` makes a redex of two such steps
      | none => whole
    | some pa =>
      let .forallE _ _ b _ ← whnf (← inferType f) | whole
      if (dropOpt b).hasLooseBVars then whole else match pf with
        | none => return some (← congrArg' f pa)
        | some pf => if b.hasLooseBVars then whole else return some (← mkCongr pf pa)
  | .lam x t b bi =>
    if swap m keep t != t then whole else
    withLocalDecl x bi t fun y => do
      let some p ← congProof m keep (b.instantiate1 y) | whole
      -- the two functions are given, so that no redex comes into the type
      let T ← inferType y
      let bT ← inferType (b.instantiate1 y)
      let .lam _ _ b' _ := new | whole
      let g ← mkLambdaFVars #[y] (b'.instantiate1 y)
      let u ← getLevel T
      let w ← getLevel bT
      return some (mkAppN (.const ``funext (u :: w :: [])) #[T, ← mkLambdaFVars #[y] bT, v, g, ← mkLambdaFVars #[y] p])
  | _ => whole

/-- The copies for the definitions `order` (oldest first). `calls c`: the calls of the LCNF declaration of `c`. The names that could not be
copied are returned. -/
def addCopies (calls : Name → List Name) (order : Array Name) (m0 : NameMap Repl) : MetaM (NameMap Repl × Array (Name × String)) := do
  let mut m := m0
  let mut bad := #[]
  for c in order do
    let some (.defnInfo d) := (← getEnv).find? c | continue
    if m.contains c then continue
    let keep (n : Name) : Bool := m0.contains n && (calls c).contains n && !(calls c).contains ((m.find? n).map (·.new) |>.getD .anonymous)
    let pre := (← getEnv).find? (Compiler.mkUnsafeRecName c)
    let cs := changing m keep d.value
    let cs' := (pre.bind (·.value?)).map (changing m keep) |>.getD []
    if cs.isEmpty && cs'.isEmpty then continue
    let saved ← getEnv
    try
      let us := d.levelParams.map Level.param
      let new := copyName c
      addDecl (.defnDecl { d with name := new, value := swap m keep d.value, all := new :: [] })
      let pf ← match ← congProof m keep d.value with
        | some p => pure p
        | none => mkEqRefl d.value
      let ty ← mkEq (.const c us) (.const new us)
      addDecl (.thmDecl { name := eqName c, levelParams := d.levelParams, type := ty, value := pf })
      if let some (.defnInfo u) := pre then
        let un := Compiler.mkUnsafeRecName new
        let v := (swap m keep u.value).replace fun
          | .const n ls => if n == u.name || n == c then some (.const un ls) else none
          | _ => none
        addDecl (.mutualDefnDecl ({ u with name := un, value := v, all := un :: [] } :: []))
      m := m.insert c ⟨new, eqName c⟩
    catch ex =>
      setEnv saved
      bad := bad.push (c, ← ex.toMessageData.toString)
  return (m, bad)

/-! ## The definitions of a program

`srcVisit` of `LcnfMode.lean` gives the names of the source, with those that only proofs reach: the typed environment types the proofs. Here
only what computes gets a copy. -/

/-- The constants of a declaration's type and of its value, unless it is a theorem, and of its `_unsafe_rec` version, without itself. -/
def codeDeps (env : Environment) (ci : ConstantInfo) : List Name :=
  let pre : List Name := match env.find? (Compiler.mkUnsafeRecName ci.name) with
    | some u => ((u.value?.map (·.getUsedConstants.toList)).getD []).map fun c => (Compiler.isUnsafeRecName? c).getD c
    | none => []
  let value : List Name := match ci with
    | .thmInfo _ => []
    | _ => ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []
  (ci.type.getUsedConstants.toList ++ value ++ pre).filter (· != ci.name)

/-- The closure of a constant, oldest first, without what only proofs reach. -/
partial def codeVisit (env : Environment) (n : Name) : StateM (NameSet × Array Name) Unit := do
  let n := (blockOf env n).getD n
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  match env.find? n with
  | some (.inductInfo iv) =>
    let members : List Name := iv.name :: iv.ctors ++ mkRecName iv.name :: []
    for m in members do
      if let some ci := env.find? m then
        for d in codeDeps env ci do
          if !members.contains d then codeVisit env d
    modify fun (s, a) => (s, ((a.push iv.name).append iv.ctors.reverse.toArray).push (mkRecName iv.name))
  | some ci =>
    for d in codeDeps env ci do codeVisit env d
    modify fun (s, a) => (s, a.push n)
  | none => pure ()

/-! ## The compiled form of a recursive definition

Lean leaves `f._unsafe_rec` for most recursive definitions, not for `List.length`, `List.map`, `List.set`, `List.foldr` and others that
`@[csimp]` replaces. Without it the kernel front goes through the kernel value (`brecOn`), which is no fixpoint in λ□. The rule of
`FrontProg/EqDef.lean` makes the form from the theorem `f.eq_def`. The source semantics continues a call through that form only at all its
arguments, so a function that the program uses with fewer stays as it is. -/

/-- The names below `f`, oldest first. -/
def below (env : Environment) (f : Name) : List Name :=
  let ((), (_, order)) := (codeVisit env f).run ({}, #[])
  order.toList

/-- The function that Lean's compiler puts for `n` (`@[csimp]`), if it has as many level parameters. -/
def target? (env : Environment) (n : Name) : Option Name := do
  let e ← (Lean.Compiler.CSimp.ext.getState env).map.find? n
  guard ((env.find? n).map (·.levelParams.length) == (env.find? e.toDeclName).map (·.levelParams.length))
  return e.toDeclName

/-- The names below `f` and below the `@[csimp]` targets of these, oldest first. -/
def belowT (env : Environment) (f : Name) : List Name :=
  (go 6 f (#[], {})).1.toList
where
  go : Nat → Name → Array Name × NameSet → Array Name × NameSet
    | 0, _, s => s
    | k + 1, f, s => (below env f).foldl (init := s) fun s c =>
      if s.2.contains c then s else
      let s := match target? env c with
        | some t => if s.2.contains t then s else go k t (s.1, s.2.insert c)
        | none => s
      if s.1.contains c then s else (s.1.push c, s.2.insert c)

/-- The definitions that the builtins of the tables compute with. The tables are about their λ□ terms, so these stay as they are. -/
def belowBuiltins (env : Environment) : NameSet :=
  go 100000 (LcnfProof.builtinNames.flatMap fun b => used b) {}
where
  /-- the definitions in the value; theorems are not computed -/
  used (n : Name) : List Name := match env.find? n with
    | some (.defnInfo d) => d.value.getUsedConstants.toList
    | _ => []
  go : Nat → List Name → NameSet → NameSet
    | 0, _, s => s
    | _, [], s => s
    | k + 1, n :: ns, s => if s.contains n then go k ns s else go k (used n ++ ns) (s.insert n)

/-- Add the compiled forms for the recursive definitions below `f` that have none, but not for those in `avoid`. The names of these
definitions are returned. -/
def addRecs (f : Name) (avoid : NameSet) : MetaM (List Name) := do
  let start ← getEnv
  let mut done : List Name := []
  let mut tried : NameSet := avoid
  for _ in List.range 20 do
    let mut changed := false
    for n in belowT (← getEnv) f do
      if tried.contains n then continue
      tried := tried.insert n
      let some (.defnInfo d) := (← getEnv).find? n | continue
      if ((← getEnv).find? (Compiler.mkUnsafeRecName n)).isSome || d.all.length != 1 then continue
      if let .body u ← Middle.FrontProg.EqDef.ruleBody n then
        let saved ← getEnv
        try
          addDecl (.mutualDefnDecl (u :: []))
          done := n :: done
          changed := true
        catch _ => setEnv saved
    unless changed do break
  let env ← getEnv
  let under := (Middle.FrontProg.EqDef.unsaturated (EnvView.ofEnvironment env) { nat := .peano, extern := .preferLogical } (belowT env f)
    (.const f [] :: [])).filter done.contains
  if under.isEmpty then return done
  -- once more without these
  setEnv start
  let avoid := under.foldl (·.insert ·) avoid
  let mut again : List Name := []
  for n in done.reverse do
    if avoid.contains n then continue
    if let .body u ← Middle.FrontProg.EqDef.ruleBody n then
      try
        addDecl (.mutualDefnDecl (u :: []))
        again := n :: again
      catch _ => pure ()
  return again

/-- The constants below `ns`, oldest first, also those that only proofs reach (the typed environment types the proofs), with `funext` as an
axiom after `Eq`: its proof in Lean needs `Quot` (see `Csimp.lean`). -/
def orderOf (env : Environment) (ns : List Name) : Array Name :=
  let ((), (_, order)) := (ns.forM (srcVisit env)).run (({} : NameSet).insert ``funext, #[])
  let uses := order.any fun n => match env.find? n with
    | some ci => ci.type.getUsedConstants.contains ``funext || ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.contains ``funext)).getD false
    | none => false
  if uses then order.flatMap fun n => if n == ``Eq.rec then #[n, ``funext] else #[n] else order

/-- `funext` as an axiom. -/
def funextAx : ConstantInfo → ConstantInfo
  | .thmInfo t => if t.name == ``funext then .axiomInfo { t with isUnsafe := false } else .thmInfo t
  | ci => ci

/-- The replaced program of `f`, with the source of the front: the user's term is `e₀`, `pf` the proof of `e₀ = s.e`. -/
structure Replaced where
  s : FrontSrc
  e₀ : Expr
  pf : Expr
  /-- the functions replaced by a theorem -/
  used : List (Name × Name)
  /-- the definitions that have no copy, with the reason -/
  bad : Array (Name × String)

/-- **The replaced program**, `none` if nothing changes. The environment has the copies afterwards. `ds`: the names of the LCNF declarations with
the calls in their code. -/
def replace (f : Name) (ds : List (Name × List Name)) (all : Bool) : MetaM (Option Replaced) := do
  let env ← getEnv
  let ((), (_, order)) := (codeVisit env f).run ({}, #[])
  -- a target may be inlined, and then the program calls only its loop: the prefixes of a called name count as called
  let called : NameSet := ds.foldl (init := {}) fun s (n, cs) => (n :: cs).foldl (fun s c => partOf c s) s
  let sources := (order.toList.flatMap fun c => (((env.find? c).bind (·.value?)).map (·.getUsedConstants.toList)).getD []).eraseDups
  let m0 := csimpRepls env sources fun t => all || called.contains t
  if m0.isEmpty then return none
  let tbl : Std.HashMap Name (List Name) := ds.foldl (fun t (n, cs) => t.insert n cs) {}
  let (m, bad) ← addCopies (fun c => tbl.getD c []) order m0
  let some r := m.find? f |
    if bad.isEmpty then return none
    throwError "no copy of {f}: {bad.toList.map fun (c, why) => m!"{c}: {why}"}"
  let env' ← getEnv
  let order' := orderOf env' (r.new :: ``Eq :: r.thm :: [])
  let view0 := EnvView.ofEnvironment env'
  let view : EnvView := { view0 with
    find? := fun n => (view0.find? n).map funextAx
    isExtern := fun n => view0.isExtern (origName n)
    inlineAttr? := fun n => view0.inlineAttr? (origName n)
    implementedBy? := fun n => view0.implementedBy? (origName n) }
  return some {
    s := ⟨order'.toList.reverse,view, { nat := .peano, extern := .preferLogical }, .const r.new []⟩
    e₀ := .const f [], pf := .const r.thm []
    used := m0.toList.map fun (n, r) => (n, r.new)
    bad }

/-! ## The hypotheses of `lcnf_pure_repl`, computed -/

open Middle.HeadlineL Middle.LcnfSim Middle.AllProg Front.Lcnf NaturalModel.AdeqUni.Eval in
/-- `LcnfPure.run` with the builder that has quotients (`adeqGenD`). -/
def runD {x : AllInL} {bo : Middle.Red.BoxOpts} (b : LcnfPure x bo) (fs : List Nat) (chk : GlobalDeclarations → LBTerm → LcnfProg → Bool) :
    Except String {o : LcnfRun chk x bo // o.ds = b.ds ∧ natDeclB x.s.P = true} :=
  if hN : natDeclB x.s.P = true then
    match adeqGenD fs x.s with
    | .error e => .error s!"adeqGenD: {e}"
    | .ok a =>
      match he : Pipeline.frontCompile a.1.front with
      | .error _ => .error "frontCompile"
      | .ok (lenvE, tb) =>
        if hr : chk lenvE tb x.p.toProg = true then
          .ok ⟨⟨a, lenvE, tb, b.F, b.lenv, b.main, b.pq', b.out, .front he, b.checked, b.compiled, b.bridge, b.passes, b.frontOK,
            b.natOK, b.passB, hr⟩, rfl, hN⟩
        else .error "chk: the kernel front's program and the LCNF program are not related"
  else .error "natDeclB"

open Middle.HeadlineL Middle.LcnfSim Middle.AllProg in
/-- **The premises of `lcnf_pure_repl` for the user's term `e₀`**: a run of the LCNF route with the replaced program, and the equation. -/
def replRun {x : AllInL} {bo : Middle.Red.BoxOpts} (b : LcnfPure x bo) (fs : List Nat) (c : PCert) (e₀ pf : Expr) :
    Except String ((o : LcnfRun (certB c) x bo) × ReplOK o.a.1 e₀) :=
  match runD b fs (certB c) with
  | .error e => .error e
  | .ok ⟨o, _⟩ => match repl? fs o.a.1 o.a.2.2.2.2.2 e₀ pf with
    | .error e => .error s!"repl?: {e}"
    | .ok R => .ok ⟨o, R⟩

end LcnfGen.CsimpGen
