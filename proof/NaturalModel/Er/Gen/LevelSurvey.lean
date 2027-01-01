import NaturalModel.Er.Gen.LevelKept

/-!
# The survey of the instances of real programs

For a program (a constant without level parameters of an environment) `survey` lists its declarations as blocks, runs the closures of
`LevelInst` and `LevelKept` on them, checks the order (`orderedB`), and counts. What a declaration mentions is computed once for all
programs of an environment (`Cache`). The constants of a term are collected by a walk that shares equal subterms (`collect`), since the
proofs of the library are too large as trees; `LevelTest.lean` compares it with `occsOf`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Lvl

open Lean Erasure EraseProof

/-! ## The constants and the levels of a term -/

structure Coll where
  occs : Std.HashSet Occ := {}
  /-- The levels of the sorts. -/
  sorts : Std.HashSet Level := {}

partial def collect (es : List Expr) : IO Coll := do
  let r ← IO.mkRef ({} : Coll)
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  for e in es do go r seen e
  r.get
where
  go (r : IO.Ref Coll) (seen : IO.Ref (Std.HashSet Expr)) (e : Expr) : IO Unit := do
    unless e matches .bvar _ do
      if (← seen.get).contains e then return
      seen.modify (·.insert e)
    match e with
    | .const c us => r.modify fun s => { s with occs := s.occs.insert (c, us) }
    | .sort u => r.modify fun s => { s with sorts := s.sorts.insert u }
    | .app f a => go r seen f; go r seen a
    | .lam _ A b _ | .forallE _ A b _ => go r seen A; go r seen b
    | .letE _ T v b _ => go r seen T; go r seen v; go r seen b
    | .mdata _ e | .proj _ _ e => go r seen e
    | .lit (.natVal _) => r.modify fun s => { s with occs := s.occs.insert (``Nat, .nil) }
    | .lit (.strVal _) => r.modify fun s => { s with occs := s.occs.insert (``String, .nil) }
    | .bvar _ | .fvar _ | .mvar _ => return

/-! ## Data of the declarations, computed once -/

structure Entry where
  ci : ConstantInfo
  /-- The mentions in the type and the bodies, with the values of theorems and without them. -/
  all : Mention
  noThm : Mention
  sortsAll : List Level
  sortsNoThm : List Level

structure Cache where
  entries : Std.HashMap Name Entry := {}
  nodes : Std.HashMap Name (List Nd) := {}

structure Ctx where
  env : Environment
  view : EnvView
  cfg : ErasureConfig
  o : Orc
  cache : IO.Ref Cache

def Ctx.new (env : Environment) (cfg : ErasureConfig) : IO Ctx := do
  return ⟨env, .ofEnvironment env, cfg, .kernel env, ← IO.mkRef {}⟩

variable (cx : Ctx)

/-- The term through which the eraser reads the declaration, if it is not the value. -/
def Ctx.pre (ci : ConstantInfo) : Option Expr := match ci with
  | .defnInfo _ => preDef? cx.view cx.cfg ci
  | .opaqueInfo _ => keptBody cx.view { cx.cfg with extern := .preferLogical } ci
  | _ => none

def Ctx.entry (ci : ConstantInfo) : IO Entry := do
  if let some e := (← cx.cache.get).entries[ci.name]? then return e
  let full ← collect (termsOf cx.pre ci)
  let small ← if ci matches .thmInfo _ then collect (ci.type :: .nil) else pure full
  let e : Entry := ⟨ci, ⟨ci.levelParams, full.occs.toList⟩, ⟨ci.levelParams, small.occs.toList⟩, full.sorts.toList, small.sorts.toList⟩
  cx.cache.modify fun c => { c with entries := c.entries.insert ci.name e }
  return e

def Ctx.nodesOf (ci : ConstantInfo) : IO (List Nd) := do
  if let some ns := (← cx.cache.get).nodes[ci.name]? then return ns
  let ns := match keptBody cx.view cx.cfg ci with
    | some b => nodes cx.o b
    | none => .nil
  cx.cache.modify fun c => { c with nodes := c.nodes.insert ci.name ns }
  return ns

/-! ## The blocks of a program -/

/-- The recursors of a block of inductive types, with those of its nested occurrences. -/
def recsOf (env : Environment) (all : List Name) (nested : Nat) : List Name :=
  (all.map mkRecName ++ match all with
    | T :: _ => (List.range nested).map fun i => mkRecName T |>.appendIndexAfter (i + 1)
    | .nil => .nil).filter env.contains

/-- The block of a declaration. -/
def blockNames (env : Environment) (ci : ConstantInfo) : List Name :=
  let ind (T : Name) : List Name := match env.find? T with
    | some (.inductInfo iv) => iv.all ++ iv.all.flatMap fun T => match env.find? T with
      | some (.inductInfo iv) => iv.ctors
      | _ => .nil
    | _ => T :: .nil
  match ci with
  | .inductInfo iv => ind iv.name
  | .ctorInfo cv => ind cv.induct
  | .recInfo r => match r.all.head?.bind env.find? with
    | some (.inductInfo iv) => recsOf env r.all iv.numNested
    | _ => r.name :: .nil
  | .defnInfo _ | .thmInfo _ | .opaqueInfo _ => if ci.all.contains ci.name then ci.all else ci.name :: .nil
  | .axiomInfo _ | .quotInfo _ => ci.name :: .nil

/-- The blocks that the roots reach, the newest first, by a search in depth. `thm`: also through the values of theorems. -/
partial def Ctx.blocks (thm : Bool) (roots : List Name) : IO (List (List Entry)) := do
  let done ← IO.mkRef ({} : NameSet)
  let out ← IO.mkRef ([] : List (List Entry))
  let rec go (n : Name) : IO Unit := do
    if (← done.get).contains n then return
    let some ci := cx.env.find? n | done.modify (·.insert n)
    let ns := blockNames cx.env ci
    for m in ns do done.modify (·.insert m)
    let es ← (ns.filterMap cx.env.find?).mapM cx.entry
    for e in es do
      for o in (if thm then e.all else e.noThm).occs do go o.1
    out.modify (es :: ·)
  for n in roots do go n
  out.get

def posOf (Q : Prog) : Std.HashMap Name Nat :=
  Q.zipIdx.foldl (fun t p => p.1.foldl (fun t c => t.insert c.1 p.2) t) {}

/-! ## The counts -/

structure Counts where
  name : String
  /-- The checks: the order of the three programs, no failure of the oracle. -/
  bad : List String
  /-- Declarations, instances, the largest value of a level argument and of a sort: with the values of theorems. -/
  decls : Nat
  insts : Nat
  maxArg : Nat
  maxSort : Nat
  /-- The same without the values of theorems. -/
  maxArgT : Nat
  maxSortT : Nat
  /-- The kept constants, their instances, the largest value of a level argument there. -/
  kept : Nat
  keptInsts : Nat
  maxKept : Nat
  /-- The kept constants with a body at two or more patterns. -/
  multi : List Name
  /-- Of these, those where rule 2.3 fails at a used pattern, with the heads of the proofs. -/
  fail : List (Name × List Name)
  /-- All kept constants where rule 2.3 fails at a used pattern. -/
  failAll : List Name
  /-- Those of `multi` that stay if the proofs at the pattern are erased, too. -/
  multiErased : List Name
  /-- The inductive types that are a proposition at one used pattern and data at another: among all instances, and among the kept. -/
  mixed : List Name
  mixedKept : List Name
  deriving Inhabited

/-- The largest of the levels at the values `ns`. -/
def maxAt (lps : List Name) (ns : List Nat) (us : List Level) : Nat := us.foldl (fun m u => max m (evalL lps ns u)) 0

/-- The level of the sort in which an inductive type lives. -/
def sortOf (iv : InductiveVal) : Option Level := (arityShape iv.type).map (·.2)

def mixedOf (env : Environment) (W : Insts) : List Name := W.toList.filterMap fun (c, nss) => match env.find? c with
  | some (.inductInfo iv) => match sortOf iv with
    | some u =>
      let vs := nss.map fun ns => evalL iv.levelParams ns u == 0
      if vs.contains true && vs.contains false then some c else none
    | none => none
  | _ => none

/-- The patterns of a constant in a set of instances. -/
def pats (nss : List (List Nat)) : List (List Bool) := (nss.map patOf).eraseDups

/-- The closure in which each body is read at the pattern of its instance. -/
partial def Ctx.runErased (roots : List Inst) : IO Insts := do
  let mut W : Insts := {}
  let mut todo := roots
  repeat
    match todo with
    | .nil => break
    | a :: rest =>
      todo := rest
      unless decide (In a W) do
        W := add W a
        if let some ci := cx.env.find? a.1 then
          let ns ← cx.nodesOf ci
          todo := (occsAt ci.levelParams (patOf a.2) ns).map (Occ.at ci.levelParams a.2) ++
            (if (cx.pre ci).isSome then ci.all.map (·, a.2) else .nil) ++ todo
  return W

/-- The constants that the kept positions of `n` reach. -/
partial def Ctx.keptNames (n : Name) : IO NameSet := do
  let mut done : NameSet := {}
  let mut todo := n :: .nil
  repeat
    match todo with
    | .nil => break
    | c :: rest =>
      todo := rest
      unless done.contains c do
        done := done.insert c
        if let some ci := cx.env.find? c then
          todo := (keptOccs (← cx.nodesOf ci)).map (·.1) ++ (if (cx.pre ci).isSome then ci.all else .nil) ++ todo
  return done

/-- The program of the kept positions, over the blocks `bs`. Only the declarations that the kept positions reach are walked. -/
def Ctx.keptProg (bs : List (List Entry)) (n : Name) : IO Prog := do
  let keep ← cx.keptNames n
  bs.mapM fun b => b.mapM fun e => do
    unless keep.contains e.ci.name do return (e.ci.name, ⟨e.ci.levelParams, .nil⟩)
    let ns ← cx.nodesOf e.ci
    return (e.ci.name, ⟨e.ci.levelParams, (keptOccs ns).eraseDups⟩)

/-- The kept instances of the program `n`. -/
def Ctx.keptOf (n : Name) : IO Insts := do
  return (← cx.keptProg (← cx.blocks false (n :: .nil)) n).run ((n, List.nil) :: .nil)

def survey (cx : Ctx) (label : String) (n : Name) : IO Counts := do
  let roots := (n, List.nil) :: .nil
  let mut bad : List String := .nil
  -- all constants, with the values of theorems and without them
  let bs ← cx.blocks true (n :: .nil)
  let Q : Prog := bs.map (·.map fun e => (e.ci.name, e.all))
  let pos := posOf Q
  unless orderedB (pos[·]?) Q do bad := "order (all)" :: bad
  let W := Q.run roots
  let bsT ← cx.blocks false (n :: .nil)
  let QT : Prog := bsT.map (·.map fun e => (e.ci.name, e.noThm))
  let posT := posOf QT
  unless orderedB (posT[·]?) QT do bad := "order (no proofs)" :: bad
  let WT := QT.run roots
  let maxOf (W : Insts) (bs : List (List Entry)) (f : Entry → List Level) : Nat :=
    bs.foldl (fun m b => b.foldl (fun m e => (W.getD e.ci.name .nil).foldl (fun m ns => max m (maxAt e.ci.levelParams ns (f e))) m) m) 0
  let maxArg (W : Insts) : Nat := W.fold (fun m _ nss => nss.foldl (fun m ns => ns.foldl max m) m) 0
  -- the kept positions
  let QK ← cx.keptProg bsT n
  unless orderedB (posT[·]?) QK do bad := "order (kept)" :: bad
  let WK := QK.run roots
  let WE ← cx.runErased roots
  let mut multi := .nil
  let mut fail := .nil
  let mut failAll := .nil
  let mut multiErased := .nil
  let mut kept := 0
  let mut keptInsts := 0
  for (c, nss) in WK.toList do
    let some ci := cx.env.find? c | bad := s!"unknown {c}" :: bad
    let ns ← cx.nodesOf ci
    if ns.isEmpty then continue
    kept := kept + 1
    keptInsts := keptInsts + nss.length
    for x in ns do if x.kind == .fail then bad := s!"oracle ({c}: {x.head})" :: bad
    let ps := pats nss
    let f := (ps.flatMap fun p => (badAt ci.levelParams p ns).map (·.head)).eraseDups
    unless f.isEmpty do failAll := c :: failAll
    if ps.length ≥ 2 then
      multi := c :: multi
      unless f.isEmpty do fail := (c, f) :: fail
      if (pats (WE.getD c .nil)).length ≥ 2 then multiErased := c :: multiErased
  let srt (l : List Name) := (l.toArray.qsort Name.lt).toList
  return {
    name := label, bad := bad.eraseDups
    decls := bs.foldl (fun k b => k + b.length) 0, insts := W.fold (fun k _ l => k + l.length) 0
    maxArg := maxArg W, maxSort := maxOf W bs (·.sortsAll), maxArgT := maxArg WT, maxSortT := maxOf WT bsT (·.sortsNoThm)
    kept, keptInsts, maxKept := maxArg WK
    multi := srt multi, fail := (fail.toArray.qsort fun a b => Name.lt a.1 b.1).toList, failAll := srt failAll
    multiErased := srt multiErased
    mixed := srt (mixedOf cx.env W), mixedKept := srt (mixedOf cx.env WK) }

/-- A row of the table. -/
def Counts.row (c : Counts) : String := " | ".intercalate
  [c.name, toString c.decls, toString c.insts, s!"{c.maxArg}/{c.maxSort}", s!"{c.maxArgT}/{c.maxSortT}", toString c.kept,
    toString c.keptInsts, toString c.maxKept, toString c.multi.length, toString c.multiErased.length, toString c.fail.length,
    toString c.failAll.length, toString c.mixed.length, toString c.mixedKept.length]

def Counts.info (c : Counts) : String :=
  s!"{c.name}: multi {c.multi.take 10}; fail {c.fail.take 10}; failAll {c.failAll.take 10}; mixed {c.mixed.take 10}; mixedKept {c.mixedKept}; BAD {c.bad.take 10}"

/-! ## Environments of source files -/

@[implemented_by enableInitializersExecution]
private opaque allowInitializers : BaseIO Unit

/-- The text without its `import` lines. -/
def stripImports (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").filter fun l => !l.startsWith "import ")

/-- Elaborate the files one after the other over the imports `imps`. The imports of the files are left out. -/
def envOf (imps : Array Import) (files : List System.FilePath) : IO Environment := do
  allowInitializers
  let mut env ← importModules imps {} (loadExts := true)
  for f in files do
    let ictx := Parser.mkInputContext (stripImports (← IO.FS.readFile f)) f.toString
    let (_, ps, _) ← Parser.parseHeader ictx
    let st ← Elab.IO.processCommands ictx ps (Elab.Command.mkState (env.setMainModule `Survey))
    let errs := st.commandState.messages.toList.filter (·.severity matches .error)
    unless errs.isEmpty do throw <| IO.userError s!"{f}: {← (errs.take 3).mapM (·.toString)}"
    env := st.commandState.env
  return env

/-- The programs `i`, `i + n`, `i + 2 n`, … of a list. Each row goes out at once. -/
def shard (cx : Ctx) (ps : List Name) (i n : Nat) : IO Unit := do
  for (p, j) in ps.zipIdx do
    if j % n == i then
      let t ← IO.monoMsNow
      let c ← survey cx (toString p) p
      IO.println s!"ROW {c.row}"
      IO.println s!"INFO {c.info} ({(← IO.monoMsNow) - t} ms)"
      (← IO.getStdout).flush

end NaturalModel.E4.Gen.Lvl
