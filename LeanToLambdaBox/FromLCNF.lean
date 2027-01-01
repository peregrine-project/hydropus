import LeanToLambdaBox.Erasure
import LeanToLambdaBox.Prim63

/-!
A second eraser, which reads Lean's compiler IR instead of kernel terms. `#erase_lcnf` translates
the LCNF that the compiler stored for a declaration and its dependencies, at the base or mono phase.

Base phase is the default: it is close to the output of `#erase`, and with `nat := .peano` it needs
no primitives. Mono phase adds the compiler's specialization, and it has rewritten matches on `Nat`
into arithmetic, so it needs machine `Nat`.

LCNF is in A-normal form with named variables, so the translation is direct:

| LCNF | λ□ |
|---|---|
| `let x := v; k` | `tLetIn x ⟦v⟧ ⟦k⟧` |
| `fun f ps := b; k`, `jp j ps := b; k` | `tLetIn f (λ ps. ⟦b⟧) ⟦k⟧` |
| `jmp j args`, `f args` | application |
| `cases x` | `tCase x`, with a default alternative copied to each constructor it stands for |
| `return x` | `x` |
| `unreach`, `erased`, type arguments | `□` |

A join point without parameters takes a dummy `□` argument, as `tLetIn` evaluates its value.

The call graph between declarations decides what becomes a fixpoint: each strongly connected
component is one `tFix`, because the compiler's auxiliary declarations can be mutually recursive
without being in one Lean `mutual` block.

This mode trusts Lean's compiler up to the phase it reads, including its `csimp` replacements.

A definition without compiled code, such as one tagged `@[extern]` or one the compiler implements
natively, is erased from its kernel value as `#erase` does, under the same `extern` policy, at the
base phase only. The mono phase represents some types differently from kernel terms (`Decidable` as
`Bool`, a structure with one relevant field as that field), so there such a definition is an axiom.
-/

open Lean
open Lean.Compiler.LCNF

namespace Erasure.FromLCNF

/--
The operations of the translation beyond those of `Erasure.Backend`, which gives the environment
lookups (`findConst?`, `isExtern`), fresh variables, logging and errors. The instance for `CoreM`
calls the Lean functions named in each field.
-/
class LcnfBackend (m : Type → Type) where
  /-- The inductive type of a name, or an error (`CoreM`: `getConstInfoInduct`). -/
  inductInfo : Name → m InductiveVal
  /-- Log a warning (`CoreM`: `logWarning`). -/
  warn : String → m Unit

instance : LcnfBackend CoreM where
  inductInfo := getConstInfoInduct
  warn s := logWarning s

/-- The state of the `CoreM` backend of `#erase_lcnf`. -/
structure LcnfCoreState where
  /-- The counter of fresh variables. -/
  next : Nat := 0
  /-- The `@[extern]` constants that are taken as Lean defines them: `isExtern` is false for them. -/
  logical : Name → Bool := fun _ => false

/-- The `CoreM` backend of `#erase_lcnf`: `CoreM` with a counter of fresh variables.

The variables of the stored LCNF code are `_uniq.N`, drawn from the name generator of the
compilation that stored them. A variable drawn from the name generator of the command's context
(`mkFreshFVarId`) can be equal to one of them, and then `toBvar` in `addFix` abstracts the wrong
variable (for example, a recursive call becomes a parameter). Here the fresh variables are
`_lcnf.N`, a prefix that no LCNF variable has, as `LcnfPureM` uses `_pure.N`. -/
abbrev LcnfCoreM := StateT LcnfCoreState CoreM

/-- The fresh variable `_lcnf.N` of `LcnfCoreM`. -/
def LcnfCoreM.freshFVarId : LcnfCoreM FVarId :=
  modifyGet fun s => (⟨.num `_lcnf s.next⟩, { s with next := s.next + 1 })

/-- The operations of `Erasure.Backend` at `LcnfCoreM`: those of `CoreM` (the backend of `#erase`),
except `freshFVarId`, and `isExtern` at the constants of `LcnfCoreState.logical`. -/
instance : Backend LcnfCoreM where
  findConst? n := (Backend.findConst? n : CoreM _)
  unknownConstant n := (Backend.unknownConstant n : CoreM _)
  declInfo? cfg n := (Backend.declInfo? cfg n : CoreM _)
  unsafeRecBase? := Backend.unsafeRecBase? (m := CoreM)
  freshFVarId := LcnfCoreM.freshFVarId
  instantiate1 := Backend.instantiate1 (m := CoreM)
  isErasable lctx ls e := (Backend.isErasable lctx ls e : CoreM _)
  inferType lctx ls e := (Backend.inferType lctx ls e : CoreM _)
  whnf lctx ls e := (Backend.whnf lctx ls e : CoreM _)
  isPropFormerType e := (Backend.isPropFormerType e : CoreM _)
  typeLevel lctx ls e := (Backend.typeLevel lctx ls e : CoreM _)
  casesInfo? n := (Backend.casesInfo? n : CoreM _)
  ctorArity? n := (Backend.ctorArity? n : CoreM _)
  argMask lctx ci := (Backend.argMask lctx ci : CoreM _)
  isExtern n := do
    if (← get).logical n then return false
    (Backend.isExtern n : CoreM _)
  inlineAttr? n := (Backend.inlineAttr? n : CoreM _)
  isInstance n := (Backend.isInstance n : CoreM _)
  prepare cfg e := (Backend.prepare cfg e : CoreM _)
  log s := (Backend.log s : CoreM _)
  outOfFuel site := (Backend.outOfFuel site : CoreM _)
  error msg := (Backend.error msg : CoreM _)
  fail msg := (Backend.fail msg : CoreM _)

instance : LcnfBackend LcnfCoreM where
  inductInfo n := (getConstInfoInduct n : CoreM _)
  warn s := (logWarning s : CoreM _)

/-- Run a translation at `LcnfCoreM`, with the counter of fresh variables at 0. The `@[extern]`
constants of `logical` are taken as Lean defines them. -/
def runLcnfCore {α : Type} (x : EraseT LcnfCoreM α) (cfg : ErasureConfig)
    (logical : Name → Bool := fun _ => false) : CoreM (α × ErasureState) :=
  (Erasure.run x cfg).run' { logical }

/-- The monad of the translation: the erasure traversal's monad over `LcnfCoreM`. -/
abbrev EraseM := EraseT LcnfCoreM

/-- Keep the name if it is ASCII graphic and other than `limbs`, as in `fvar_to_name`
(`Erasure.binderNameOf`; `limbs` is the binder of λ□'s encoding of a large number). -/
def binder (n : Name) : BinderName :=
  let s := n.toString
  if s.all (fun c => decide (33 <= c.toNat ∧ c.toNat < 127)) && s != "limbs" then .named s else .anon

register_option erase_lcnf.init : Bool := {
  defValue := false
  descr := "#erase_lcnf: in the base phase, read the code of the `init` stage (the output of `toDecl`, replayed) instead of the stored base phase"
}

/-- The mutual group of a declaration, as the code generator receives it (`compileDecls`). -/
def compileGroup (n : Name) : CoreM (Array Name) := do
  match (← getEnv).find? n with
  | some (.defnInfo d) => return d.all.toArray
  | some (.opaqueInfo d) => return d.all.toArray
  | _ => return #[n]

/-- The code of `n` at the `init` stage of the LCNF pipeline: the first pass of
`builtinPassManager.basePasses` (`Pass.init`, `Lean/Compiler/LCNF/Passes.lean:42`) saves, unchanged,
the output of `toDecl` on the mutual group of `n` followed by `markRecDecls`
(`PassManager.run`, `Lean/Compiler/LCNF/Main.lean`). The replay runs these two steps on the group
in the current environment, without keeping the environment changes. `toDecl` reads the
`_unsafe_rec` pre-definition of a recursive declaration (`getDeclInfo?`). A declaration for which
the code generator emits no code (`shouldGenerateCode`: matchers, `casesOn`, `@[implemented_by]`,
`@[macro_inline]`, types and proofs) has no `init` stage; for it the stored base phase is read. -/
def initDecl? (n : Name) : CoreM (Option (Decl .pure)) := do
  unless (← shouldGenerateCode n) do return ← getBaseDecl? n
  withoutModifyingEnv do
    let grp ← (← compileGroup n).filterM (shouldGenerateCode ·)
    let grp := if grp.contains n then grp else grp.push n
    let decls ← (grp.mapM toDecl).run (phase := .base)
    return (markRecDecls decls).find? (·.name == n)

def fetchDecl (phase : Phase) (n : Name) : CoreM (Option (Decl .pure)) := do
  match phase with
  | .base => if erase_lcnf.init.get (← getOptions) then initDecl? n else getBaseDecl? n
  | .mono => getMonoDecl? n
  | .impure => throwError "#erase_lcnf reads the base or mono phase"

/-- The result of `Sort u`-valued telescopes: whether the inductive may live in `Prop`.
`Level.isNeverZero` is exact on any level, normalized or not (it holds exactly when the level is
nonzero under every valuation of its parameters, `proof/LcnfProof/Total/LevelSem.lean`), and it
is a structural recursion, so that the kernel evaluates this test. -/
def mayBeProp (ind : InductiveVal) : Bool :=
  (go ind.type).isNeverZero == false
where
  go : Expr → Level
    | .forallE _ _ b _ => go b
    | .sort u => u
    | _ => .succ .zero

/-! ## Sizes of LCNF code, for the termination of the recursions on `Code .pure` -/

/-- The parameters and the code of an alternative; `#[]` for the default alternative. -/
def altParts : Alt .pure → Array (Param .pure) × Code .pure
  | .alt _ ps code _ => (ps, code)
  | .ctorAlt _ code _ => (#[], code)
  | .default code => (#[], code)

theorem sizeOf_altParts_lt (a : Alt .pure) : sizeOf (altParts a).2 < sizeOf a := by
  cases a <;> simp [altParts] <;> omega

theorem sizeOf_alt_lt {c : Cases .pure} {a : Alt .pure} (h : a ∈ c.alts) :
    sizeOf (altParts a).2 < sizeOf c := by
  have h1 := Array.sizeOf_lt_of_mem h
  have h2 := sizeOf_altParts_lt a
  cases c
  simp [Cases.alts] at h1 ⊢
  omega

theorem sizeOf_funDecl_value (d : FunDecl .pure) : sizeOf d.value < sizeOf d := by
  cases d; simp [FunDecl.value]; omega

theorem sizeOf_funDecl_pos (d : FunDecl .pure) : 0 < sizeOf d := by
  cases d; simp; omega

/-- The termination proofs of the recursions on `Code .pure`. -/
macro "lcnf_decreasing" : tactic => `(tactic| first
  | exact Nat.lt_succ_self _
  | ((try simp_wf); omega)
  | (have := sizeOf_funDecl_value ‹FunDecl .pure›; (try simp_wf); omega)
  | (have := sizeOf_funDecl_pos ‹FunDecl .pure›; (try simp_wf); omega)
  | (have := sizeOf_alt_lt ‹_ ∈ Cases.alts _›; (try simp_wf); omega))

/-! ## The call graph -/

/-- The axioms of the split of a literal above `machineMaxLiteral` (`natLitM`). -/
def litDeps (machine : Bool) (n : Nat) (acc : NameSet) : NameSet :=
  if machine && decide (machineMaxLiteral < n) then (acc.insert ``Nat.add).insert ``Nat.shiftLeft
  else acc

/-- The constants that a let value mentions, added to `acc`: a constant other than a constructor,
the axioms of a large `Nat` literal (`litDeps`), and `T.ofNat` for a literal of a fixed-width type
`T` (`fixedLit` translates it as `T.ofNat n`, so `T.ofNat` is a component of its own). -/
def letValueDeps (machine : Bool) (find? : Name → Option ConstantInfo) :
    LetValue .pure → NameSet → NameSet
  | .const n _ _ _, acc =>
    match find? n with
    | some (.ctorInfo _) => if machine && n == ``Nat.succ then acc.insert ``Nat.add else acc
    | _ => acc.insert n
  | .lit (.nat n), acc => litDeps machine n acc
  | .lit (.uint8 v), acc => (litDeps machine v.toNat acc).insert ``UInt8.ofNat
  | .lit (.uint16 v), acc => (litDeps machine v.toNat acc).insert ``UInt16.ofNat
  | .lit (.uint32 v), acc => (litDeps machine v.toNat acc).insert ``UInt32.ofNat
  | .lit (.uint64 v), acc => (litDeps machine v.toNat acc).insert ``UInt64.ofNat
  | .lit (.usize v), acc => (litDeps machine v.toNat acc).insert ``USize.ofNat
  | _, acc => acc

/-- The constants that the code mentions, added to `acc`; `find?` is the environment's lookup.
`intCtors` is `ErasureConfig.intCtors`: a case on `Int` then needs no constant (it is a case on
the constructors), else the constants of the sign test. -/
def codeDeps (machine : Bool) (find? : Name → Option ConstantInfo) (intCtors : Bool) :
    Code .pure → NameSet → NameSet
  | .let d k, acc => codeDeps machine find? intCtors k (letValueDeps machine find? d.value acc)
  | .fun d k _, acc | .jp d k, acc =>
    codeDeps machine find? intCtors k (codeDeps machine find? intCtors d.value acc)
  | .cases c, acc =>
    let acc :=
      if !machine then acc
      else if c.typeName == ``Nat then (acc.insert ``Nat.beq).insert ``Nat.sub
      else if c.typeName == ``Int && !intCtors then
        ((acc.insert ``Nat.ble).insert ``Int.neg).insert ``Nat.add
      else acc
    c.alts.attach.foldl (init := acc) fun acc ⟨alt, h⟩ =>
      if alt matches .ctorAlt .. then acc else codeDeps machine find? intCtors (altParts alt).2 acc
  | _, acc => acc
termination_by c => sizeOf c
decreasing_by all_goals lcnf_decreasing

structure Node where
  /-- `none` for a declaration without compiled code, which becomes an axiom. -/
  decl : Option (Decl .pure)
  deps : Array Name

/-- The declarations reachable from `root`, where `fetch` gives the LCNF declaration of a constant. -/
partial def gatherGraphBy (fetch : Name → CoreM (Option (Decl .pure))) (machine : Bool) (root : Name)
    (intCtors : Bool := false) : CoreM (Std.HashMap Name Node) := do
  let env ← getEnv
  let rec go (n : Name) (g : Std.HashMap Name Node) : CoreM (Std.HashMap Name Node) := do
    if g.contains n then return g
    let decl? ← fetch n
    let node : Node ← match decl? with
      | some d =>
        match d.value with
        | .code c => pure { decl := some d, deps := (codeDeps machine env.find? intCtors c {}).toArray }
        | .extern _ => pure { decl := none, deps := #[] }
      | none => pure { decl := none, deps := #[] }
    node.deps.foldlM (init := g.insert n node) fun g m => go m g
  go root {}

/-- The declarations reachable from `root`, with the code that Lean's compiler has for them. -/
def gatherGraph (phase : Phase) (machine : Bool) (root : Name) (intCtors : Bool := false) :
    CoreM (Std.HashMap Name Node) :=
  gatherGraphBy (fetchDecl phase) machine root intCtors

structure TarjanState where
  next : Nat := 0
  index : Std.HashMap Name Nat := {}
  low : Std.HashMap Name Nat := {}
  stack : List Name := []
  onStack : Std.HashSet Name := {}
  /-- The components found so far, latest first; each comes after those it depends on. -/
  comps : List (List Name) := []

/-- The strongly connected components of the graph, dependencies first. -/
partial def components (g : Std.HashMap Name Node) (root : Name) : List (List Name) :=
  let rec visit (n : Name) (s : TarjanState) : TarjanState := Id.run do
    let mut s := { s with
      next := s.next + 1, index := s.index.insert n s.next, low := s.low.insert n s.next,
      stack := n :: s.stack, onStack := s.onStack.insert n }
    for m in (g[n]?.map (·.deps)).getD #[] do
      if !s.index.contains m then
        s := visit m s
        s := { s with low := s.low.insert n (min s.low[n]! s.low[m]!) }
      else if s.onStack.contains m then
        s := { s with low := s.low.insert n (min s.low[n]! s.index[m]!) }
    if s.low[n]! == s.index[n]! then
      let (comp, rest) := s.stack.splitAt (s.stack.idxOf n + 1)
      s := { s with
        stack := rest, comps := comp :: s.comps,
        onStack := comp.foldl Std.HashSet.erase s.onStack }
    return s
  (visit root {}).comps.reverse

/-! ## Terms -/

def argTerm : Arg .pure → LBTerm
  | .fvar x => .fvar x
  | _ => .box

def mkApps (f : LBTerm) (args : Array LBTerm) : LBTerm := args.foldl .app f

def lambdas (params : Array (Param .pure)) (body : LBTerm) : LBTerm :=
  params.foldr (fun p b => .lambda (binder p.binderName) (abstract p.fvarId b)) body

section Translation

variable {m : Type → Type} [Monad m] [Backend m] [LcnfBackend m]

def knOf (fix : Std.HashMap Name FVarId) (n : Name) : EraseT m LBTerm := do
  if let some x := fix[n]? then return .fvar x
  match (← get).constants[n]? with
  | some kn => return .const kn
  | none => Backend.error (m := m) s!"#erase_lcnf: {n} has no translation yet"

def primInt (n : Nat) : EraseT m LBTerm := do
  match primIntOfNat? n with
  | some t => return t
  | none => Backend.error (m := m) s!"Nat literal {n} not representable as a 63-bit signed integer."

/-- A `Nat` literal under `nat := .machine`: the `primInt` of a literal up to `machineMaxLiteral`;
above it, the kernel front's split (`natLimbSplit`): `Nat.add (Nat.shiftLeft hi 62) lo` with
`hi = n >>> 62` (split again if it is above the bound) and `lo = n % 2 ^ 62`, over the axioms
`Nat.add` and `Nat.shiftLeft` (`letValueDeps` adds them to the call graph). -/
def natLitM (fix : Std.HashMap Name FVarId) (n : Nat) : EraseT m LBTerm :=
  if h : n ≤ machineMaxLiteral then primInt n
  else do
    let add ← knOf fix ``Nat.add
    let shl ← knOf fix ``Nat.shiftLeft
    let hi ← natLitM fix (n >>> natLimbBits)
    let k ← primInt natLimbBits
    let lo ← primInt (n % 2 ^ natLimbBits)
    return .app (.app add (.app (.app shl hi) k)) lo
termination_by n
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (by unfold machineMaxLiteral at h; omega) (by unfold natLimbBits; decide)

def natLit (fix : Std.HashMap Name FVarId) (n : Nat) : EraseT m LBTerm := do
  match (← read).config.nat with
  | .machine => natLitM fix n
  | .peano =>
    let (indid, _) ← register_inductive (← LcnfBackend.inductInfo (m := m) ``Nat)
    return n.fold (init := .construct indid 0 []) fun _ _ t => .app (.construct indid 1 []) t
  | .peanoLit =>
    -- BENCH4: the axiom `Nat.lit_<n>`, realised by the backend
    discard <| register_inductive (← LcnfBackend.inductInfo (m := m) ``Nat)
    let c := natLitName n
    unless (← get).constants.contains c do addAxiom c
    return .const (toKername c)

/-- A constructor application. The arguments include the parameters, as in `#erase`. -/
def ctorTerm (fix : Std.HashMap Name FVarId) (info : ConstructorVal) (args : Array LBTerm)
    : EraseT m LBTerm := do
  let (indid, masks) ← register_inductive (← LcnfBackend.inductInfo (m := m) info.induct)
  if (← Backend.isExtern (m := m) info.name) && (← read).config.extern == .preferAxiom then
    return mkApps (.const (toKername info.name)) args
  if (← read).config.nat matches .machine then
    if info.name == ``Nat.zero then return ← primInt 0
    if info.name == ``Nat.succ then
      return .app (.app (← knOf fix ``Nat.add) args[0]!) (← primInt 1)
  let params := args[:info.numParams].toArray
  let fields := args[info.numParams:info.numParams + info.numFields].toArray
  let extra := args[info.numParams + info.numFields:].toArray
  return mkApps (.construct indid info.cidx []) (params ++ filter masks[info.cidx]! fields ++ extra)

/-- A literal of a fixed-width type (`UInt8`…`UInt64`, `USize`; BENCH4): the λ□ term of
`T.ofNat n`, where `T.ofNat` is translated as the base phase translates a constant without
compiled code (`addComponent`): through `#erase`'s `get_constant_kername`, under the `extern`
policy (an axiom under `.preferAxiom`, the kernel definition under `.preferLogical`). The literal's
value `v` satisfies `v = T.ofNat v.toNat`, since `v.toNat < T.size` (for `USize`, on the platform
of the export). -/
def fixedLit (fix : Std.HashMap Name FVarId) (ofNat : Name) (n : Nat) : EraseT m LBTerm := do
  let kn ← get_constant_kername (m := m) travFuel ofNat
  return .app (.const kn) (← natLit fix n)

def letValueTerm (fix : Std.HashMap Name FVarId) : LetValue .pure → EraseT m LBTerm
  | .lit (.nat n) => natLit fix n
  | .lit (.uint8 v) => fixedLit fix ``UInt8.ofNat v.toNat
  | .lit (.uint16 v) => fixedLit fix ``UInt16.ofNat v.toNat
  | .lit (.uint32 v) => fixedLit fix ``UInt32.ofNat v.toNat
  | .lit (.uint64 v) => fixedLit fix ``UInt64.ofNat v.toNat
  | .lit (.usize v) => fixedLit fix ``USize.ofNat v.toNat
  | .lit (.str _) => do
    -- λ□ here has no strings, and the standard library's panic messages reach most programs.
    LcnfBackend.warn (m := m) "#erase_lcnf: a string literal is erased to □"
    return .box
  | .erased => return .box
  | .proj s i x _ => do
    let ind ← LcnfBackend.inductInfo (m := m) s
    let (indid, masks) ← register_inductive ind
    let fieldIdx := masks[0]![:i].toArray.count .keep
    return .proj { indType := indid, paramCount := ind.numParams, fieldIdx } (.fvar x)
  | .const n _ args _ => do
    let args := args.map argTerm
    match ← Backend.findConst? (m := m) n with
    | some (.ctorInfo info) => ctorTerm fix info args
    | _ => return mkApps (← knOf fix n) args
  | .fvar f args => return mkApps (.fvar f) (args.map argTerm)
  | _ => Backend.error (m := m) "#erase_lcnf: impure value in pure code"

/-- The alternative of a constructor, with a proof that it is one of the alternatives; the default
alternative if there is none. -/
def altFor (c : Cases .pure) (ctor : Name) : Option {a : Alt .pure // a ∈ c.alts} :=
  c.alts.attach.find? (fun a => match a.1 with
      | .alt n _ _ _ => n == ctor
      | _ => false)
    |>.orElse fun _ => c.alts.attach.find? (fun a => match a.1 with
      | .default _ => true
      | _ => false)

mutual
  def funTerm (fix : Std.HashMap Name FVarId) (d : FunDecl .pure) (k : Code .pure)
      : EraseT m LBTerm := do
    let body ← codeTerm fix d.value
    -- A join point without parameters must not run when it is bound.
    let value := if d.params.isEmpty then .lambda .anon body else lambdas d.params body
    return .letIn (binder d.binderName) value (abstract d.fvarId (← codeTerm fix k))
  termination_by 2 * (sizeOf d + sizeOf k) + 1
  decreasing_by all_goals lcnf_decreasing

  def codeTerm (fix : Std.HashMap Name FVarId) : Code .pure → EraseT m LBTerm
    | .let d k => do
      return .letIn (binder d.binderName) (← letValueTerm fix d.value)
        (abstract d.fvarId (← codeTerm fix k))
    | .fun d k _ | .jp d k => funTerm fix d k
    | .jmp j args =>
      return if args.isEmpty then .app (.fvar j) .box else mkApps (.fvar j) (args.map argTerm)
    | .cases c => casesTerm fix c
    | .return x => return .fvar x
    | .unreach _ => return .box
    | _ => Backend.error (m := m) "#erase_lcnf: impure code"
  termination_by c => 2 * sizeOf c
  decreasing_by all_goals lcnf_decreasing

  /-- A branch that binds `field` to the value of `val` around the alternative. -/
  def withValue (fix : Std.HashMap Name FVarId) (c : Cases .pure)
      (alt : Option {a : Alt .pure // a ∈ c.alts}) (val : LBTerm) : EraseT m LBTerm := do
    match alt with
    | some ⟨a, _h⟩ =>
      let ps := (altParts a).1
      if hp : ps.size = 1 then
        let p := ps[0]
        return .letIn (binder p.binderName) val (abstract p.fvarId (← codeTerm fix (altParts a).2))
      else codeTerm fix (altParts a).2
    | none => return .box
  termination_by 2 * sizeOf c
  decreasing_by all_goals lcnf_decreasing

  def casesTerm (fix : Std.HashMap Name FVarId) (c : Cases .pure) : EraseT m LBTerm := do
    let ind ← LcnfBackend.inductInfo (m := m) c.typeName
    let d : LBTerm := .fvar c.discr
    let cfg := (← read).config
    let machine := cfg.nat matches .machine
    let boolId : EraseT m InductiveId := do
      return (← register_inductive (← LcnfBackend.inductInfo (m := m) ``Bool)).1
    if machine && c.typeName == ``Nat then
      let zero ← withValue fix c (altFor c ``Nat.zero) .box
      let sub1 := .app (.app (← knOf fix ``Nat.sub) d) (← primInt 1)
      let succ ← withValue fix c (altFor c ``Nat.succ) sub1
      let cond := .app (.app (← knOf fix ``Nat.beq) d) (← primInt 0)
      return .case ((← boolId), 0) cond [([], succ), ([], zero)]
    -- `ErasureConfig.intCtors`: a case on `Int` is a case on its constructors, as below.
    if machine && c.typeName == ``Int && !cfg.intCtors then
      let ofNat ← withValue fix c (altFor c ``Int.ofNat) d
      let succ := .app (.app (← knOf fix ``Nat.add) d) (← primInt 1)
      let negSucc ← withValue fix c (altFor c ``Int.negSucc) (.app (← knOf fix ``Int.neg) succ)
      let cond := .app (.app (← knOf fix ``Nat.ble) (← primInt 0)) d
      return .case ((← boolId), 0) cond [([], negSucc), ([], ofNat)]
    /- As in `#erase`: a `case` on □ reduces only on a propositional inductive, and one declaration
    of `PUnit` serves every level. So the only constructor of a type that may be a Prop is reduced
    here, giving □ to each field. -/
    if mayBeProp ind && ind.numCtors == 1 then
      return ← match altFor c ind.ctors[0]! with
        | some ⟨a, _h⟩ => do
          let body ← codeTerm fix (altParts a).2
          return (altParts a).1.foldr (fun p b => .letIn .anon .box (abstract p.fvarId b)) body
        | none => pure .box
    let (indid, masks) ← register_inductive ind
    let mut branches := #[]
    for ctor in ind.ctors, mask in masks do
      let kept := mask.count .keep
      let branch ← match altFor c ctor with
        | none => pure (List.replicate kept BinderName.anon, LBTerm.box)
        | some ⟨a, _h⟩ => do
          let ps := (altParts a).1
          if ps.isEmpty then
            pure (List.replicate kept BinderName.anon, ← codeTerm fix (altParts a).2)
          else
            -- An erased field stays out of the binders, and its variable is □.
            let body ← codeTerm fix (altParts a).2
            let body := (ps.zip mask).foldr (init := body) fun (p, r) b =>
              if r == .erase then .letIn .anon .box (abstract p.fvarId b) else b
            let bound := filter mask ps
            let body := bound.toList.reverse.zipIdx.foldl (init := body) fun b (p, i) =>
              toBvar p.fvarId i b
            pure (bound.toList.map (binder ·.binderName), body)
      branches := branches.push branch
    return .case (indid, ind.numParams) d branches.toList
  termination_by 2 * sizeOf c + 1
  decreasing_by all_goals lcnf_decreasing
end

/-! ## Declarations -/

def declBody (fix : Std.HashMap Name FVarId) (d : Decl .pure) : EraseT m LBTerm := do
  match d.value with
  | .code c => return lambdas d.params (← codeTerm fix c)
  | .extern _ => Backend.error (m := m) s!"#erase_lcnf: {d.name} has no code"

def addComponent (phase : Phase) (g : Std.HashMap Name Node) (comp : List Name) : EraseT m Unit := do
  let isRec := match comp with
    | [n] => (g[n]?.map (·.deps.contains n)).getD false
    | _ => true
  match comp with
  | [n] =>
    if (← get).constants.contains n then return
    match (g[n]?.bind (·.decl)) with
    | none =>
      -- A constructor marked `@[extern]` is added by `register_inductive`.
      -- A definition without compiled code, such as `Nat.add`, which the compiler implements
      -- natively, is erased from its kernel value as `#erase` does, under the same `extern` policy.
      -- Not at the mono phase: there the callers expect mono's types, e.g. a `Bool` where the
      -- kernel value of `Nat.decEq` builds a `Decidable`.
      if phase matches .base &&
          (← Backend.findConst? (m := m) n).any (·.hasValue (allowOpaque := true)) then
        discard <| get_constant_kername (m := m) travFuel n
      else
        Backend.log (m := m) s!"No compiled code for {n}, emitting axiom."
        addAxiom n
    | some d =>
      if !isRec then
        let t ← declBody {} d
        let kn := toKername n
        modify fun s => { s with
          constants := s.constants.insert n kn,
          gdecls := s.gdecls.cons (kn, .constantDecl ⟨some t⟩) }
        return
      addFix [n]
  | _ => addFix comp
where
  addFix (names : List Name) : EraseT m Unit := do
    let ids ← names.mapM fun _ => Backend.freshFVarId (m := m)
    let fix := Std.HashMap.ofList (names.zip ids)
    let defs : List (@FixDef LBTerm) ← names.mapM fun n => do
      let some d := g[n]?.bind (·.decl)
        | Backend.error (m := m) s!"#erase_lcnf: {n} is recursive but has no code"
      if d.params.isEmpty then
        Backend.error (m := m) s!"#erase_lcnf: {n} is recursive without parameters"
      let mut body ← declBody fix d
      for (x, i) in ids.reverse.zipIdx do
        body := toBvar x i body
      return { name := .named n.toString, body }
    for (n, i) in names.zipIdx do
      let kn := toKername n
      modify fun s => { s with
        constants := s.constants.insert n kn,
        gdecls := s.gdecls.cons (kn, .constantDecl ⟨some (.fix defs i)⟩) }

end Translation

/-- The translation of the constant `name`, where `fetch` gives the LCNF declaration of a constant and
the `@[extern]` constants of `logical` are taken as Lean defines them. -/
def eraseDeclBy (fetch : Name → CoreM (Option (Decl .pure))) (logical : Name → Bool) (name : Name)
    (phase : Phase) (cfg : ErasureConfig) : CoreM Program := do
  let machine := cfg.nat matches .machine
  let g ← gatherGraphBy fetch machine name cfg.intCtors
  let (t, s) ← runLcnfCore (do
      for comp in components g name do
        addComponent phase g comp
      knOf {} name) cfg logical
  return .untyped s.gdecls (some t)

def eraseDecl (name : Name) (phase : Phase) (cfg : ErasureConfig) : CoreM Program :=
  eraseDeclBy (fetchDecl phase) (fun _ => false) name phase cfg

/-! ## The command -/

syntax (name := eraselcnfstx) "#erase_lcnf" (&" mono")? ppSpace term (ppSpace "config" term)?
  (ppSpace "to" ppSpace str)? (ppSpace "mli" ppSpace str)? : command

@[command_elab eraselcnfstx]
def eraseLcnfElab : Elab.Command.CommandElab
  | `(command| #erase_lcnf $[mono%$mono?]? $t:term $[config $cfg?:term]? $[to $path?:str]? $[mli $mli?:str]?) =>
    Elab.Command.liftTermElabM do
      let e ← Elab.Term.elabTerm t (expectedType? := .none)
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let e ← Lean.instantiateMVars e
      let cfg : ErasureConfig ← match cfg? with
        | .none => pure {}
        | .some cfg => unsafe Elab.Term.evalTerm ErasureConfig (.const ``Erasure.ErasureConfig []) cfg
      -- LCNF exists for declarations: an arbitrary term becomes one.
      let e ← if e.isConst then pure e else Meta.mkAuxDefinitionFor (← mkFreshUserName `_erase_target) e
      let .const name _ := e.getAppFn
        | throwError "#erase_lcnf: the term has free variables"
      let phase : Phase := if mono?.isSome then .mono else .base
      let p ← eraseDecl name phase cfg
      let p := if cfg.realize == .prim63 then Prim63.realizeProgram p else p
      let s := p |> Serialize.to_sexpr |>.toString
      -- The compiler has already inlined what it would inline, so the attribute file is empty.
      let c : AttributesConfig :=
        { inlinings := [], constRemappings := [], indRemappings := [], cstrReorders := [], customAttributes := [] }
      match path? with
      | .some path =>
        IO.FS.writeFile path.getString s
        IO.FS.writeFile (path.getString ++ ".inlinings") (c |> Serialize.to_sexpr |>.toString)
      | .none => logInfo s
      if let some mliPath := mli? then
        IO.FS.writeFile mliPath.getString (← gen_mli (← Meta.inferType e))
  | _ => Elab.throwUnsupportedSyntax

end Erasure.FromLCNF
