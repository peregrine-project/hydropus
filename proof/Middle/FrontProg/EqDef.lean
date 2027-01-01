import LeanToLambdaBox.Erasure.Entry
import Middle.Feat.Rec.WFCheck

/-!
# The compiled body of a recursive definition is the right-hand side of `f.eq_def`

The front erases a recursive definition `f` through a compiled body, which `Erasure.preDef?` reads from the
view at the key `f._unsafe_rec`. This file fills that slot by one rule, for a definition of any module:

  the body of `f` is `λ xs, rhs`, where Lean's theorem `f.eq_def` states `∀ xs, f xs = rhs`.

There is no list of names, and Lean's own companions of definitions are not read (`viewWith`): the body does
not depend on whether Lean's compiler left one. `ruleBody` makes the entry of the slot and checks it against
the statement of the kernel-checked theorem (`Feat.Rec.WFCheck.eqStmtB`, sound by `eqStmtB_sound`). Where Lean
gives no equation the slot stays empty, the definition goes through its kernel value, and `ruleBody` says why.

The end theorems take no premise about the source of a body. What they ask of it is checked on the data of
each program: `PreDefsOK` (its type and constants) and `SrcConv` (each call converts to the body).

Counterpart: none.
-/

open Lean Meta Elab Command Erasure

namespace Middle.FrontProg.EqDef

open Feat.Rec.WFCheck (bvarsDesc lamCount eqStmtB thmB)

/-- The body `λ xs, rhs` of the statement `∀ xs, f xs = rhs`, after `k` binders. `none` if the left-hand side is
not `f` at the variables in order. -/
def bodyOfEq (f : Expr) : Nat → Expr → Option Expr
  | k, .forallE n t b bi => (bodyOfEq f (k + 1) b).map (.lam n t · bi)
  | k, .app (.app (.app (.const ``Eq _) _) lhs) rhs =>
    if lhs == mkAppN f (bvarsDesc k).toArray then some rhs else none
  | _, _ => none

/-- The definitions that Lean's elaborator defined together with `d`, by its own records; `d.all` for a
definition without a record. -/
def blockOf (env : Environment) (d : DefinitionVal) : List Name :=
  let b := match Elab.Structural.eqnInfoExt.find? env d.name, Elab.WF.eqnInfoExt.find? env d.name,
      Elab.PartialFixpoint.eqnInfoExt.find? env d.name with
    | some i, _, _ => i.declNames.toList
    | _, some i, _ => i.declNames.toList
    | _, _, some i => i.declNames.toList
    | _, _, _ => d.all
  if b.contains d.name then b else d.name :: b

/-- Lean recorded `f` as a recursive definition. -/
def recorded (env : Environment) (f : Name) : Bool :=
  (Elab.Structural.eqnInfoExt.find? env f).isSome || (Elab.WF.eqnInfoExt.find? env f).isSome ||
    (Elab.PartialFixpoint.eqnInfoExt.find? env f).isSome

/-- The members of the recursive block of `f`, if Lean packed them into one function `g` (recursion by a relation, more than
one member): the value of `f` is then a call of `g`, and `g` recurs. -/
def packedIn (env : Environment) (f : Name) : Option Name :=
  match Elab.WF.eqnInfoExt.find? env f with
  | some i => if i.declNames.size == 1 then none else some i.declNameNonRec
  | none => none

/-- `g` is the function into which Lean packed a mutual block. Lean names it under the first member, and proves its equation
`g.eq_def`. -/
def isPacked (env : Environment) (g : Name) : Bool := packedIn env g.getPrefix == some g

/-- What the rule gives for a constant. -/
inductive Outcome where
  /-- The entry of the slot `f._unsafe_rec`. -/
  | body (u : DefinitionVal)
  /-- No recursive definition: its kernel value is its body. -/
  | notRecursive
  /-- A recursive definition without an equation of the expected form. -/
  | noEquation (reason : String)

/-- The copies that the η step made (`Own/Prog.lean`). The copy of a recursive definition is no recursive
definition in Lean's records; the η step proves its theorem `eq_def` from the one of the original. -/
initialize etaCopyExt : TagDeclarationExtension ← mkTagDeclarationExtension

/-- The theorem `f.eq_def` of a recursive definition: Lean's, made on demand, also for a packed mutual block; for a copy of
the η step, the theorem of that name which the step proved. A theorem `f.eq_def` of another origin is not read: Lean reserves
the name for most definitions, but a user can state one for a matcher. -/
def eqDefName? (f : Name) : MetaM (Option Name) := do
  let env ← getEnv
  if recorded env f then
    if let some eq ← getUnfoldEqnFor? f (nonRec := false) then return some eq
  let n := Name.str f "eq_def"
  if etaCopyExt.isTagged env f || isPacked env f then
    if let some (.thmInfo _) := env.find? n then return some n
  return none

/-- **The rule.** The entry of the slot `f._unsafe_rec`: the right-hand side of `f.eq_def`, with the members of
the block of `f` renamed to their slots, as a `partial` definition of the type of `f` (the form of the
companions that Lean's compiler makes). It is checked against the statement of the theorem. -/
def ruleBody (f : Name) : MetaM Outcome := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? f | return .notRecursive
  unless d.safety matches .safe do return .notRecursive
  -- a member of a packed block is no recursive function: its value calls the packed one
  if (packedIn env f).isSome then return .notRecursive
  let eq? ← tryCatchRuntimeEx (do return Except.ok (← eqDefName? f))
    (fun ex => do return .error (← ex.toMessageData.toString))
  match eq? with
  | .error msg => return .noEquation s!"Lean fails to make the equation: {msg}"
  | .ok none => return if recorded env f then .noEquation "Lean gives no equation" else .notRecursive
  | .ok (some eq) =>
    let t ← getConstInfo eq
    unless t.levelParams.length == d.levelParams.length do
      return .noEquation s!"{eq} has other universe parameters"
    let lvls := d.levelParams.map Level.param
    let fc : Expr := .const f lvls
    let ty := t.type.instantiateLevelParams t.levelParams lvls
    let some body := bodyOfEq fc 0 ty | return .noEquation s!"{eq} is not of the form `f xs = rhs`"
    let block := blockOf env d
    -- the test of `preDef?`: it does not look into types, so a function that recurs only below a `∀` (it
    -- computes a type) keeps its kernel value
    unless block.length != 1 || nameOccurs f body do return .notRecursive
    let value := body.replace fun
      | .const c us => if block.contains c then some (.const (Compiler.mkUnsafeRecName c) us) else none
      | _ => none
    -- the check: the theorem states the body that `preDef?` will read from the slot
    let raw := renameUnsafeRec value
    unless eqStmtB (thmB (EnvView.ofEnvironment (← getEnv))) fc 0 (lamCount raw) ty raw do
      return .noEquation s!"{eq} does not state the body of the slot"
    return .body { name := Compiler.mkUnsafeRecName f, levelParams := d.levelParams, type := d.type, value,
                   hints := .opaque, safety := .partial, all := block.map Compiler.mkUnsafeRecName }

/-- The bodies of the rule for the constants met so far. -/
structure Bodies where
  bodies : NameMap DefinitionVal := {}
  tried : NameSet := {}
  /-- The recursive definitions without a body, with the reason. -/
  missing : Array (Name × String) := #[]

/-- `e` as an arity `Π x₁…xₙ, Sort u`, where Lean's kernel reduces it to one, with `Prop` for a sort that is zero under every assignment. `i` is the
number of the variables of `lctx`. -/
partial def arityOf? (env : Environment) (lctx : LocalContext) (i : Nat) : Expr → Option Expr
  | .sort u => some (.sort (if u.normalize == .zero then .zero else u))
  | .forallE n t b bi =>
    let x : FVarId := ⟨.num `_arity i⟩
    (arityOf? env (lctx.mkLocalDecl x n t bi) (i + 1) (b.instantiate1 (.fvar x))).map fun b => .forallE n t (b.abstract #[.fvar x]) bi
  | e => match Kernel.whnf env lctx e with
    | .ok e' => if e'.isSort || e'.isForall then arityOf? env lctx i e' else none
    | .error _ => none

/-- The inductive type with its type as an arity (`abbrev Ty := Type`, `inductive A : Ty`). Lean's kernel reads the sort and the indices from the reduced
type, and records the type as the user wrote it. -/
def withArity (env : Environment) (iv : InductiveVal) : InductiveVal :=
  match sortDecided iv with
  | .ok _ => iv
  | .error _ => match arityOf? env {} 0 iv.type with
    | some t => { iv with type := t }
    | none => iv

/-- The view of an environment in which the slot `f._unsafe_rec` of a definition `f` holds the body of the
rule, if there is one, and nothing else: Lean's companion of a definition is not read. The companion of
another constant (a `partial def` is an opaque) stays, since the fragment test refuses the constant by it.

`all` is the list of the constants that the user declared together. For a definition, a theorem or an opaque constant it is a record only: Lean's
kernel holds each alone, and the value mentions older constants. So a member without a body is alone in the view (`alone`). The type of an inductive type
is an arity (`withArity`). -/
def viewWith (env : Environment) (bodies : NameMap DefinitionVal) : EnvView :=
  let v := EnvView.ofEnvironment env
  let alone : ConstantInfo → ConstantInfo
    | .defnInfo d => if bodies.contains (Compiler.mkUnsafeRecName d.name) then .defnInfo d else .defnInfo { d with all := [d.name] }
    | .thmInfo t => .thmInfo { t with all := [t.name] }
    | .opaqueInfo o => .opaqueInfo { o with all := [o.name] }
    | .inductInfo iv => .inductInfo (withArity env iv)
    | ci => ci
  { v with find? := fun n => match Compiler.isUnsafeRecName? n with
      | some f => match env.find? f with
        | some (.defnInfo _) => (bodies.find? n).map .defnInfo
        | _ => v.find? n
      | none => (v.find? n).map alone }

/-- Apply the rule to the names not tried yet. The flag: a body was added. -/
def Bodies.extend (b : Bodies) (names : List Name) : MetaM (Bodies × Bool) := do
  let mut b := b
  let mut changed := false
  for n in names do
    if b.tried.contains n then continue
    b := { b with tried := b.tried.insert n }
    match ← ruleBody n with
    | .body u => b := { b with bodies := b.bodies.insert u.name u }; changed := true
    | .notRecursive => pure ()
    | .noEquation r => b := { b with missing := b.missing.push (n, r) }
  return (b, changed)

/-- The bodies of the rule for the closure that `collect` computes over a view: the closure is computed
again while new bodies add names to it. -/
partial def closeBodies (collect : EnvView → List Name) (b : Bodies := {}) : MetaM Bodies := do
  let (b', changed) ← b.extend (collect (viewWith (← getEnv) b.bodies))
  if changed then closeBodies collect b' else return b'

/-! ## Uses with too few arguments

The source semantics continues a call with a compiled body only at all the arguments of the body
(`SrcEval.deltaRec`); a definition with a body has no δ and is no atom. A program that uses `f` with fewer
arguments, as Lean's instance `⟨List.append⟩` of `++` does, has a source value through the kernel value of `f`
and none through its body. The η step (`Own/Prog.lean`) removes such uses. -/

/-- `e`, applied to `n` arguments, uses `c` with fewer than `k` arguments. -/
def usedUnder (c : Name) (k : Nat) : Nat → Expr → Bool
  | n, .const c' _ => c' == c && n < k
  | n, .app f a => usedUnder c k (n + 1) f || usedUnder c k 0 a
  | _, .lam _ _ b _ => usedUnder c k 0 b
  | _, .letE _ _ v b _ => usedUnder c k 0 v || usedUnder c k 0 b
  | n, .mdata _ e => usedUnder c k n e
  | _, .proj _ _ e => usedUnder c k 0 e
  | _, _ => false

/-- The functions with a body that the definitions `names`, their bodies, or the terms `roots` (the main term)
use with too few arguments. A function that the configuration makes an axiom (`@[extern]`) has no rule of
evaluation through its body, and is left out. A body may use its own function so (`let h := f n; h m + h 0`). -/
def unsaturated (view : EnvView) (cfg : ErasureConfig) (names : List Name) (roots : List Expr := []) :
    List Name :=
  let vals := roots ++ names.flatMap fun n =>
    [n, Compiler.mkUnsafeRecName n].filterMap fun m => match view.find? m with
      | some (.defnInfo d) => some (renameUnsafeRec d.value)
      | _ => none
  names.filter fun f =>
    match view.find? f, view.find? (Compiler.mkUnsafeRecName f) with
    | some ci, some (.defnInfo u) =>
      !axiomatized view cfg ci && vals.any (usedUnder f (lamCount u.value) 0)
    | _, _ => false

/-- `#eq_def_body f₁ f₂ …`: what the rule gives for each name. -/
elab "#eq_def_body " fs:ident* : command => liftTermElabM do
  let mut lines := #[]
  for f in fs do
    let n ← realizeGlobalConstNoOverload f
    match ← ruleBody n with
    | .body u => lines := lines.push m!"{n}: {u.value}"
    | .notRecursive => lines := lines.push m!"{n}: not recursive"
    | .noEquation r => lines := lines.push m!"{n}: no body: {r}"
  logInfo (MessageData.joinSep lines.toList "\n")

end Middle.FrontProg.EqDef
