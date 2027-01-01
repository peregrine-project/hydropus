import LeanToLambdaBox.FromLCNF
import Middle.FrontProg.EqDef
import Asm.Nat.Enc

/-!
# Which `@[extern]` definitions are compiled as Lean defines them

Lean's logic gives the meaning of an `@[extern]` definition by its Lean definition; the C function is an implementation of it. The fronts
compile the Lean definition whenever the run-time system has no own representation of the types in its signature. The rule reads
declarations and types, and names no function.

**Ordinary types** (`whyNot`). A type is ordinary data, built and matched by its constructors, unless
1. an operation of the run-time system (`AsmNat.natOps`) takes or returns it and it is not `Nat`, `Bool` or `Decidable`: the machine
   words;
2. Lean's run-time system has it (`builtinRuntimeTypes`) and it wraps a recursive type (`Array`, `ByteArray`, `FloatArray`, `String`): its
   Lean definition is a list, so the operations would have another complexity than Lean's;
3. it is built from such a type, an opaque constant or an axiom (`Float`, `Char`, `Int8`, …), or is unsafe.
So `Int`, `Task` and `Thunk` are ordinary.

**The rule** (`logical`): an `@[extern]` constant that is no operation of the run-time system is compiled as Lean defines it if it is a safe
definition or a constructor, and the types in its signature are ordinary.

**The code** (`logicalDecl`). Lean's compiler has no code for such a definition, so the LCNF translation runs on a copy without the attribute. Two
cases need more:
* a recursive definition (`Nat.trailingZeros`) has a kernel value without code; the copy has the body of the rule `f.eq_def`
  (`FrontProg/EqDef.lean`);
* the translation turns a projection from a type of the run-time system into a call of the projection function, so the code of `Task.get` would
  call `Task.get`. The code gets the projection back (`projections`). What else leads back to the definition is refused (`circular`).
A constructor needs nothing more: the eraser writes it as a constructor if it does not count as `@[extern]`.

Nothing in this file is a theorem. The rule only chooses the LCNF program; the premises of the theorems (`lcnfCheckT`, `klSimE`) are checks of that
program.
-/

open Lean Lean.Compiler.LCNF Erasure

namespace RCBDriver

/-- The operations of `natOps`, on `Nat` and on machine words. -/
def natOpName (n : Name) : Bool := AsmNat.natOps.any fun op => op.name == n

namespace ExternRule

/-- The types with an own representation: the inductive types in the signatures of `natOps`, except `Nat` and the types of results that the
run-time system returns as constructors, and except propositions. -/
def ownTypes (env : Environment) : NameSet :=
  AsmNat.natOps.foldl (init := {}) fun s op =>
    (((env.find? op.name).map (·.type.getUsedConstants)).getD #[]).foldl (init := s) fun s t =>
      match env.find? t with
      | some (.inductInfo i) => if t == ``Nat || t == ``Bool || t == ``Decidable || i.type.getForallBody.isProp then s else s.insert t
      | _ => s

/-- Why the type `t` is no ordinary data, with the type that is to blame; `none` if it is. `inside`: the search is in the fields of a type of
Lean's run-time system. -/
partial def whyNot (env : Environment) (own : NameSet) (t : Name) (inside : Option Name := none) (seen : NameSet := {}) : Option String :=
  if t == ``Nat || seen.contains t then none else
  if own.contains t then some s!"`{t}` has an own representation in the run-time system" else
  let seen := seen.insert t
  let all (e : Lean.Expr) (inside : Option Name) : Option String := e.getUsedConstants.toList.findSome? (whyNot env own · inside seen)
  match env.find? t with
  | some (.inductInfo i) =>
    if i.isUnsafe then some s!"`{t}` is unsafe" else
    match inside, i.isRec with
    | some b, true => some s!"`{b}` is defined by the recursive type `{t}`, so its operations would not have the complexity of Lean's"
    | _, _ =>
      let inside := inside <|> if builtinRuntimeTypes.contains t then some t else none
      i.ctors.findSome? fun c => (env.find? c).bind fun c => all c.type inside
  | some (.defnInfo d) => if d.type.getForallBody.isSort then all d.value inside else none
  | some (.opaqueInfo d) => if d.type.getForallBody.isSort then some s!"`{t}` is opaque" else none
  | some (.axiomInfo d) => if d.type.getForallBody.isSort then some s!"`{t}` is an axiom" else none
  | _ => none

/-- Why the `@[extern]` constant `n` is not compiled as Lean defines it; `none` if it is. -/
def refusal (env : Environment) (own : NameSet) (n : Name) : Option String :=
  if natOpName n then some "it is an operation of the run-time system" else
  match env.find? n with
  | some (.defnInfo d) =>
    if !(d.safety matches .safe) then some "it is an unsafe or a partial definition" else
    if (Compiler.getImplementedBy? env n).isSome then some "it has an `@[implemented_by]` target" else sig d.type
  | some (.ctorInfo c) => if c.isUnsafe then some "it is unsafe" else sig c.type
  | some (.opaqueInfo _) => some "it is opaque in Lean's logic"
  | some (.axiomInfo _) => some "it is an axiom"
  | _ => some "it is no definition"
where sig (e : Lean.Expr) : Option String := e.getUsedConstants.toList.findSome? (whyNot env own ·)

/-- **The rule**: the `@[extern]` constant is compiled as Lean defines it. Apply it to an environment once, for all constants. -/
def logical (env : Environment) : Name → Bool :=
  let own := ownTypes env
  fun n => isExtern env n && (refusal env own n).isNone

/-- The code with `f` applied to each `let`, which it may replace by several. -/
partial def mapLets (f : LetDecl .pure → CoreM (List (LetDecl .pure))) : Code .pure → CoreM (Code .pure)
  | .let d k => return (← f d).foldr .let (← mapLets f k)
  | .fun d k h => return .fun ⟨d.fvarId, d.binderName, d.params, d.type, ← mapLets f d.value⟩ (← mapLets f k) h
  | .jp d k => return .jp ⟨d.fvarId, d.binderName, d.params, d.type, ← mapLets f d.value⟩ (← mapLets f k)
  | .cases c => return .cases ⟨c.typeName, c.resultType, c.discr, ← c.alts.mapM fun
    | .alt n ps k h => return .alt n ps (← mapLets f k) h
    | .default k => return .default (← mapLets f k)
    | a => return a⟩
  | c => return c

/-- **The projections of the types of Lean's run-time system.** The LCNF translation makes a call of the projection function from a projection
`x.i` of such a type, or of the function that replaces it (`@[csimp]`, `@[implemented_by]`: `Thunk.fnImpl` for `Thunk.fn`), and these are defined by the extern
functions again. For each of the two names: the structure, the number of its parameters, and the index of the field. -/
def projections (env : Environment) : NameMap (Name × Nat × Nat) :=
  builtinRuntimeTypes.foldl (init := {}) fun m t =>
    match getStructureInfo? env t, env.find? t with
    | some s, some (.inductInfo iv) => s.fieldNames.toList.zipIdx.foldl (init := m) fun m (f, i) =>
      let p := (s.getProjFn? i).getD (t ++ f)
      let m := m.insert p (t, iv.numParams, i)
      let target := (Compiler.getImplementedBy? env p) <|> ((Compiler.CSimp.ext.getState env).map.find? p).map (·.toDeclName)
      match target with
      | some q => m.insert q (t, iv.numParams, i)
      | none => m
    | _, _ => m

/-- The passes of Lean's base phase that make or publish declarations. The code of a copy must stay one declaration. -/
def leftOut : List Name := [`eagerLambdaLifting, `checkTemplateVisibility, `specialize, `saveBase, `inferVisibility]

/-- **The base phase of Lean's compiler** on one declaration, in Lean's order and without the passes of `leftOut`. The code of every other
constant in the program has had these passes; without them an instance such as `⟨Nat.add⟩` stays, with an operation that has no arguments. -/
def basePasses (d : Decl .pure) : CompilerM (Decl .pure) := do
  let mut d := d
  for p in (← getPassManager).basePasses do
    if leftOut.contains p.name then continue
    if h : p.phase = .base ∧ p.phaseOut = .base then
      let run : Array (Decl .pure) → CompilerM (Array (Decl .pure)) := by
        have r := p.run
        rw [h.1, h.2] at r
        exact r
      let #[d'] ← run #[d] | throwError "the pass {p.name} makes other declarations from `{d.name}`"
      d := d'
  return d

/-- The error for a definition that is not recursive in Lean and whose code leads back to it. -/
def circularError {α : Type} (n : Name) : CoreM α :=
  throwError "`{n}` is implemented in C, and Lean's compiler replaces a function in its Lean definition by one that calls `{n}` again"

/-- **The code of the `@[extern]` definition `n` from its Lean definition**, in the base phase. -/
def logicalDecl (n : Name) : CoreM (Option (Decl .pure)) := do
  let some (.defnInfo d) := (← getEnv).find? n | return none
  let projs := projections (← getEnv)
  withoutModifyingEnv do
    let m := n ++ `_logical
    let rule ← (Middle.FrontProg.EqDef.ruleBody n).run'
    match rule with
    | .body u =>
      if u.all.length != 1 then return none
      let value := u.value.replace fun
        | .const c us => if c == u.name then some (.const m us) else none
        | _ => none
      addDecl (.mutualDefnDecl [{ u with name := m, value, all := [m] }])
    | .notRecursive => addDecl (.defnDecl { d with name := m, all := [m] })
    | .noEquation _ => return none
    let back (d : LetDecl .pure) : CoreM (List (LetDecl .pure)) := do
      let .const c _ args _ := d.value | return [d]
      let some (S, np, i) := projs.find? c | return [d]
      let some (.fvar x) := args[np]? | return [d]
      if args.size == np + 1 then return [{ d with value := .proj S i x }]
      -- the field is a function, and the projection function was applied to its arguments too
      let f : LetDecl .pure := { d with fvarId := ← mkFreshFVarId, type := anyExpr, value := .proj S i x }
      return [f, { d with value := .fvar f.fvarId (args.extract (np + 1) args.size) }]
    -- the projections come first: a pass may replace the function that calls the projection function by its code
    let decl ← (do
      let d ← toDecl m
      let .code k := d.value | return d
      basePasses (← { d with value := .code (← mapLets back k) }.internalize)).run (phase := .base)
    let .code k := decl.value | return none
    let self ← IO.mkRef false
    let k ← mapLets (fun d => do
      let .const c us args h := d.value | return [d]
      if c == n || c == m then self.set true
      return [if c == m then { d with value := .const n us args h } else d]) k
    if rule matches .notRecursive then if ← self.get then circularError n
    return some { decl with name := n, value := .code k }

/-- A component of the call graph with a definition of `logical` that is not recursive in Lean. A definition is made from older ones, so only a
replacement of Lean's compiler (`@[implemented_by]`, `@[csimp]`) can lead back to it, and the compiled program would not end. -/
def circular (env : Environment) (logical : Name → Bool) (comps : List (List Name)) : Option Name :=
  (comps.filter (·.length > 1)).findSome? (·.find? fun n => logical n && !Middle.FrontProg.EqDef.recorded env n)

/-- The error for `circular`. -/
def checkCircular (logical : Name → Bool) (comps : List (List Name)) : CoreM Unit := do
  if let some n := circular (← getEnv) logical comps then circularError n

/-- The LCNF declaration of a constant in the base phase, with the rule. -/
def fetch (logical : Name → Bool) (n : Name) : CoreM (Option (Decl .pure)) :=
  if logical n then logicalDecl n else FromLCNF.fetchDecl .base n

/-- For a message: why the constants of `names` that are `@[extern]` in Lean have no definition here. -/
def reasons (env : Environment) (names : List Name) : List String :=
  let own := ownTypes env
  names.filterMap fun n => if isExtern env n then (refusal env own n).map fun w => s!"`{n}` is implemented in C, and {w}" else none

end ExternRule

end RCBDriver
