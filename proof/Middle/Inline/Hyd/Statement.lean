import Middle.Inline.Hyd.PrepSource
import Middle.Inline.Hyd.PropAx

/-!
# Theorems enter a program by their statement

A theorem is erased, so a compiled program never needs its proof. The typed environment has the proof of each theorem that is `thmInfo` in the
program, and it refuses some proofs that Lean's kernel accepts: Metalean has no `Acc.rec`, no nested types, and `Quot` in another universe.

**The rule** (`byStatement`). One pass over the program, the oldest declaration first, builds the typed environment.

* A theorem whose proof is refused becomes an axiom with Lean's statement. This holds too if the proof mentions a declaration that is refused, and if it
  needs too many declarations of its own (`proofMax`): one use of `omega` needs a thousand, and to check them takes minutes. A theorem that is too large by
  itself does not count for a proof that mentions it (`planOf`), so an axiom is as close to the large proof as possible.
  The semantics evaluates a proof in the field of a constructor, as in `Decidable.intro`. An axiom is a value there only if its statement is an evident proposition, and a theorem always is.
  So where the statement `S` of the theorem `t` is not evident (`Bool.Reflects b p`, `¬ p`, `a < b`), `t` stays a theorem, and its proof is the axiom `t._stated : S`. No more is assumed.
  The axiom has another name if a declaration `t._stated` exists (`Prep.statedName?`), and if the environment refuses this form, `t` is an axiom itself.
* An inductive proposition that is refused becomes axioms: the type, its constructors and its recursor, with Lean's types.
* Another declaration that is refused, or that mentions a refused one in its type or value, is refused. What only proofs mention that are axioms now is
  no longer in the program, so such a declaration does not matter.

There is no list of names, and each declaration is tried once with its value and at most once without it. The rule reads the whole program, so it
covers the theorems that a `match` or an instance of `Decidable` mentions.

**What an end theorem assumes then.** It speaks about the program with these axioms: its typed environment has each of them as a constant of its
statement. Its conclusion on the text does not need them to be true, but a run in the semantics of the theorem starts from this program. Lean's kernel
has checked the proofs. `UserSource.axioms` lists the axioms.

Nothing in this file is trusted: the result is a source, and the checks of the end theorems read it.
-/

open Lean Erasure EraseProof
open Middle.FrontProg.Closed
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.MachineEnv EraseProof.MachineEnv.Lazy

namespace Middle.Inline.Hyd.Statement

/-- The name of a theorem that the command made of a proof in the body of a function (`Repl.asTheorem`). -/
def isCarried (n : Name) : Bool := (`_hydropus_carried).isPrefixOf n

/-- The entry is a theorem that can enter by its statement. One that the command made of a part of a function counts as this part of the definition did: it is always tried, at the fuels
of definitions, and it is never an axiom. -/
def isTheorem : List ConstantInfo → Bool
  | [.thmInfo t] => !isCarried t.name
  | _ => false

/-- The entries of a program, the newest first: a declaration, or a block of inductive types with their constructors and recursors, or the four constants
of quotients. -/
partial def entries : List ConstantInfo → List (List ConstantInfo)
  | [] => List.nil
  | ci :: rest =>
    let P := List.cons ci rest
    let n := match ci, rest with
      | .recInfo _, _ => match splitCtors rest with
        | ⟨(_, .inductInfo _ :: P'), _⟩ => P.length - P'.length
        | _ => match splitBlock P with
          | some ⟨(_, P'), _⟩ => P.length - P'.length
          | none => 1
      | .quotInfo _, .quotInfo _ :: .quotInfo _ :: .quotInfo _ :: _ => 4
      | _, _ => 1
    List.cons (P.take (max n 1)) (entries (P.drop (max n 1)))

/-- A program with its typed environment, and with the equations of the operations on `Nat` that are checked. Each is checked once: for each declaration anew it took most of the time
of a program with machine words. -/
abbrev Built := (P : List ConstantInfo) × GEnvK P

/-- A step with the equations that are checked already. -/
def Built.next {Q : List ConstantInfo} (g : Built) (r : Except String (GEnv Q))
    (h : ∀ {g'}, r = .ok g' → EraseProof.MachineEnv.Arith.Ext g.2.1.E g.2.1.B g'.E g'.B) : Except String Built :=
  (withOps g.2 r h).map fun g' => ⟨_, g'⟩

/-- One entry more, at the fuels `fs`, by the steps of `Prep.buildC`. `new` has the new values of the step after the user's program. -/
def stepEntry (new : Name → Option Lean.Expr) (fs : List Nat) (g : Built) (entry : List ConstantInfo) : Except String Built :=
  match entry with
  | .recInfo rv :: rest => match splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: _), _⟩ =>
      if hN : iv.name = ``Nat ∧ cvs.length = 2 then
        firstOk (fun f => g.next (stepNat (SlowW.wOff + f) g.2.1 ⟨iv, cvs, rv⟩ hN.2) ext_stepBlockW) fs
      else firstOk (fun f => g.next (stepBlock (SlowW.wOff + f) g.2.1 ⟨iv, cvs, rv⟩) ext_stepBlockW) fs
    | _ => match splitBlock entry with
      | some ⟨(ds, _), _⟩ => firstOk (fun f => g.next (stepBlockM (SlowW.wOff + f) g.2.1 ds) ext_stepBlockM) fs
      | none => .error s!"recursor {rv.name}: not at the head of a block of inductive types"
  | [.quotInfo qi, .quotInfo ql, .quotInfo qm, .quotInfo qt] =>
    firstOk (fun f => g.next (stepQuot (SlowW.wOff + f) g.2.1 qi ql qm qt) ext_stepQuot) fs
  | [.defnInfo v] => match new v.name with
    | some _ => (firstOk (Prep.stepDefC (Prep.valOf new) g.2.1 g.2.2 v) fs).map fun g' => ⟨_, g'.1, g.2.2.next opsPar g'.2.2 g'.1.hwf⟩
    | none => firstOk (fun f => g.next (stepDeclK g.2.1 g.2.2 (.defnInfo v) f) ext_stepDecl) fs
  | [ci] => firstOk (fun f => g.next (stepDeclK g.2.1 g.2.2 ci f) ext_stepDecl) fs
  | _ => .error "an entry of another form"

/-- What the pass has found so far. -/
structure State where
  built : Built := ⟨List.nil, ⟨_, _, _, .nil, .nil⟩, .new opsPar .nil⟩
  /-- The refused declarations, with the reason. -/
  bad : NameMap String := {}
  /-- The theorems and the inductive propositions that are axioms. -/
  axs : Array Name := #[]
  /-- The theorems among them that are axioms themselves, since the environment refuses the form with an axiom as the proof (`Prep.hideThm`). -/
  plain : List Name := List.nil

/-- The constants of the value of `ci`, of its new value and of its compiled body. -/
def valueConsts (view : EnvView) (new : Name → Option Lean.Expr) (ci : ConstantInfo) : List Name :=
  let slot := Compiler.mkUnsafeRecName ci.name
  let body : List Name := match ci with
    | .defnInfo _ => (((view.find? slot).bind (·.value?)).toList ++ (new slot).toList).flatMap (·.getUsedConstants.toList)
    | _ => List.nil
  ((ci.value? (allowOpaque := true)).toList ++ (new ci.name).toList).flatMap (·.getUsedConstants.toList) ++
    body.map fun c => (Compiler.isUnsafeRecName? c).getD c

/-- A constant without its value, as `Prep.hideDecls` gives it: the entries, the oldest first. A theorem that is no value as an axiom stays one, after the axiom that is its proof, unless
`plain`. -/
def statement (view : EnvView) (plain : Bool) (ci : ConstantInfo) : List (List ConstantInfo) :=
  (match ci with
    | .thmInfo t => Prep.hideThm view t plain
    | ci => List.cons (Prep.forget ci) List.nil).map (List.cons · List.nil)

section
variable {m : Type → Type} [Monad m] (time : {α : Type} → Name → (Unit → α) → m α)

/-- One entry, at the fuels `fs`, and at the fuels `ps` if only proofs need it, or if it is a theorem with its proof. A theorem that is not in `tried` is an
axiom. `time` runs each check. -/
def step (view : EnvView) (new : Name → Option Lean.Expr) (needed tried : NameSet) (fs ps : List Nat) (s : State) (entry : List ConstantInfo) : m State := do
  let names := entry.map (·.name)
  let head := (entry.getLast?.map (·.name)).getD .anonymous
  let badOf (l : List Name) : Option String := l.findSome? fun c => if names.contains c then none else (s.bad.find? c).map fun w =>
    -- the reason of the first refused declaration, not the way to it
    w
  let refuse (w : String) : State := { s with bad := names.foldl (fun b n => b.insert n w) s.bad }
  -- the entry as axioms, the oldest first
  let asAxioms (l : List Name) (w : String) : m State := do
    let enter (plain : Bool) : m (Except String Built) :=
      time head fun _ => (entry.reverse.flatMap (statement view plain)).foldlM (init := s.built) fun g en => stepEntry new fs g en
    match ← enter false with
    | .ok built => return { s with built, axs := s.axs ++ l.toArray }
    | .error _ =>
      -- the axiom itself, where the form with a theorem is refused
      if !isTheorem entry then return refuse w
      match ← enter true with
      | .ok built => return { s with built, axs := s.axs ++ l.toArray, plain := l ++ s.plain }
      | .error _ => return refuse w
  if let some w := badOf (entry.flatMap (·.type.getUsedConstants.toList)) then return refuse w
  if isTheorem entry && !names.any tried.contains then return ← asAxioms names "the proof is not tried"
  let r : Except String Built ← match badOf (entry.flatMap (valueConsts view new)) with
    | some w => pure (.error w)
    | none => time head fun _ => stepEntry new (if isTheorem entry || !names.any needed.contains then ps else fs) s.built entry
  match r with
  | .ok built => return { s with built }
  | .error w =>
    if isTheorem entry then return ← asAxioms names w
    let types := entry.filterMap fun
      | .inductInfo iv => some iv
      | _ => none
    if !types.isEmpty && types.all (RCBDriver.endsInProp ·.type) then return ← asAxioms (types.map (·.name)) w
    return refuse w

end

/-- The names that `roots` reach in the program `P`, where the values of the theorems and the blocks in `axs` are not read. An entry is there as a whole. -/
partial def reach (view : EnvView) (new : Name → Option Lean.Expr) (axs : NameSet) (P : List ConstantInfo) (roots : List Name) : NameSet :=
  let table : Std.HashMap Name (List ConstantInfo) := (entries P).foldl (fun t en => en.foldl (fun t ci => t.insert ci.name en) t) {}
  let rec go (seen : NameSet) : List Name → NameSet
    | .nil => seen
    | n :: todo => if seen.contains n then go seen todo else match table[n]? with
      | none => go seen todo
      | some en =>
        let seen := en.foldl (fun s ci => s.insert ci.name) seen
        let deps := en.flatMap fun ci => ci.type.getUsedConstants.toList ++ if axs.contains ci.name then List.nil else valueConsts view new ci
        go seen (deps ++ todo)
  go {} roots

/-- The constants of the terms of `u`, and those that every program needs. -/
def rootsOf (u : Prep.UserSource) : List Name :=
  let terms := List.cons u.user.e (List.cons u.main (match u.repl with
    | some (a, b) => List.cons a (List.cons b List.nil)
    | none => List.nil))
  natMachineDeps ++ terms.flatMap (·.getUsedConstants.toList)

/-- The fuel for proofs and for what only proofs need. A fuel is a number of calls of the checker (`Lazy.chkD`), so it bounds the work. A program can bring
a thousand proofs of the library, for example by one use of `omega`, and most of them pass at a small fuel. -/
def proofFuel : Nat := 100

/-- The number of declarations that one proof may bring into the program beside those that are there without it. -/
def proofMax : Nat := 300

/-- The number of declarations that all proofs together may bring. The proofs are taken in the order of the program, and one that does not fit is not
tried. A program with machine words mentions hundreds of small theorems about bits, each below `proofMax`, and their check takes many minutes. The programs of
`tests/usage/Features.lean` bring at most 228. -/
def proofSum : Nat := 400

/-- What the pass tries. -/
structure Plan where
  /-- What the program needs besides its proofs. -/
  needed : NameSet
  /-- The theorems whose proofs are tried. -/
  tried : NameSet
  /-- `needed` with what these proofs need. The other declarations do not enter. -/
  included : NameSet

/-- What an entry of the program needs. -/
structure Needs where
  /-- The names of the entry. -/
  names : List Name
  isThm : Bool
  types : List Name
  values : Thunk (List Name)

/-- **The plan**: the proof of a theorem of `needed` is tried if it brings at most `max` further declarations, with the proofs of the theorems among
them, and all of them together at most `proofSum`. A theorem that it mentions may be too large by itself. Then this one enters by its statement, and only the rest counts: the equation of a program
and its version with replacements is proved from the equation of the user, also where the proof of the latter is not tried.
The proofs of `skip` are never tried, and a theorem that mentions one of them counts without it. -/
partial def planOf (view : EnvView) (new : Name → Option Lean.Expr) (P : List ConstantInfo) (roots : List Name) (max : Option Nat)
    (skip : NameSet := {}) : Plan :=
  let table : Std.HashMap Name Needs := (entries P).foldl (init := {}) fun t en =>
    let needs : Needs := {
      names := en.map (·.name), isThm := isTheorem en, types := en.flatMap (·.type.getUsedConstants.toList)
      values := Thunk.mk fun _ => en.flatMap (valueConsts view new) }
    en.foldl (fun t ci => t.insert ci.name needs) t
  let thms : NameSet := P.foldl (fun s ci => if isTheorem (List.cons ci List.nil) then s.insert ci.name else s) {}
  let needed := reach view new thms P roots
  let valuesOf (n : Name) : List Name := ((table[n]?).map (·.values.get)).getD List.nil
  -- the constants `todo` and what they need outside `inc`, or `none` if this is more than `k` declarations; the proofs of `large` are not read
  let rec bring (inc large : NameSet) (found : NameSet) (ts : List Name) (k : Nat) : List Name → Option (NameSet × List Name)
    | .nil => some (found, ts)
    | n :: todo => if inc.contains n || found.contains n then bring inc large found ts k todo else match table[n]? with
      | none => bring inc large found ts k todo
      | some en =>
        if k < en.names.length && max.isSome then none else
        let found := en.names.foldl (·.insert ·) found
        let (deps, ts) := if large.contains n then (en.types, ts) else (en.types ++ en.values.get, if en.isThm then List.cons n ts else ts)
        bring inc large found ts (k - en.names.length) (deps ++ todo)
  let sizeOk (inc : NameSet) (n : Name) : Bool := !skip.contains n && (bring inc skip {} List.nil (max.getD 0) (valuesOf n)).isSome
  -- what the next proof may bring
  let room (p : Plan) : Nat := min (max.getD 0) (proofSum - (p.included.size - needed.size))
  -- the theorems `todo`, one after the other
  let rec go (p : Plan) (seen : NameSet) : List Name → Plan
    | .nil => p
    | n :: todo => if seen.contains n || p.tried.contains n || skip.contains n then go p seen todo else
      let seen := seen.insert n
      let add (r : NameSet × List Name) : Plan := { p with
        tried := r.2.foldl (·.insert ·) (p.tried.insert n)
        included := r.1.foldl (·.insert ·) p.included }
      match bring p.included skip {} List.nil (room p) (valuesOf n) with
      | some r => go (add r) seen todo
      | none =>
        let large := (valuesOf n).eraseDups.filter fun m => thms.contains m && !p.tried.contains m && !sizeOk p.included m
        if large.isEmpty then go p seen todo else
        match bring p.included (large.foldl (·.insert ·) skip) {} List.nil (room p) (valuesOf n) with
        | some r => go (add r) seen (large ++ todo)
        | none => go p seen todo
  go { needed, tried := {}, included := needed } {} ((P.reverse.map (·.name)).filter fun n => thms.contains n && needed.contains n)

/-- **The pass over the program**, the oldest declaration first. Proofs, and what only proofs need, are tried at `proofFuel`, and a proof that needs more than
`proofMax` further declarations is not tried. With the option `envFuel` each proof is tried, also at this fuel. A proof that is not tried, or that the
checker does not finish, enters by its statement. The proofs of the theorems `skip` are never tried. -/
def run {m : Type → Type} [Monad m] (time : {α : Type} → Name → (Unit → α) → m α) (fuel : Option Nat) (u : Prep.UserSource)
    (skip : NameSet := {}) : m State :=
  let P := u.user.P
  let plan := planOf u.user.view u.new P (rootsOf u) (if fuel.isSome then none else some proofMax) skip
  ((entries P).reverse.filter (·.any fun ci => plan.included.contains ci.name)).foldlM
    (step time u.user.view u.new plan.needed plan.tried (envFuels fuel) (List.cons proofFuel fuel.toList)) {}

/-- The result of the rule. -/
structure Result where
  /-- The source in which the refused theorems and propositions are axioms. -/
  source : Prep.UserSource
  /-- These theorems and propositions. A theorem can have an axiom of another name as its proof (`Prep.hideThm`, `Prep.statedBy?`). -/
  axs : List Name
  /-- `State.plain`, for `Prep.hideDecls`. -/
  plain : List Name
  /-- Why the typed environment refuses the program also then. -/
  refused : Option String
  /-- The declarations of the program that it refuses, in the order of the program. -/
  bad : List Name

/-- The source `u` after the pass. -/
def State.result (s : State) (u : Prep.UserSource) : Result :=
  let axs : NameSet := s.axs.foldl (·.insert ·) {}
  let all := reach u.user.view u.new axs u.user.P (rootsOf u)
  let hidden := s.axs.toList.filter all.contains
  let names := u.user.names.filter all.contains
  let source : Prep.UserSource := if hidden.isEmpty then u else
    let view := Prep.hideDecls hidden u.user.view s.plain
    -- the newest first: an axiom that is the proof of a theorem stands after it
    let names := names.flatMap fun n => match u.user.view.find? n with
      | some (.thmInfo t) => if axs.contains n then ((Prep.hideThm u.user.view t (s.plain.contains n)).map (·.name)).reverse else List.cons n List.nil
      | _ => List.cons n List.nil
    let isAxiom (v : EnvView) (n : Name) : Bool := (v.find? n) matches some (.axiomInfo _)
    { u with
      user := { u.user with names, view }
      axioms := names.filter fun n => u.axioms.contains n || (isAxiom view n && !isAxiom u.user.view n)
      changed := u.changed.filter fun n => all.contains ((Compiler.isUnsafeRecName? n).getD n) }
  { source, axs := hidden, plain := s.plain, refused := names.findSome? s.bad.find?, bad := names.filter s.bad.contains }

/-- **The rule** for a source of the driver, at the fuels of the typed environment. `skip`: theorems whose proofs are not tried. -/
def byStatement (fuel : Option Nat) (u : Prep.UserSource) (skip : NameSet := {}) : Result :=
  let s : State := Id.run <| run (m := Id) (fun _ f => f ()) fuel u skip
  s.result u

/-- The rule for a program without a step after it: the program is `source.user` of the result. -/
def sourceByStatement (fuel : Option Nat) (s : FrontSrc) : Result :=
  byStatement fuel { user := s, new := fun _ => none, main := s.e, axioms := List.nil, changed := List.nil }

/-- `byStatement` with a line for each check of at least `ms` milliseconds, for measurements. -/
def byStatementIO (ms : Nat) (fuel : Option Nat) (u : Prep.UserSource) (skip : NameSet := {}) : IO Result := do
  let s ← run (m := IO) (fun {_} n f => do
    let t ← IO.monoMsNow
    let r ← IO.lazyPure f
    let d := (← IO.monoMsNow) - t
    if d ≥ ms then IO.eprintln s!"  {n}: {d} ms"
    return r) fuel u skip
  return s.result u

end Middle.Inline.Hyd.Statement
