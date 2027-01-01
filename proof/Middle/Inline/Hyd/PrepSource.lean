import Middle.Inline.Hyd.PrepEq
import Middle.Inline.Hyd.PropAx

/-!
# The user's program behind a source of the driver

`prep_value` speaks about two programs: the user's, `user`, and the one after the step, `prepSrc user new main`, which the command compiles.
`userOf` makes `user`, `new` and `main` from the environment and the values that the driver proposes (`DriverFront.lean`).

**Types are not changed.** `autoParam P s` stays in the types of both programs. Its second argument is a tactic script of the type
`Lean.Syntax`, a nested inductive type, which the typed environment does not have. The two programs declare `Lean.Syntax` and the scripts as
axioms: the declaration keeps its type and loses its value (`hideScripts`).

**What only the user's program mentions.** A panic takes its message with it. The constants that only a message or a script needs
(`String`, `toString`, `Nat.repr`, …) are axioms of `user`, and a string literal `"a"` is the axiom `_message.a`, one for each text. So `user`
says less than Lean's program: an equation that holds in `user` with these axioms holds for all values that they could have.

* `sourceEnv`, `sourceEnvB`: the check `prepD` at the lists of the driver.

Nothing in this file says that `user` is the program in Lean's environment. This is read off `userOf`: `UserSource.axioms` lists the
constants that lose their value.
-/

open Lean Erasure
open Middle.FrontProg.Closed

namespace Middle.Inline.Hyd.Prep

/-- The axiom for the text `s` in a message. Two texts have two names. -/
def messageName (s : String) : Name := .str `_message s

/-- The name is that of a text. -/
def isMessage : Name → Bool
  | .str p _ => p == `_message
  | .anonymous => false
  | .num _ _ => false

/-- A constant without its value. -/
def forget (ci : ConstantInfo) : ConstantInfo := .axiomInfo { ci.toConstantVal with isUnsafe := false }

/-- The type `Lean.Syntax`, or a constant of this type: the script of a default proof. -/
def isScript (ci : ConstantInfo) : Bool := ci.name == ``Lean.Syntax || ci.type.isConstOf ``Lean.Syntax

/-- The view in which `Lean.Syntax` and the scripts are axioms. -/
def hideScripts (v : EnvView) : EnvView :=
  { v with find? := fun n => (v.find? n).map fun ci => if isScript ci then forget ci else ci }

/-- The name of the axiom that is the proof of the theorem `t` (`hideThm`): the first of `t._stated`, `t._stated_1`, … that no declaration of the view has, since a user can have a
declaration `t._stated`. -/
def statedName? (v : EnvView) (t : Name) : Option Name :=
  (List.cons "_stated" ((List.range 100).map fun i => s!"_stated_{i + 1}")).findSome? fun s => if (v.find? (.str t s)).isNone then some (.str t s) else none

/-- The statement is an evident proposition (`EraseProof.EvidentProp`), so an axiom with it is a value of the semantics (`EvalEnv.isAtom`). -/
def evidentIn (v : EnvView) (type : Lean.Expr) : Bool :=
  let rec head : Lean.Expr → Option Name
    | .forallE _ _ b _ | .mdata _ b => head b
    | e => e.getAppFn.constName?
  EraseProof.EvidentProp ((head type).bind v.find?).toList type

/-- The axiom with the statement of the theorem `t`, if `t` itself as an axiom is no value of the semantics. -/
def statedAxiom? (v : EnvView) (t : TheoremVal) : Option ConstantInfo :=
  if evidentIn v t.type then none else (statedName? v t.name).map fun n => .axiomInfo { t.toConstantVal with name := n, isUnsafe := false }

/-- **The theorem `t` without its proof**, as declarations, the oldest first: an axiom, or if this is no value of the semantics the axiom `statedAxiom?` and `t` as a theorem that it proves.
Both assume the statement of `t` and no more. The second is a theorem without a mutual block (`all`), since the typed environment accepts no other. `plain`: always the axiom. -/
def hideThm (v : EnvView) (t : TheoremVal) (plain : Bool := false) : List ConstantInfo :=
  match if plain then none else statedAxiom? v t with
  | some a => List.cons a (List.cons (.thmInfo { t with value := .const a.name (t.levelParams.map .param), all := List.cons t.name List.nil }) List.nil)
  | none => List.cons (forget (.thmInfo t)) List.nil

/-- The axiom that is the proof of the theorem `t` in the view `v`, if `t` has such a proof: for the lists of axioms, which name both. -/
def statedBy? (v : EnvView) (t : Name) : Option Name := match v.find? t with
  | some (.thmInfo d) => match d.value with
    | .const a _ => if v.find? a matches some (.axiomInfo _) then some a else none
    | _ => none
  | _ => none

/-- The view in which the theorems `l` are axioms, or have an axiom as their proof (`hideThm`), and with an inductive type in `l` also its constructors and its recursor. For a program with
replacements `funext` is always one of them: its proof uses quotient types, which the typed environment does not have, since Lean gives `Quot` another
universe than Metalean does (`EraseProof.MachineEnv.QuotBlock`, `not_constTyped_quot`). A definition stays. The theorems of `l` in `plain` are axioms in any case. -/
def hideDecls (l : List Name) (v : EnvView) (plain : List Name := List.nil) : EnvView :=
  if l.isEmpty then v else
  let thms : Std.HashMap Name ConstantInfo := l.foldl (init := {}) fun m n => match v.find? n with
    | some (.thmInfo t) => (hideThm v t (plain.contains n)).foldl (fun m ci => m.insert ci.name ci) m
    | _ => m
  { v with find? := fun n => (thms.get? n).orElse fun _ => (v.find? n).map fun ci => match ci with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => match RCBDriver.inductOf v.find? ci with
        | some iv => if l.contains iv.name then forget ci else ci
        | none => ci
      | _ => ci }

/-- The user's program and the step. -/
structure UserSource where
  /-- The user's program. -/
  user : FrontSrc
  /-- The new values, of definitions and of the slots `f._unsafe_rec`. -/
  new : Name → Option Lean.Expr
  /-- The new main term. -/
  main : Lean.Expr
  /-- The constants of the user's program that are axioms here and not in Lean. -/
  axioms : List Name
  /-- The definitions and the slots with a new value. -/
  changed : List Name
  /-- For a program with replacements that have a proof (`Repl.lean`): the term `e₀` as the user wrote it, and the proof that it is equal to the
  main term of `user`, in which the functions are replaced. `user` has the definitions of both terms and the theorems of the proof. -/
  repl : Option (Lean.Expr × Lean.Expr) := none

/-- **The source after the step**: the one that the command compiles. -/
def UserSource.src (u : UserSource) : FrontSrc := prepSrc u.user u.new u.main

/-- **The user's program for the term `e`.** `base` is the view of Lean's environment, `prepared` is `hideScripts base` with the values that the
driver proposes, and `known` the names of the prepared program and of its values before the unfolding of `@[macro_inline]` functions. `unfolds` says
which other definitions keep their value: the panicking functions. `closure view e` gives the names that `e` needs, newest first. `repl` is the field of
the result, and the theorems and inductive types `assumed` are axioms of the program (`hideDecls`). -/
def userOf (base prepared : EnvView) (known : List Name) (unfolds : Name → Bool) (closure : EnvView → Lean.Expr → List Name)
    (e main : Lean.Expr) (repl : Option (Lean.Expr × Lean.Expr) := none) (assumed : List Name := List.nil) : UserSource :=
  let hidden := hideScripts (hideDecls assumed base)
  let isKnown : NameSet := known.foldl (·.insert ·) {}
  let noText (x : Lean.Expr) : Lean.Expr := if isKnown.contains ``String then x else
    x.replace fun | .lit (.strVal s) => some (.const (messageName s) List.nil) | _ => none
  -- outside the prepared program only what the check has to unfold keeps its value
  let drops (ci : ConstantInfo) : Bool :=
    !isKnown.contains ci.name && (Compiler.isUnsafeRecName? ci.name).isNone && ci.name != ``autoParam && !unfolds ci.name
  let read (n : Name) : Option ConstantInfo :=
    if isMessage n then
      some (.axiomInfo { name := n, levelParams := List.nil, type := .const ``String List.nil, isUnsafe := false })
    else (hidden.find? n).map fun ci => if drops ci then forget ci else match ci with
      | .defnInfo d => .defnInfo { d with value := noText d.value }
      | .thmInfo t => if repl.isSome then .thmInfo { t with value := noText t.value } else ci
      | ci => ci
  let slots := (known.map Compiler.mkUnsafeRecName).filter fun n => (prepared.find? n) matches some (.defnInfo _)
  let vals : Std.HashMap Name Lean.Expr := (known ++ slots).foldl (init := {}) fun m n => match read n, prepared.find? n with
    | some (.defnInfo d), some (.defnInfo d') => if d.value == d'.value then m else m.insert n d'.value
    | _, _ => m
  let new (n : Name) : Option Lean.Expr := vals.get? n
  let e₀ := noText e
  -- the names of both programs
  let both : EnvView := { base with
    find? := fun n => match read n, new n with
      | some (.defnInfo d), some v => some (.defnInfo { d with value := .app v d.value })
      | ci, _ => ci
    isExtern := prepared.isExtern }
  let repl := repl.map fun (e, pf) => (noText e, noText pf)
  let names := closure both <| match repl with
    | some (e, pf) => .app (.app main e₀) (.app e pf)
    | none => .app main e₀
  -- the declarations are computed once
  let table : Std.HashMap Name ConstantInfo := (names ++ slots).foldl (init := {}) fun m n => match read n with
    | some ci => m.insert n ci
    | none => m
  let view : EnvView := { both with find? := fun n => (table.get? n).orElse fun _ => read n }
  let isAxiom : Option ConstantInfo → Bool
    | some (.axiomInfo _) => true
    | _ => false
  { user := ⟨names, view, Middle.FrontProg.Inst.cfgK, e₀⟩, new, main
    axioms := names.filter fun n => isAxiom (view.find? n) && !isAxiom (base.find? n)
    changed := (names ++ slots).filter vals.contains
    repl }

end Prep

/-! ## The check, for the driver and the command `#hydropus` -/

open EraseProof.MachineEnv

/-- **The check of the preparation and of the typed environment that the driver and the command `#hydropus` call.** An error says what is
rejected. For a program with replacements it checks the proof of the equation too. -/
def sourceEnv (fuel : Option Nat) (u : Prep.UserSource) : Except String (Prep.Prepared u.user u.new u.main) :=
  match u.repl with
  | none => Prep.prepD (envFuels fuel) Lazy.driverParams u.user u.new u.main
  | some (e₀, pf) => (Prep.replD (envFuels fuel) Lazy.driverParams u.user u.new u.main e₀ pf).map (·.1)

/-- The check as a Boolean, at the lists of the driver: the premise `prepCheckD` of `Prep.prep_value`, or `replCheckD` of `Prep.repl_value` for a
program with replacements. -/
def sourceEnvB (fuel : Option Nat) (u : Prep.UserSource) : Bool :=
  match u.repl with
  | none => Prep.prepCheckD (envFuels fuel) Lazy.driverParams u.user u.new u.main
  | some (e₀, pf) => Prep.replCheckD (envFuels fuel) Lazy.driverParams u.user u.new u.main e₀ pf

/-- The Boolean is whether the check gives an environment. -/
theorem sourceEnvB_eq (fuel : Option Nat) (u : Prep.UserSource) : sourceEnvB fuel u = (sourceEnv fuel u).toBool := by
  unfold sourceEnvB sourceEnv
  split
  · unfold Prep.prepCheckD
    split <;> rename_i h <;> rw [h] <;> rfl
  · unfold Prep.replCheckD
    cases Prep.replD (envFuels fuel) Lazy.driverParams u.user u.new u.main _ _ <;> rfl

/-- The check of a program with replacements has that of the preparation. -/
theorem sourceEnvB_prep {fuel : Option Nat} {u : Prep.UserSource} (h : sourceEnvB fuel u = true) :
    Prep.prepCheckD (envFuels fuel) Lazy.driverParams u.user u.new u.main = true := by
  unfold sourceEnvB at h
  split at h
  · exact h
  · exact Prep.replCheckD_prep h

/-- The check of a program with replacements is `replCheckD`. -/
theorem sourceEnvB_repl {fuel : Option Nat} {u : Prep.UserSource} {e₀ pf : Lean.Expr} (hr : u.repl = some (e₀, pf))
    (h : sourceEnvB fuel u = true) : Prep.replCheckD (envFuels fuel) Lazy.driverParams u.user u.new u.main e₀ pf = true := by
  unfold sourceEnvB at h
  rw [hr] at h
  exact h

end Middle.Inline.Hyd
