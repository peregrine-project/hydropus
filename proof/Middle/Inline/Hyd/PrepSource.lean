import Middle.Inline.Hyd.PrepText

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

/-- **The source after the step**: the one that the command compiles. -/
def UserSource.src (u : UserSource) : FrontSrc := prepSrc u.user u.new u.main

/-- **The user's program for the term `e`.** `base` is the view of Lean's environment, `prepared` is `hideScripts base` with the values that the
driver proposes, and `known` the names of the prepared program and of its values before the unfolding of `@[macro_inline]` functions. `unfolds` says
which other definitions keep their value: the panicking functions. `closure view e` gives the names that `e` needs, newest first. -/
def userOf (base prepared : EnvView) (known : List Name) (unfolds : Name → Bool) (closure : EnvView → Lean.Expr → List Name)
    (e main : Lean.Expr) : UserSource :=
  let hidden := hideScripts base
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
  let names := closure both (.app main e₀)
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
    changed := (names ++ slots).filter vals.contains }

end Prep

/-! ## The check, for the driver and the command `#hydropus` -/

open EraseProof.MachineEnv

/-- **The check of the preparation and of the typed environment that the driver and the command `#hydropus` call.** An error says what is
rejected. -/
def sourceEnv (fuel : Option Nat) (u : Prep.UserSource) : Except String (Prep.Prepared u.user u.new u.main) :=
  Prep.prepD (envFuels fuel) Lazy.driverParams u.user u.new u.main

/-- The check as a Boolean: the premise `prepCheckD` of `Prep.prep_value` at the lists of the driver. -/
def sourceEnvB (fuel : Option Nat) (u : Prep.UserSource) : Bool :=
  Prep.prepCheckD (envFuels fuel) Lazy.driverParams u.user u.new u.main

/-- The Boolean is whether the check gives an environment. -/
theorem sourceEnvB_eq (fuel : Option Nat) (u : Prep.UserSource) : sourceEnvB fuel u = (sourceEnv fuel u).toBool := by
  unfold sourceEnvB Prep.prepCheckD sourceEnv
  split <;> rename_i h <;> rw [h] <;> rfl

end Middle.Inline.Hyd
