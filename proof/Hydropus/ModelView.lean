import Hydropus.AccView
import Hydropus.StrView
import Hydropus.WfProof

/-!
# The view of the model: `Acc` as a definition, no text that is ignored, and string literals as their characters

The model has no literal of the type `String`, and the declarations of `String` and `Char` take about 20 seconds to check. A tactic
script, of the type `Lean.Syntax`, is an axiom in the view of the command (`hideScripts`), and the class refuses other axioms than the three
classical ones. Yet many programs reach a text that they do not use. The proofs of `omega` reach `List.get!Internal`, which has a call of a panic
function with a message, and `LawfulGetElem`, with a field of the type `autoParam T script`. In the logic these functions ignore the text.

`cutView v` therefore unfolds, in every declaration of `v`, each definition that has an argument of the type `String` or `Lean.Syntax` and does
not use it (`cutVal?`). This is a δ step and β steps, so each term is equal to the old one by definition. The rule knows no name of a function: it finds
the panic functions and `autoParam` by their values. A literal that is left is written as Lean's kernel reads it, `String.ofList` of its characters (`StrView.lean`).

The equation of a function by well-founded recursion has another proof (`proofView`, `WfProof.lean`), where `addDirect` has put one in the environment.

`modelView v` is `expandView (cutView (accView (proofView v)))`. As for `accView`, no theorem changes, since the theorems of the class hold for every view, and the
class checks the changed declarations.
-/

set_option autoImplicit false

namespace Hydropus

open Lean Erasure

/-- Whether each argument of a function type is a text. -/
def textArgs : Lean.Expr → List Bool
  | .forallE _ A b _ => (A.isConstOf ``String || A.isConstOf ``Lean.Syntax) :: textArgs b
  | _ => .nil

/-- Below the abstractions for the arguments `l`, the texts are not used. -/
def ignores : List Bool → Lean.Expr → Bool
  | true :: l, .lam _ _ b _ => !b.hasLooseBVar 0 && ignores l b
  | false :: l, .lam _ _ b _ => ignores l b
  | l, _ => !l.contains true

mutual

/-- The value of the definition `c` if it ignores its texts, with the same change in the value. -/
partial def cutVal? (v : EnvView) (c : Name) : Option (List Name × Lean.Expr) :=
  match v.find? c with
  | some (.defnInfo d) =>
    let l := textArgs d.type
    if l.contains true then
      let b := cutE v d.value
      if ignores l b then some (d.levelParams, b) else none
    else none
  | _ => none

/-- The term with the definitions of `cutVal?` unfolded. -/
partial def cutE (v : EnvView) (e : Lean.Expr) : Lean.Expr :=
  if e.getUsedConstants.any fun c => (cutVal? v c).isSome then go v e else e

/-- `cutE` for a term that has such a definition. -/
partial def go (v : EnvView) (e : Lean.Expr) : Lean.Expr :=
  match e with
  | .app .. =>
    let as := e.getAppArgs.map (go v)
    match e.getAppFn with
    | .const c us => match cutVal? v c with
      | some (ps, b) => (b.instantiateLevelParams ps us).beta as
      | none => mkAppN (.const c us) as
    | f => mkAppN (go v f) as
  | .const c us => match cutVal? v c with
    | some (ps, b) => b.instantiateLevelParams ps us
    | none => e
  | .lam x A b i => .lam x (go v A) (go v b) i
  | .forallE x A b i => .forallE x (go v A) (go v b) i
  | .letE x A a b n => .letE x (go v A) (go v a) (go v b) n
  | .mdata m e => .mdata m (go v e)
  | .proj S i e => .proj S i (go v e)
  | e => e

end

/-- `cutE` in the terms of a declaration. -/
def cutDecl (v : EnvView) : ConstantInfo → ConstantInfo
  | .defnInfo d => .defnInfo { d with type := cutE v d.type, value := cutE v d.value }
  | .thmInfo d => .thmInfo { d with type := cutE v d.type, value := cutE v d.value }
  | .opaqueInfo d => .opaqueInfo { d with type := cutE v d.type, value := cutE v d.value }
  | .axiomInfo d => .axiomInfo { d with type := cutE v d.type }
  | .inductInfo d => .inductInfo { d with type := cutE v d.type }
  | .ctorInfo d => .ctorInfo { d with type := cutE v d.type }
  | .recInfo d => .recInfo { d with type := cutE v d.type, rules := d.rules.map fun r => { r with rhs := cutE v r.rhs } }
  | .quotInfo d => .quotInfo d

/-- The view without the texts that are ignored. -/
def cutView (v : EnvView) : EnvView := { v with find? := fun n => (v.find? n).map (cutDecl v) }

/-- **The view from which the class takes the declarations of the model.** -/
def modelView (v : EnvView) : EnvView := expandView (cutView (accView (proofView v)))

/-- The terms of a declaration. -/
def termsOf (ci : ConstantInfo) : List Lean.Expr :=
  ci.type :: match ci with
    | .recInfo r => r.rules.map (·.rhs)
    | _ => (ci.value? (allowOpaque := true)).toList

/-- The declarations among `ns` with other terms in the view `w` than in `v`, or that `v` does not have. -/
def otherTerms (v w : EnvView) (ns : List Name) : List Name := ns.filter fun n => (v.find? n).map termsOf != (w.find? n).map termsOf

/-- **`AccReading`, computed**: the declarations among `ns` that `modelView v` gives in another form than `v`. A theorem about the declarations of
`modelView v` speaks of these in the form that is described here, and of all others as they are in `v`:

* `Acc`, `Acc.intro` and `Acc.rec` are the definitions of `AccModel.lean`, and `funext` has another proof (`AccView.lean`, which says what a reader has to
  believe);
* in every other declaration of the list a definition that ignores a text is unfolded, or a string literal is `String.ofList` of its characters, as Lean's kernel
  reads it (`expand`), or a theorem has the direct proof of its statement (`proofView`). In these cases the terms are equal by definition.

If the list is empty the theorem speaks of the declarations of `v` themselves, and nothing is assumed. -/
def accReading (v : EnvView) (ns : List Name) : List Name := otherTerms v (modelView v) ns

/-- What `validate` says about the declarations `names` that the theorem reads in another form than Lean (`Reading.changed`). -/
def readingLine (names : List Name) : Option String :=
  let acc := names.filter fun n => accDecls.any (·.name == n)
  let cut := names.length - acc.length
  if names.isEmpty then none else some <|
    "In the declarations of the theorem " ++ " and ".intercalate (
      (if acc.isEmpty then .nil else [s!"{", ".intercalate (acc.map fun n => s!"`{n}`")} have the definitions of `Hydropus/AccModel.lean`, which Lean proves \
        equivalent (`accM_iff`; `AccReading` in `Hydropus/AccView.lean` says what this leaves to believe)"]) ++
      (if cut == 0 then .nil else [s!"{cut} have a definition unfolded that ignores a text, a string literal as the list of its characters, another proof, or the value of the \
        prepared program, where an operation on machine words has the prefix `Hyd.byDef`"])) ++ "."

/-! ## Tests -/

/-- It uses its string. -/
def usesStr (s : String) : Nat := s.length
/-- It ignores its string, by a panic function. -/
def cutTest (l : List Nat) : Nat := match l with
  | .nil => panicWithPosWithDecl "module" "decl" 1 2 "message"
  | x :: _ => x
def keepTest : Nat := usesStr "ab"
/-- A field with a script. -/
structure Scripted where
  n : Nat
  h : n = n := by rfl

run_cmd Elab.Command.liftTermElabM do
  let v := EnvView.ofEnvironment (← getEnv)
  let has (e : Lean.Expr) : Bool := (e.find? fun
    | .lit (.strVal _) => true
    | .const (.str _ "_autoParam") _ => true
    | _ => false).isSome
  for (n, cut) in [(``cutTest, true), (``List.get!Internal._f, true), (``keepTest, false)] do
    let some old := (v.find? n).bind (·.value? (allowOpaque := true)) | throwError "{n}: no value"
    let some new := ((cutView (accView v)).find? n).bind (·.value? (allowOpaque := true)) | throwError "{n}: no value"
    unless has old && has new == !cut do throwError "{n}: texts {has old} {has new}"
    unless ← Meta.isDefEq old new do throwError "{n}: not equal"
    -- in the whole view no literal is left
    let some all := ((modelView v).find? n).bind (·.value? (allowOpaque := true)) | throwError "{n}: no value"
    unless noStr all do throwError "{n}: a literal is left"
    unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) {} old all) do throwError "{n}: not equal with its characters"
  let n := ``Scripted.mk
  let some old := v.find? n | throwError "{n}: none"
  let some new := (modelView v).find? n | throwError "{n}: none"
  unless has old.type && !has new.type do throwError "{n}: texts {has old.type} {has new.type}"
  unless ← Meta.isDefEq old.type new.type do throwError "{n}: not equal"

end Hydropus
