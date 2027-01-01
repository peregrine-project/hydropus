import EraseProof.TypingLink.AxLink

/-!
# The types of `AxiomOK` are those of Lean

The types in `AxLink.lean` are compared with the declarations of the running Lean. `==` on terms ignores the names and the kinds of the
binders, which `AxiomOK` leaves free. For `Quot.sound` the level of the equation is Lean's `u`; Metalean types only `max 1 u`.
-/

set_option autoImplicit false

open Lean Meta TypingLink

/-- The type of `c` in Lean is `ty` at the level parameters of `c`. -/
def sameType (c : Name) (ty : List Name → Lean.Expr) : MetaM Unit := do
  let i ← getConstInfo c
  unless i.type == ty i.levelParams do throwError "{c}: another type"

run_meta do
  let n : Nat → Name := fun _ => `x
  let b : Nat → BinderInfo := fun _ => .default
  let hd (l : List Name) : Name := l.headD .anonymous
  sameType ``propext fun _ => propextTy n b
  sameType ``Quot.sound fun l => soundTy (hd l) (.param (hd l)) n b
  sameType ``Classical.choice fun l => choiceTy (hd l) n b
  sameType ``Iff.rec fun l => iffRecTy (hd l) n b
  sameType ``Nonempty.rec fun l => nonemptyRecTy (hd l) n b
  for (c, k) in [(``Iff, 2), (``Nonempty, 1)] do
    let v ← getConstInfoInduct c
    unless v.numParams == k && v.numIndices == 0 do throwError "{c}: other counts"
