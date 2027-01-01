import Middle.Inline.Arr.Source

/-!
# String literals in the view of the model

Lean's kernel reads a string literal as `String.ofList` of its characters, and a character as `Char.ofNat` of its number. `expand` writes this term, as `strLits` of the
array route does, and `expandView v` has it in place of each literal, in every term of every declaration of `v`: types, values, proofs and the rules of recursors. The rule knows no
program and no function. The term is linear in the number of characters, and its numerals stay below `0x110000`.

`TrM` has no rule for a string literal and needs none: a term with literals is translated by the translation of its expansion. The theorems of the class hold for every view,
so no theorem changes; its declarations are those with expanded literals, and `accReading` (`ModelView.lean`) lists them.

* `expand`: the expansion, by recursion on the term. That `strLits` is equal to it is tested and not proved: `Lean.Expr.replace` runs an opaque function.
* `expand_noStr`: no string literal is left. `expand_of_noStr`: a term without one stays as it is, so a program without strings keeps its declarations.
-/

set_option autoImplicit false

namespace Hydropus

open Lean Erasure
open Middle.Inline.Arr (strLits)

/-- The term that Lean's kernel reads for the characters `cs`. -/
def charsTerm : List Char → Lean.Expr
  | .nil => .app (.const ``List.nil (.zero :: .nil)) (.const ``Char .nil)
  | c :: cs => .app (.app (.app (.const ``List.cons (.zero :: .nil)) (.const ``Char .nil)) (.app (.const ``Char.ofNat .nil) (.lit (.natVal c.toNat)))) (charsTerm cs)

/-- The term that Lean's kernel reads for the literal `s`. -/
def strTerm (s : String) : Lean.Expr := .app (.const ``String.ofList .nil) (charsTerm s.toList)

/-- The term with `strTerm s` for each string literal `s`. -/
def expand : Lean.Expr → Lean.Expr
  | .lit (.strVal s) => strTerm s
  | .lit (.natVal n) => .lit (.natVal n)
  | .app f a => .app (expand f) (expand a)
  | .lam x t b bi => .lam x (expand t) (expand b) bi
  | .forallE x t b bi => .forallE x (expand t) (expand b) bi
  | .letE x t v b nd => .letE x (expand t) (expand v) (expand b) nd
  | .mdata d e => .mdata d (expand e)
  | .proj S i e => .proj S i (expand e)
  | .const c us => .const c us
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .mvar x => .mvar x
  | .sort u => .sort u

/-- No string literal occurs. -/
def noStr : Lean.Expr → Bool
  | .lit (.strVal _) => false
  | .lit (.natVal _) => true
  | .app f a => noStr f && noStr a
  | .lam _ t b _ => noStr t && noStr b
  | .forallE _ t b _ => noStr t && noStr b
  | .letE _ t v b _ => noStr t && noStr v && noStr b
  | .mdata _ e => noStr e
  | .proj _ _ e => noStr e
  | .const _ _ => true
  | .bvar _ => true
  | .fvar _ => true
  | .mvar _ => true
  | .sort _ => true

theorem charsTerm_noStr (cs : List Char) : noStr (charsTerm cs) = true := by
  induction cs <;> simp_all [charsTerm, noStr]

/-- **No string literal is left.** -/
theorem expand_noStr (e : Lean.Expr) : noStr (expand e) = true := by
  induction e with
  | lit l => cases l <;> simp [expand, noStr, strTerm, charsTerm_noStr]
  | _ => simp_all [expand, noStr]

/-- **A term without string literals stays as it is.** -/
theorem expand_of_noStr {e : Lean.Expr} (h : noStr e = true) : expand e = e := by
  induction e with
  | lit l => cases l <;> simp_all [expand, noStr]
  | _ => simp_all [expand, noStr]

theorem expand_idem (e : Lean.Expr) : expand (expand e) = expand e := expand_of_noStr (expand_noStr e)

/-- `expand` in every term of a declaration. -/
def expandDecl : ConstantInfo → ConstantInfo
  | .axiomInfo d => .axiomInfo { d with type := expand d.type }
  | .defnInfo d => .defnInfo { d with type := expand d.type, value := expand d.value }
  | .thmInfo d => .thmInfo { d with type := expand d.type, value := expand d.value }
  | .opaqueInfo d => .opaqueInfo { d with type := expand d.type, value := expand d.value }
  | .quotInfo d => .quotInfo { d with type := expand d.type }
  | .inductInfo d => .inductInfo { d with type := expand d.type }
  | .ctorInfo d => .ctorInfo { d with type := expand d.type }
  | .recInfo d => .recInfo { d with type := expand d.type, rules := d.rules.map fun r => { r with rhs := expand r.rhs } }

theorem expandDecl_name (ci : ConstantInfo) : (expandDecl ci).name = ci.name := by cases ci <;> rfl

theorem expandDecl_levelParams (ci : ConstantInfo) : (expandDecl ci).levelParams = ci.levelParams := by cases ci <;> rfl

theorem expandDecl_type (ci : ConstantInfo) : (expandDecl ci).type = expand ci.type := by cases ci <;> rfl

/-- **The view with expanded string literals.** -/
def expandView (v : EnvView) : EnvView := { v with find? := fun n => (v.find? n).map expandDecl }

/-! ## Tests: Lean's kernel reads a literal as this term -/

/-- Lean's kernel accepts that `s` is `strTerm s` by definition. -/
def kernelReads (env : Environment) (s : String) : Bool :=
  (Kernel.isDefEq env {} (.lit (.strVal s)) (strTerm s) matches .ok true)

/-- The number of nodes `List.cons` in `charsTerm`. -/
def consCount : Lean.Expr → Nat
  | .app (.app (.app (.const ``List.cons _) _) _) l => consCount l + 1
  | _ => 0

run_cmd do
  let env ← getEnv
  for s in ["", "a", "ab\n", "\x00", "a\x00b", "é", "世界", "😀", String.ofList [Char.ofNat 0x10FFFF, Char.ofNat 0xE000, Char.ofNat 0xD7FF]] do
    unless kernelReads env s do throwError "the kernel does not read {repr s} as its expansion"
    unless expand (.lit (.strVal s)) == strLits (.lit (.strVal s)) do throwError "{repr s}: not the term of the array route"
  -- a node for each character
  let long := String.ofList (List.replicate 20000 'x')
  unless consCount (charsTerm long.toList) == 20000 do throwError "a long literal"
  -- the same as the function of the array route on declarations with literals and without
  for (n, lit) in [(``List.get!Internal._f, true), (``mkPanicMessageWithDecl, true), (``panicWithPosWithDecl, false),(``Nat.add_comm, false)] do
    let some ci := env.find? n | throwError "{n}: none"
    let some v := ci.value? (allowOpaque := true) | throwError "{n}: no value"
    unless expand v == strLits v do throwError "{n}: not the term of the array route"
    unless noStr v == !lit do throwError "{n}: literals"

end Hydropus
