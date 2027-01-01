import Lean.Expr
import Std.Data.HashSet

/-!
# A search in the parts of a term that the evaluation can read, with a memory for shared subterms

A proof by `omega` or `simp` shares most of its subterms, and a walk without a memory takes time in the size of the tree.
-/

open Lean

namespace Middle.Inline.Hyd

/-- The terms that `findPart?` has visited without an answer. -/
abbrev Seen := Std.HashSet Lean.Expr

/-- The first answer of `p` at an application in `e` that the evaluation can read, so in no type of a binder. A shared subterm is visited once. -/
partial def findPart? {α : Type} (p : Lean.Expr → Option α) (e : Lean.Expr) : StateM Seen (Option α) := do
  if !(e.isApp || e.isLambda || e.isLet || e.isMData || e.isProj) || (← get).contains e then return none
  let first (es : List Lean.Expr) : StateM Seen (Option α) := do
    for x in es do
      if let some a ← findPart? p x then return some a
    return none
  let r ← match e with
    | .app .. => match p e with
      | some a => pure (some a)
      | none => first (List.cons e.getAppFn e.getAppArgs.toList)
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => findPart? p b
    | .letE _ _ v b _ => first (List.cons v (List.cons b List.nil))
    | _ => pure none
  if r.isNone then modify (·.insert e)
  return r

end Middle.Inline.Hyd
