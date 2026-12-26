import Middle.ComposeK.PrimP1.LitEnv
import Middle.ComposeK.PrimBits.Prog

/-!
# The equation for the check of `Nat.bitwise._unary`

The check compares the relation of `WellFounded.Nat.fix` at two pairs with the statement of `Nat.bitwise_rec_lemma`. The
equation `unaryEqn` relates them for variables, so the checker does not unfold `n / 2`.


Counterpart: none.
-/

open Lean EraseProof EraseProof.MachineEnv.EqnStep EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

/-- The relation of the fix at the pairs `⟨a, b⟩` and `⟨c, d⟩`, with the measure of `Nat.bitwise`. -/
def unaryRel : Nat → Nat → Nat → Nat → Prop := fun a b c d =>
  InvImage (fun x1 x2 : Nat => x1 < x2) (fun x : (_ : Nat) ×' Nat => PSigma.casesOn x fun n _ => n) ⟨a, b⟩ ⟨c, d⟩

/-- What the relation says. -/
def unaryLt : Nat → Nat → Nat → Nat → Prop := fun a _ c _ => a < c

open Elab Command Meta in
/-- `#expr_lit x := c`: the value of the constant `c` as a term `x : Lean.Expr`. -/
elab "#expr_lit " x:ident " := " c:ident : command => do
  let n := (← getCurrNamespace) ++ x.getId
  let c ← liftCoreM <| realizeGlobalConstNoOverload c
  let ci ← getConstInfo c
  liftTermElabM <| do
    let v ← Core.betaReduce (ci.value! (allowOpaque := true))
    addAndCompile <| .defnDecl
      { name := n, levelParams := List.nil, type := mkConst ``Lean.Expr, value := toExpr v, hints := .abbrev,
        safety := .safe }

#expr_lit unaryRelE := unaryRel
#expr_lit unaryLtE := unaryLt

/-- The table of `Nat.bitwise._unary` over an environment; the declaration has no universe parameters. -/
def unaryTab {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (hE : Metalean.EnvWF E) :
    (ℓ : Nat) → List (Eqn E ℓ)
  | 0 =>
    match trAny E B hE 300 300 List.nil unaryRelE, trAny E B hE 300 300 List.nil unaryLtE with
    | some l, some r => tableOf hE (List.cons (l.1, r.1) List.nil)
    | _, _ => List.nil
  | _ + 1 => List.nil

end Middle.Prim.Bits
