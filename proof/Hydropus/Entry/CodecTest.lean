import Hydropus.Entry.Codec
import Hydropus.Entry.TypesTest

/-!
# Tests of the conversions, by the kernel

`#codec x` makes `encOf` and `decOf` for the type of `x`. The kernel checks both terms, and that `decOf (encOf x)` is `some x` by definition.
One value for each way to build a type in Lean's grammar of declarations. Then the refusals for arguments.
-/

open Lean Meta Elab Command Hydropus.Entry

namespace Hydropus.Entry.Test

def kernelSays (what : String) (r : Except Kernel.Exception Bool) : MetaM Unit := do
  match r with
  | .ok true => pure ()
  | .ok false => throwError "{what}: no"
  | .error e => throwError "{what}: {e.toMessageData {}}"

/-- The kernel's type of `e` is `ty`. -/
def typed (what : String) (e ty : Expr) : MetaM Unit := do
  let env ← getEnv
  match Kernel.check env {} e with
  | .error m => throwError "{what}: {m.toMessageData {}}"
  | .ok T => kernelSays s!"{what}: the type" (Kernel.isDefEq env {} T ty)

/-- The tree of a term. -/
def treeTerm (x : Expr) : TermElabM Expr := do
  match ← ((encOf (← inferType x) x).run).run' {} with
  | .ok e => instantiateMVars e
  | .error r => throwError r.text

elab "#codec " t:term : command => liftTermElabM <| withoutModifyingEnv do
  let x ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let x ← instantiateMVars x
  let ty ← inferType x
  let v ← treeTerm x
  typed "encOf" v (mkConst ``Val)
  match ← ((decOf ty v).run).run' {} with
  | .error r => logInfo m!"result only: {r.text}"
  | .ok y =>
    let y ← instantiateMVars y
    typed "decOf" y (← mkAppM ``Option #[ty])
    kernelSays "decOf (encOf x) = some x" (Kernel.isDefEq (← getEnv) {} y (← mkAppM ``Option.some #[x]))

/-- `#tree x v`: the tree of `x` is `v`. -/
elab "#tree " t:term:max v:term:max : command => liftTermElabM <| withoutModifyingEnv do
  let x ← Term.elabTerm t none
  let v ← Term.elabTerm v (some (mkConst ``Val))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← treeTerm (← instantiateMVars x)
  kernelSays "the tree" (Kernel.isDefEq (← getEnv) {} e (← instantiateMVars v))

/-! ## Values that go there and back -/

#codec (3 : Nat)
#codec Colour.green
#codec (⟨3, 4⟩ : Point)
#codec (⟨3, by decide⟩ : Pos)
#codec (Bin.node (.node .leaf true .leaf) false .leaf)
#codec (Rose.mk [.mk [], .mk [.mk []]])
#codec (Even.succ (.succ .zero))
#codec ((3, true) : Alias)
#codec (⟨2, 5⟩ : Big (Fin 7) 4)
#codec (⟨3, 2⟩ : (n : Nat) × Fin n)
#codec (some (some 4) : Option (Option Nat))
#codec ([[1], [], [2, 3]] : List (List Nat))
#codec (.inl (3, ()) : (Nat × Unit) ⊕ Bool)
#codec (200 : UInt8)
#codec ([(7, 'a')] : List (UInt64 × Char))
#codec (5 : BitVec 9)
#codec (-3 : Int)
#codec (#[1, 2] : Array Nat)
#codec "ab"
#codec (.error "x" : Except String (List Int))
#codec (none : Option None_)

#tree (⟨3, by decide⟩ : Pos) (.con 0 (.cons (.num 3) .nil))
#tree (Rose.mk [.mk []]) (.con 0 (.cons (.con 1 (.cons (.con 0 (.cons (.con 0 .nil) .nil)) (.cons (.con 0 .nil) .nil))) .nil))

/-! ## Results only -/

/-- info: result only: the constructor `Hydropus.Entry.Test.Dyn.mk` has a type as its field `ty`, and a type is no data -/
#guard_msgs in #codec (⟨Nat, 3⟩ : Dyn)
/-- info: result only: it contains the inductive family
  Vec Nat (0 + 1)
with an index, and an argument has no proof that its index is right -/
#guard_msgs in #codec (Vec.cons 3 Vec.nil : Vec Nat (0 + 1))

structure Halts where
  f : Nat
  h : ∃ n, n * f = 6

/-- info: result only: the constructor `Hydropus.Entry.Test.Halts.mk` has a proof of
  ∃ n, n * f = 6
and Lean finds no instance of `Decidable` for it, so an argument cannot be checked -/
#guard_msgs in #codec (⟨3, 2, rfl⟩ : Halts)

end Hydropus.Entry.Test
