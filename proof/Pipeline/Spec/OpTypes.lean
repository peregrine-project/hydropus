import EraseProof.MachineEnv.FOTy

/-!
# The types of the operations of the `Nat.casesOn` erasure

The `.machine` erasure of `Nat.casesOn` synthesizes `Nat.beq n 0`, `Nat.sub n 1` and
`s (Nat.sub n 1)` (`Pipeline.Spec.casesNatT`). The eraser's oracle keeps them (answers "not
erasable") when they have typed translations at a type that is not a proposition. The predicate
`TableTyped` gives the table constants a first-order type of unknown arity; `OpTypes` fixes the
types of the two that the erasure synthesizes:

* `OpTypes E B`: `B` binds `Nat` and `Bool` to inductives of Metalean's signatures at sort `0`,
  and the constants bound to `Nat.beq` and `Nat.sub` are Metalean constants without universe
  parameters of types `Nat → Nat → Bool` and `Nat → Nat → Nat`.

It stands beside `ProgEnv`, as a hypothesis on the Metalean environment of the program.

Counterpart: none (MetaRocq's `nat` is unary and has no primitive operations; MetaRocq's hypothesis
on the environment is `wf_ext Σ`).
-/

open Lean Erasure EraseProof
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)

namespace Pipeline.Spec

/-- `Nat → Nat → C` over the inductive `ηN` of `Nat`. -/
def natArrow2 {ζ : Metalean.Sigs} (ηN : Head ζ (.inductive Metalean.Nat.sig))
    (C : Metalean.Expr ζ 0 2) : Metalean.Expr ζ 0 0 :=
  .forallE (Metalean.Expr.nat ηN) (.forallE (Metalean.Expr.nat ηN) C)

/-- The constant bound to `c` is a Metalean constant without universe parameters of type `F`. -/
def ConstOfType {ζ : Metalean.Sigs} (E : Env ζ) (B : Binds ζ) (c : Name)
    (F : Metalean.Expr ζ 0 0) : Prop :=
  ∃ (kind : ConstKind) (η : Head ζ (.const kind 0)), B c = some (.const η) ∧
    E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ .const η ![] : F

/-- **The types of `Nat.beq` and `Nat.sub`**: `B` binds `Nat` and `Bool` to
inductives `ηN`, `ηB` of Metalean's signatures at sort `0`, and `Nat.beq`, `Nat.sub` to constants of
types `Nat → Nat → Bool` and `Nat → Nat → Nat`. Reference: none. -/
def OpTypes {ζ : Metalean.Sigs} (E : Env ζ) (B : Binds ζ) : Prop :=
  ∃ (ηN : Head ζ (.inductive Metalean.Nat.sig)) (ηB : Head ζ (.inductive Metalean.Bool.sig)),
    B ``Nat = some (.ind ηN 0) ∧ B ``Bool = some (.ind ηB 0) ∧
    ConstOfType E B ``Nat.beq (natArrow2 ηN (Metalean.Expr.bool ηB)) ∧
    ConstOfType E B ``Nat.sub (natArrow2 ηN (Metalean.Expr.nat ηN))

end Pipeline.Spec
