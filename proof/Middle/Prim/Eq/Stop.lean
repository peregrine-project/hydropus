import EraseProof.MachineEnv.DivGo

/-!
# The conversion checker with opaque constants

`SlowF`'s `isDefEq` unfolds both sides to weak head normal form before it compares them. At a term
such as `x % 2 ^ 64` or `Nat.xor x y` this starts the recursion of the operation on an open term, or a
unary `2 ^ 64`. `recStop st k` is `SlowF.recF k` with one change: a constant whose position is in
`st` is not unfolded. A run is less complete and never wrong: a result carries its derivation.

Counterpart: the `opaque` (or `strategy`) hints of Rocq's kernel conversion; reducibility in Lean's
kernel is a heuristic order, here it is a bound.
-/

open Metalean (Head EnvWF Ctx Sigs Env Expr Defeq)
open Metalean.Frontend (Failure)
open EraseProof.ProgModel

namespace Middle.Prim.Eq

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- One level of the checker with the constants at the positions `st` opaque. -/
def stepStop (st : List Nat) (R : SlowF.Rec E ℓ) : SlowF.Rec E ℓ :=
  { R.step with
    whnfCore := fun {_n} e =>
      match e with
      | .const η ls =>
        if st.contains (hidx η) then .ok ⟨.const η ls, .refl⟩
        else SlowF.whnfCoreStep R (.const η ls)
      | e => SlowF.whnfCoreStep R e }

/-- The checker with opaque constants at fuel `k`. -/
def recStop (st : List Nat) : Nat → SlowF.Rec E ℓ
  | 0 => SlowF.Rec.bot
  | k + 1 => stepStop st (recStop st k)

/-- `defeqCheck` with opaque constants. -/
def convCheck (st : List Nat) (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) (T a b : Expr ζ 0 n) : Except Failure (PLift (E[Γ] ⊢ a ≡ b : T)) := do
  let ⟨ha⟩ ← SlowF.checkTypedP (recStop st k) hE hΓ a T
  let ⟨T', hb⟩ ← (recStop st k).infer hE hΓ b
  (recStop st k).isDefEqTyped hE hΓ T a b ha ⟨T', hb⟩

/-- Typing with opaque constants. -/
def typCheck (st : List Nat) (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) (e T : Expr ζ 0 n) : Except Failure (PLift (E[Γ] ⊢ e : T)) :=
  SlowF.checkTypedP (recStop st k) hE hΓ e T

/-- The positions of the constants with the names `ns`. -/
def stopOf (B : EraseProof.Binds ζ) (ns : List Lean.Name) : List Nat :=
  ns.filterMap fun n => match B n with
    | some (.const η) => some (hidx η)
    | _ => none

/-- The operations on `Nat` that have equations. -/
def natStops : List Lean.Name :=
  [``Nat.add, ``Nat.mod, ``Nat.pow, ``Nat.xor, ``Nat.shiftLeft, ``Nat.div, ``Nat.mul, ``Nat.sub,
    ``Nat.land, ``Nat.lor, ``Nat.shiftRight]

/-- The operations on words that have equations. -/
def wordStops : List Lean.Name :=
  [``UInt64.add, ``UInt64.xor, ``UInt64.shiftLeft, ``UInt64.ofNat, ``UInt64.lor, ``UInt64.land,
    ``UInt64.shiftRight, ``UInt64.complement]

end Middle.Prim.Eq
