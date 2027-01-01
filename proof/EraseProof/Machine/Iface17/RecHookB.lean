import EraseProof.Machine.Iface10.RecSimpleB

/-!
# The check of the hook at the recursors: the functions

`recHookB` is the check of `HookT` on a closure (`HookR6.lean` has the description and the soundness). The functions are in a
file of their own, so that a module that evaluates them in the kernel does not import the proofs.

Counterpart: none.
-/

open Lean Erasure EraseProof
open Metalean (Head)

namespace EraseProof.Machine.Iface17

open EraseProof.Machine.Iface10

variable {ζ : Metalean.Sigs}

/-- An inductive type without parameters and indices that has a constructor without fields. -/
def nullTyB {ℓ n : Nat} : Metalean.Expr ζ ℓ n → Bool
  | .ind (ι := ι) _ s _ _ _ => decide (ι.nparams = 0) && decide (ι.nindices s = 0) &&
      decide (∃ c : Fin (ι.nctors s), (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nrecFields = 0)
  | _ => false

/-- **The check of `Route6`** on a block of the environment. -/
def route6B (E : Metalean.Env ζ) {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) : Bool :=
  decide (∀ s, ι.nindices s = 0) && decide (∀ t c f, (ι.ctors t c).recursiveArity f = 0) &&
    decide (∀ s, ∃ c : Fin (ι.nctors s), (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nrecFields = 0) &&
    decide (∀ t c f, nullTyB (((E.get η).block.ctors t c).ordinary f).type = true)

/-- `route6B` at the block of a recursor of the name table. -/
def route6AtB (E : Metalean.Env ζ) (B : Binds ζ) (c : Name) : Bool :=
  match B c with
  | some (.recr η _ _) => route6B E η
  | _ => false

/-- **The check of `HookT` on a closure**: every recursor other than `Nat.rec` is in `RecSimple`
or its block passes `route6B`. Counterpart: none. -/
def recHookB (view : EnvView) (cfg : ErasureConfig) (E : Metalean.Env ζ) (B : Binds ζ)
    (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => match ci with
    | .recInfo rv => rv.name == ``Nat.rec || recSimpleB view cfg decls rv.name rv ||
        route6AtB E B rv.name
    | _ => true

end EraseProof.Machine.Iface17
