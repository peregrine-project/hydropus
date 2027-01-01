import Hydropus.Impl
import Hydropus.IO.Tree

/-! Programs with theorems that enter by their statement (`Prep.hideThm`), where the statement is no evident proposition (`¬ p`). Run by `StatedTest.lean`. -/

namespace Stated

/-! ## A mutual pair of theorems: the typed environment has no proof of a mutual block -/

mutual
theorem even : ∀ n : Nat, ¬ (n + 1 = 0)
  | 0 => fun h => nomatch h
  | n + 1 => fun h => odd n (congrArg Nat.pred h)
theorem odd : ∀ n : Nat, ¬ (n + 1 = 0)
  | 0 => fun h => nomatch h
  | n + 1 => fun h => even n (congrArg Nat.pred h)
end

def isZero : (n : Nat) → Decidable (n = 0)
  | 0 => isTrue rfl
  | n + 1 => isFalse (even n)

@[noinline] def zeroB (n : Nat) : Bool := @decide (n = 0) (isZero n)
def mutualPair : Nat := if zeroB 3 then 1 else 2

/-! ## An axiom of the user with the name that the axiom for the statement of `large` would have -/

def chain0 : Nat := 0
-- `chain310` needs more declarations than a proof may bring (`Statement.proofMax`), so a proof that mentions it is not tried
open Lean in
run_cmd for i in [0:310] do
  let name (i : Nat) := mkIdent (.mkSimple s!"chain{i}")
  Elab.Command.elabCommand (← `(def $(name (i + 1)) : Nat := $(name i)))

axiom large._stated : (2 : Nat) = 2

/-- With `even` in the proof the front `.compiler` too takes the theorem by its statement: it does not accept a theorem of a mutual block. -/
theorem large (n : Nat) : ¬ (n + 1 = 0) := fun h => (fun (_ : Nat) (_ : (2 : Nat) = 2) => even n h) chain310 large._stated

def isZero' : (n : Nat) → Decidable (n = 0)
  | 0 => isTrue rfl
  | n + 1 => isFalse (large n)

@[noinline] def zeroB' (n : Nat) : Bool := @decide (n = 0) (isZero' n)
def sameName : Nat := if zeroB' 3 then 1 else 2

/-- Here the program needs the axiom of the user too. -/
@[noinline] def withProof (n : Nat) : { _m : Nat // (2 : Nat) = 2 } := ⟨n, large._stated⟩
def bothNames : Nat := if zeroB' 3 then 1 else (withProof 2).val

/-! ## Input and output: machine words come into the program by a replacement alone, so its source goes through the rule too -/

def byWord (n : Nat) : Nat := if n < 1000 then (n.toUInt64 + n.toUInt64).toNat else n + n
@[implemented_by byWord] def slowly : Nat → Nat
  | 0 => 0
  | n + 1 => slowly n + 2
@[hydropus_impl] theorem slowly_eq (n : Nat) : slowly n = byWord n := by
  have h : slowly n = n + n := by
    induction n with
    | zero => rfl
    | succ n ih => show slowly n + 2 = _; rw [ih]; omega
  rw [h]; unfold byWord; split
  · simp; omega
  · rfl

/-- The rule does not try the proof, and the class accepts it. -/
theorem long (n : Nat) : ¬ (n + 1 = 0) := fun h => (fun (_ : Nat) => (Nat.noConfusion h : False)) chain310

def isZeroL : (n : Nat) → Decidable (n = 0)
  | 0 => isTrue rfl
  | n + 1 => isFalse (long n)
@[noinline] def zeroL (n : Nat) : Bool := @decide (n = 0) (isZeroL n)

open Hydropus.IO in
def words : Prog Nat := do
  let n ← MonadNatIO.getNat
  MonadNatIO.putNat (slowly n)
  return if zeroL n then 1 else 2

end Stated

#guard Stated.mutualPair == 2
#guard Stated.sameName == 2
#guard Stated.bothNames == 2
