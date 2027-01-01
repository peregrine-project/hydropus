import Hydropus.IO.ReturnsTyInst
import Middle.E2E.DecRun

/-!
# A bound on the bytes gives no bound on the references

* `alloc_overflow`: the request that `pg_inc` makes at the `2^32`-th reference to an object fails in every memory, so no count wraps around in a run that returns.
* **`loop_cost`**: a loop on λpure whose cost is one number of bytes at all inputs, and at least `n` references at the input `n`. `CostObs` counts each argument
  of each call in the whole run, not the references that are live. So `R < 2^32` is false for long runs, whatever the memory is, and `CostFits` cannot be an
  axiom of a use.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open Veir PureVeir PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open LcnfProof.PassB (mainName)
open Hydropus.IO.Data

namespace Hydropus.IO.Word

/-- **A request of `2^64 - 1` bytes fails**, in every memory and for every heap limit. -/
theorem alloc_overflow (m : MemoryState) (n : BitVec 64) (hn : n.toNat = 2 ^ 64 - 1) : pgAlloc #[.int 64 (.val n)] m = .fail none := by
  have h0 := PureVeir.Proof.arena_le_nextBase m
  have h1 : 0 < MemoryState.arenaSize.toNat := by decide
  have h : m.nextBase + (UInt64.ofBitVec n).toNat + 1 > 2 ^ 64 ∨ m.nextBase + (UInt64.ofBitVec n).toNat + 1 > m.heapLimit := .inl (by
    rw [show (UInt64.ofBitVec n).toNat = n.toNat from rfl, hn]; omega)
  have h2 : m.alloc (UInt64.ofBitVec n) = .fail none := by
    unfold MemoryState.alloc
    exact ite_eq_left h
  simp only [pgAlloc]
  rw [h2]
  rfl

/-- `loop 0 = 0`, `loop (n + 1) = loop n`. -/
def loopD : Decl .impure := D 0 (lam 0) #[0] <| L 0 1 (.lit (.nat 0)) <| L 0 2 (t := ImpureType.uint8) (.fap ``Nat.beq #[A 0, A 1]) <| onBool 2
  (L 0 3 (.lit (.nat 1)) <| L 0 4 (.fap ``Nat.sub #[A 0, A 3]) <| L 0 5 (.fap (lam 0) #[A 4]) <| .return (V 5))
  (.return (V 1))
def loopDs : List (Decl .impure) := .cons loopD <| .cons (mainD 6 (lam 0)) .nil

theorem loop_refs : ∀ n : ℕ, ∃ k b, n ≤ b ∧ ∀ j, callDeclS (progC loopDs) (k + j) (lam 0) (.cons (.num n) .nil) = .ok (.num 0, b)
  | 0 => by
    refine ⟨8, 3, by omega, fun j => ?_⟩
    rw [show 8 + j = j + 8 by omega, callDeclS, show (progC loopDs).decl? (lam 0) = some loopD from rfl]
    run [loopD, prim_beq (ds := loopDs) rfl _ _ _]
  | n + 1 => by
    obtain ⟨k, b, hb, ih⟩ := loop_refs n
    refine ⟨k + 9, b + 7, by omega, fun j => ?_⟩
    have h : ∀ i, callDeclS (progC loopDs) (k + j + i) (lam 0) (.cons (.num n) .nil) = .ok (.num 0, b) := fun i => Nat.add_assoc k j i ▸ ih (j + i)
    rw [show k + 9 + j = k + j + 9 by omega, callDeclS, show (progC loopDs).decl? (lam 0) = some loopD from rfl]
    run [loopD, prim_beq (ds := loopDs) rfl _ _ _, prim_sub (ds := loopDs) rfl _ _ _, h]
    omega

theorem loop_bytes : ∀ n < 2 ^ 63, ∃ k, ∀ j, bytesCall noX (progC loopDs) (k + j) (lam 0) (.cons (.num n) .nil) = 0 := by
  have b1 := fun i a b => callDeclS_sound (prim_beq (ds := loopDs) rfl i a b)
  have b2 := fun i a b => callDeclS_sound (prim_sub (ds := loopDs) rfl i a b)
  obtain ⟨d1, d2⟩ : (progC loopDs).decl? ``Nat.beq = none ∧ (progC loopDs).decl? ``Nat.sub = none := ⟨rfl, rfl⟩
  have p1 : ∀ a b, RcRet.primB ``Nat.beq (.cons (.num a) (.cons (.num b) .nil)) = 0 := fun a b => by simp [RcRet.primB, natCall?, RcRet.primNB]
  intro n
  induction n with
  | zero =>
    refine fun _ => ⟨8, fun j => ?_⟩
    rw [show 8 + j = j + 8 by omega, bytesCall, show (progC loopDs).decl? (lam 0) = some loopD from rfl]
    run [loopD, noX, bytesCode, bytesLet, bytesCall, evalLet, b1, d1, p1, altForTag]
  | succ n ih =>
    intro hn
    obtain ⟨k, ih⟩ := ih (by omega)
    have p2 : RcRet.primB ``Nat.sub (.cons (.num (n + 1)) (.cons (.num 1) .nil)) = 0 := by
      rw [RcRet.primB_two rfl]; exact ite_eq_left ⟨hn, by decide⟩
    refine ⟨k + 9, fun j => ?_⟩
    have h : ∀ i, bytesCall noX (progC loopDs) (k + j + i) (lam 0) (.cons (.num n) .nil) = 0 := fun i => Nat.add_assoc k j i ▸ ih (j + i)
    rw [show k + 9 + j = k + j + 9 by omega, bytesCall, show (progC loopDs).decl? (lam 0) = some loopD from rfl]
    have q1 : ∀ i, bytesCall noX (progC loopDs) (i + 1) ``Nat.beq (.cons (.num (n + 1)) (.cons (.num 0) .nil)) = 0 := fun i => by simp [bytesCall, noX, d1, p1]
    have q2 : ∀ i, bytesCall noX (progC loopDs) (i + 1) ``Nat.sub (.cons (.num (n + 1)) (.cons (.num 1) .nil)) = 0 := fun i => by simp [bytesCall, noX, d2, p2]
    run [loopD, noX, bytesCode, bytesLet, evalLet, b1, b2, q1, q2, h, altForTag]
    split <;> rfl

/-- **The bytes do not depend on the input, and the references are at least the input.** By `CostObs.det` there is no other cost. -/
theorem loop_cost : ∃ A, ∀ n < 2 ^ 63, ∃ R, CostObs (progC loopDs) (atObs n) (.num 0) R A ∧ n ≤ R := by
  refine ⟨bytesCall noX (progC loopDs) 3 mainName .nil + 0 + frameB 1, fun n hn => ?_⟩
  obtain ⟨k, b, hb, h⟩ := loop_refs n
  obtain ⟨k', h'⟩ := loop_bytes n hn
  have hd : (progC loopDs).decl? (lam 0) = some loopD := rfl
  have h1 : callDeclS (progC loopDs) 3 mainName .nil = .ok (.pap (lam 0) .nil, 1) := by
    simp [callDeclS, show (progC loopDs).decl? mainName = some (mainD 6 (lam 0)) from rfl, mainD, D, L, evalCodeS, evalLetS, argVals, bindParams, declParams,
      IEnv.find?, IProg.arity?, hd, loopD, bind, Res.bind, pure]
  have e : k + k' + 1 = k + (k' + 1) := by omega
  have h2 : callDeclS (progC loopDs) (k + k' + 1) (lam 0) (.cons (.num n) .nil) = .ok (.num 0, b) := e ▸ h (k' + 1)
  have h3 : bytesCall noX (progC loopDs) (k + k' + 1) (lam 0) (.cons (.num n) .nil) = 0 := by
    rw [show k + k' + 1 = k' + (k + 1) by omega]; exact h' _
  have ha : (progC loopDs).arity? (lam 0) = some 1 := by simp [IProg.arity?, hd, loopD, D]
  obtain ⟨b', hb', h4⟩ : ∃ b', b ≤ b' ∧ applyValS (progC loopDs) (k + k' + 2) (.pap (lam 0) .nil) (.cons (.num n) .nil) = .ok (.num 0, b') := by
    simp [applyValS, ha, h2, bind, Res.bind]
  have h5 : bytesApply noX (progC loopDs) (k + k' + 2) (.pap (lam 0) .nil) (.cons (.num n) .nil) = frameB 1 := by
    simp [bytesApply, ha, stepsB, h3]
    cases callDecl (progC loopDs) (k + k' + 1) (lam 0) (.cons (.num n) .nil) <;> simp
  have h6 := CostObs.app (.main h1) .num h4
  rw [h5] at h6
  exact ⟨_, h6, by omega⟩

end Hydropus.IO.Word
