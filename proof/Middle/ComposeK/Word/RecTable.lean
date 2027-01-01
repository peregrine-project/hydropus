import Middle.ComposeK.Word.RecOp

/-!
# Operations by recursion: the entries

Each entry is the skeleton of a definition and a proof in Lean that it computes the operation (`RecOp.lean`). No entry has a judgement of its own.

* `log2S`: a recursion on a fuel;
* `eagerS`: `WellFounded.Nat.eager`, which every recursion by `WellFounded.Nat.fix` uses;
* `gcdS`: a well-founded recursion;
* `mulS`: a structural recursion;
* `bitS`: `Nat.bitwise f` for any `f`, a well-founded recursion with two tests and a composed condition.

Counterpart: Metalean's `Checker/Fast/Acceleration`, one file for each operation.
-/

set_option autoImplicit false

open Lean AsmNat
open Middle.Word (OpChk)

namespace Middle.Prim.Rec

theorem length_two {xs : List Nat} (h : xs.length = 2) : ∃ a b, xs = [a, b] := List.length_eq_two.1 h
theorem length_three {xs : List Nat} (h : xs.length = 3) : ∃ a b c, xs = [a, b, c] := List.length_eq_three.1 h
theorem length_one {xs : List Nat} (h : xs.length = 1) : ∃ a, xs = [a] := List.length_eq_one_iff.1 h

/-- `Nat.log2`: the recursion on the fuel `n` divides the number by two while it is at least two. -/
def log2S : Spec where
  op := opLog2
  inner := .recr
  N := 2
  top := .cases 0 (.tree (.leaf (.num (.lit 0))))
    (.tree (.test opBle (.lit 2) (.arg 1) (.leaf (.num (.lit 0))) (.leaf (.succ (.self [.arg 0, .bin opDiv (.arg 1) (.lit 2)])))))
  body := .tree (.leaf (.self [.arg 0, .arg 0]))
  μ xs := xs.getD 0 0
  adm xs := decide (xs.getD 1 0 ≤ xs.getD 0 0)
  g xs := .nat (Nat.log2 (xs.getD 1 0))
  hg xs hl ha := by
    obtain ⟨f, n, rfl⟩ := length_two hl
    replace ha : n ≤ f := of_decide_eq_true ha
    cases f with
    | zero =>
      obtain rfl : n = 0 := Nat.le_zero.1 ha
      rfl
    | succ f =>
      by_cases h : 2 ≤ n
      · have hb : Nat.ble 2 n = true := Nat.ble_eq_true_of_le h
        have hd : n / 2 ≤ f := by omega
        have e : Nat.log2 n = Nat.log2 (n / 2) + 1 := by rw [Nat.log2_def, ite_eq_left h]
        simp [Top.eval, Tree.eval, TE.eval, KE.eval, opBle, opDiv, op2, natOf, hb, below, hd, e]
      · have hb : Nat.ble 2 n = false := Bool.eq_false_iff.2 fun h' => h (Nat.le_of_ble_eq_true h')
        have e : Nat.log2 n = 0 := by rw [Nat.log2_def, ite_eq_right h]
        simp [Top.eval, Tree.eval, TE.eval, KE.eval, opBle, op2, hb, e]
  hop xs hl := by
    obtain ⟨n, rfl⟩ := length_one hl
    exact ⟨.nat (Nat.log2 n), by simp [Top.eval, Tree.eval, TE.eval, KE.eval, calls], rfl⟩

/-- `WellFounded.Nat.eager`: the identity, by a test that is always true. -/
def opEager : NatOp := op1 ``WellFounded.Nat.eager fun a => .nat a

def eagerS : Spec where
  op := opEager
  inner := .self
  N := 1
  top := .tree (.test opBeq (.arg 0) (.arg 0) (.leaf (.num (.arg 0))) (.leaf (.num (.arg 0))))
  μ _ := 0
  g xs := .nat (xs.getD 0 0)
  hg xs hl _ := by
    obtain ⟨n, rfl⟩ := length_one hl
    simp [Top.eval, Tree.eval, TE.eval, KE.eval, opBeq, op2]
  hop xs hl := by
    obtain ⟨n, rfl⟩ := length_one hl
    exact ⟨.nat n, by simp [Top.eval, Tree.eval, TE.eval, KE.eval, calls, idK, opEager, op1], rfl⟩

/-- `Nat.gcd`: `WellFounded.Nat.fix` with the first number as the measure. -/
def gcdS : Spec where
  op := opGcd
  inner := .go ``WellFounded.Nat.fix.go
  N := 3
  top := .cases 0 .absurd (.tree (.test opBeq (.arg 1) (.lit 0) (.leaf (.self [.arg 0, .bin opMod (.arg 2) (.arg 1), .arg 1]))
    (.leaf (.num (.arg 2)))))
  body := .tree (.leaf (.self [.un opEager (.succ (.arg 0)), .arg 0, .arg 1]))
  μ xs := xs.getD 0 0
  adm xs := decide (xs.getD 1 0 < xs.getD 0 0)
  g xs := .nat (Nat.gcd (xs.getD 1 0) (xs.getD 2 0))
  hg xs hl ha := by
    obtain ⟨f, m, n, rfl⟩ := length_three hl
    replace ha : m < f := of_decide_eq_true ha
    cases f with
    | zero => exact absurd ha (Nat.not_lt_zero _)
    | succ f =>
      cases m with
      | zero => simp [Top.eval, Tree.eval, TE.eval, KE.eval, opBeq, op2]
      | succ m =>
        have hlt : n % (m + 1) < f := Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.succ_pos m)) (Nat.le_of_lt_succ ha)
        have e : Nat.gcd (m + 1) n = Nat.gcd (n % (m + 1)) (m + 1) := Nat.gcd_rec _ _
        simp [Top.eval, Tree.eval, TE.eval, KE.eval, opBeq, opMod, op2, natOf, below, hlt, e]
  hop xs hl := by
    obtain ⟨m, n, rfl⟩ := length_two hl
    exact ⟨.nat (Nat.gcd m n), by simp [Top.eval, Tree.eval, TE.eval, KE.eval, calls, opEager, op1, natOf], rfl⟩

/-- `Nat.mul`: structural recursion on the second number, in the operation itself. -/
def mulS : Spec where
  op := opMul
  inner := .self
  N := 2
  top := .cases 1 (.tree (.leaf (.num (.lit 0)))) (.tree (.leaf (.bin opAdd (.self (.arg 0 :: .arg 1 :: .nil)) (.num (.arg 0)))))
  μ xs := xs.getD 1 0
  g xs := .nat (xs.getD 0 0 * xs.getD 1 0)
  hg xs hl _ := by
    obtain ⟨a, b, rfl⟩ := length_two hl
    cases b with
    | zero => simp [Top.eval, Tree.eval, TE.eval, KE.eval]
    | succ b => simp [Top.eval, Tree.eval, TE.eval, KE.eval, opAdd, op2, natOf, below, Nat.mul_succ]
  hop xs hl := by
    obtain ⟨a, b, rfl⟩ := length_two hl
    exact ⟨.nat (a * b), by simp [Top.eval, Tree.eval, TE.eval, KE.eval, calls, idK, opMul, op2], rfl⟩

/-! ### The operations on bits -/

section Bit
variable (f : Bool → Bool → Bool)

/-- A test by `Nat.beq`. -/
theorem eval_beq (self : List Nat → Option Val) (vs : List Nat) (a b : KE) (t e : Tree) :
    (Tree.test opBeq a b e t).eval self vs = if a.eval vs = b.eval vs then t.eval self vs else e.eval self vs := by
  rw [Tree.eval]
  by_cases h : a.eval vs = b.eval vs
  · have : opBeq.f [a.eval vs, b.eval vs] = .bool true := by simp [opBeq, op2, h]
    rw [this, ite_eq_left h]
  · have : opBeq.f [a.eval vs, b.eval vs] = .bool false := by simp [opBeq, op2, h]
    rw [this, ite_eq_right h]

/-- The call at the halves. -/
def halfCall : TE := .self (.arg 0 :: .bin opDiv (.arg 1) (.lit 2) :: .bin opDiv (.arg 2) (.lit 2) :: .nil)

/-- The result for the lowest bit `c`. -/
def bitLeaf (c : Bool) : Tree := .leaf (if c then .succ (.bin opAdd halfCall halfCall) else .bin opAdd halfCall halfCall)

/-- The number `arg i` is odd. -/
def oddE (i : Nat) : BE := .test opBeq (.bin opMod (.arg i) (.lit 2)) (.lit 1)

/-- **`Nat.bitwise f`** for the operation `op`: `WellFounded.Nat.fix` with the first number as the measure. -/
def bitTop : Top := .cases 0 .absurd (.tree (.test opBeq (.arg 1) (.lit 0)
  (.test opBeq (.arg 2) (.lit 0)
    (.cond (.fn f (oddE 1) (oddE 2)) (bitLeaf false) (bitLeaf true))
    (.leaf (.num (if f true false then .arg 1 else .lit 0))))
  (.leaf (.num (if f false true then .arg 2 else .lit 0)))))

theorem bitLeaf_eval {self : List Nat → Option Val} {k n m r : Nat} (hs : self (k :: n / 2 :: m / 2 :: .nil) = some (.nat r)) (c : Bool) :
    (bitLeaf c).eval self (k :: n :: m :: .nil) = some (.nat (if c then r + r + 1 else r + r)) := by
  have hh : halfCall.eval self (k :: n :: m :: .nil) = some (.nat r) := by
    simpa [halfCall, TE.eval, KE.eval, opDiv, op2, natOf] using hs
  cases c <;> simp [bitLeaf, Tree.eval, TE.eval, hh, opAdd, op2, natOf]

theorem bitCond_eval {self : List Nat → Option Val} {k n m r : Nat} (hs : self (k :: n / 2 :: m / 2 :: .nil) = some (.nat r)) :
    (Tree.cond (.fn f (oddE 1) (oddE 2)) (bitLeaf false) (bitLeaf true)).eval self (k :: n :: m :: .nil) =
      some (.nat (if f (decide (n % 2 = 1)) (decide (m % 2 = 1)) then r + r + 1 else r + r)) := by
  have h : (BE.fn f (oddE 1) (oddE 2)).eval (k :: n :: m :: .nil) = f (decide (n % 2 = 1)) (decide (m % 2 = 1)) := by
    simp [BE.eval, oddE, KE.eval, opBeq, opMod, op2, natOf, boolOf, Bool.beq_eq_decide_eq]
  rw [Tree.eval, h, bitLeaf_eval hs, bitLeaf_eval hs]
  split <;> simp

theorem bitTop_eval (k n m : Nat) (h : n < k) :
    (bitTop f).eval (below 3 (fun xs => xs.getD 0 0) (fun xs => decide (xs.getD 1 0 < xs.getD 0 0))
      (fun xs => .nat (Nat.bitwise f (xs.getD 1 0) (xs.getD 2 0))) k) (k :: n :: m :: .nil) = some (.nat (Nat.bitwise f n m)) := by
  cases k with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ k =>
    rw [Nat.bitwise]
    simp only [bitTop, Top.eval, List.getD_cons_zero, List.set_cons_zero, eval_beq]
    by_cases hn : n = 0
    · subst hn
      cases h1 : f false true <;> simp [Tree.eval, TE.eval, KE.eval]
    · by_cases hm : m = 0
      · subst hm
        cases h1 : f true false <;> simp [Tree.eval, TE.eval, KE.eval, hn]
      · have hlt : n / 2 < k := by omega
        have hs : below 3 (fun xs => xs.getD 0 0) (fun xs => decide (xs.getD 1 0 < xs.getD 0 0))
            (fun xs => .nat (Nat.bitwise f (xs.getD 1 0) (xs.getD 2 0))) (k + 1) (k :: n / 2 :: m / 2 :: .nil) =
            some (.nat (Nat.bitwise f (n / 2) (m / 2))) := by simp [below, hlt]
        rw [bitCond_eval f hs]
        simp [KE.eval, hn, hm]

/-- The specification of an operation that is `Nat.bitwise f`. -/
def bitS (op : NatOp) (har : op.ar = 2) (hop : ∀ a b, op.f [a, b] = .nat (Nat.bitwise f a b)) : Spec where
  op := op
  inner := .go ``WellFounded.Nat.fix.go
  N := 3
  top := bitTop f
  body := .tree (.leaf (.self (.un opEager (.succ (.arg 0)) :: .arg 0 :: .arg 1 :: .nil)))
  μ xs := xs.getD 0 0
  adm xs := decide (xs.getD 1 0 < xs.getD 0 0)
  g xs := .nat (Nat.bitwise f (xs.getD 1 0) (xs.getD 2 0))
  hg xs hl ha := by
    obtain ⟨k, n, m, rfl⟩ := length_three hl
    exact bitTop_eval f k n m (of_decide_eq_true ha)
  hop xs hl := by
    obtain ⟨n, m, rfl⟩ := length_two (hl.trans har)
    exact ⟨.nat (Nat.bitwise f n m), by simp [Top.eval, Tree.eval, TE.eval, KE.eval, calls, opEager, op1, natOf], hop n m⟩

theorem bitLeaf_ops (c : Bool) : ∀ o ∈ (bitLeaf c).ops, o ∈ opBeq :: opMod :: opDiv :: opAdd :: .nil := by
  cases c <;> simp [bitLeaf, halfCall, Tree.ops, TE.ops, KE.ops]

theorem oddE_ops (i : Nat) : ∀ o ∈ (oddE i).ops, o ∈ opBeq :: opMod :: opDiv :: opAdd :: .nil := by simp [oddE, BE.ops, KE.ops]

theorem bitTop_ops : ∀ o ∈ (bitTop f).ops, o ∈ opBeq :: opMod :: opDiv :: opAdd :: .nil := by
  have hc : ∀ o ∈ (Tree.cond (.fn f (oddE 1) (oddE 2)) (bitLeaf false) (bitLeaf true)).ops, o ∈ opBeq :: opMod :: opDiv :: opAdd :: .nil := by
    simp only [Tree.ops, BE.ops, List.forall_mem_append]
    exact ⟨⟨⟨oddE_ops 1, oddE_ops 2⟩, bitLeaf_ops _⟩, bitLeaf_ops _⟩
  unfold bitTop
  generalize Tree.cond (.fn f (oddE 1) (oddE 2)) (bitLeaf false) (bitLeaf true) = t at hc
  simp only [Top.ops, Tree.ops, KE.ops, TE.ops, List.forall_mem_cons, List.forall_mem_append]
  refine ⟨by simp, by simp, ⟨⟨by simp, by simp⟩, by simp, ⟨⟨by simp, by simp⟩, hc⟩, ?_⟩, ?_⟩
  · split <;> simp [KE.ops]
  · split <;> simp [KE.ops]

end Bit

/-- The entries of the table. -/
def log2R : OpChk := log2S.entry List.nil (opBle :: opDiv :: .nil) (by simp) (by simp [Spec.ops, log2S, Top.ops, Tree.ops, TE.ops, KE.ops])

def gcdR : OpChk := gcdS.entry (eagerS :: .nil) (opBeq :: opMod :: .nil)
  (by simp [Spec.ops, eagerS, Top.ops, Tree.ops, TE.ops, KE.ops, idK, opEager, op1])
  (by simp [Spec.ops, gcdS, eagerS, Top.ops, Tree.ops, TE.ops, KE.ops])

def mulR : OpChk := mulS.entry List.nil (opAdd :: .nil) (by simp) (by simp [Spec.ops, mulS, Top.ops, Tree.ops, TE.ops, KE.ops, idK])

/-- An operation that is `Nat.bitwise f`: `land`, `lor`, `xor`. -/
def bitR (op : NatOp) (f : Bool → Bool → Bool) (har : op.ar = 2) (hop : ∀ a b, op.f [a, b] = .nat (Nat.bitwise f a b)) : OpChk :=
  (bitS f op har hop).entry (eagerS :: .nil) (opBeq :: opMod :: opDiv :: opAdd :: .nil)
    (by simp [Spec.ops, eagerS, Top.ops, Tree.ops, TE.ops, KE.ops, idK, opEager, op1])
    (fun o ho => (List.mem_append.1 ho).elim (fun h => .inl (bitTop_ops f o h)) fun h =>
      .inr ⟨eagerS, by simp, (by simpa [bitS, Top.ops, Tree.ops, TE.ops, KE.ops] using h : o = opEager).symm⟩)

def landR : OpChk := bitR opLand and rfl fun _ _ => rfl
def lorR : OpChk := bitR opLor or rfl fun _ _ => rfl
def xorR : OpChk := bitR opXor bne rfl fun _ _ => rfl

end Middle.Prim.Rec
