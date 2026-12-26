import Pipeline.Spec.Machine

/-!
# Primitive recursive definitions of the operations of the kernel table

* `PR`: primitive recursive definitions (variables, `0`, successor, recursion, a call of a two-place
  definition), with their value `PR.den`;
* `addP`, ..., `xorP` and `den_add`, ..., `den_xor`: the definitions of the operations, with their values;
* `opTab`, `opPR`: the table; `opPR_spec`: **the definitions compute the operations of the kernel table**.

`LamOps.lean` gives each definition a λ□ term. `Nat.log2` is not here: the environment check rejects programs
that bind it. Counterpart: none.
-/

open Lean AsmNat Pipeline.Spec

namespace Middle.Typed

/-- **Primitive recursive definitions** with de Bruijn variables. -/
inductive PR where
  | var : Nat → PR
  | zero : PR
  | succ : PR → PR
  /-- `prec z s m`: in `s` the variable `0` is the value of the recursion and `1` the predecessor. -/
  | prec : PR → PR → PR → PR
  /-- `call f a b`: the two-place definition `f` at `a`, `b`; in `f` the variable `0` is the second argument. -/
  | call : PR → PR → PR → PR

/-- Primitive recursion on numbers. -/
def iterN (a : Nat) (g : Nat → Nat → Nat) : Nat → Nat
  | 0 => a
  | n + 1 => g n (iterN a g n)

namespace PR

/-- The value of a definition. -/
def den : PR → List Nat → Nat
  | var i, γ => γ.getD i 0
  | zero, _ => 0
  | succ a, γ => den a γ + 1
  | prec z s m, γ => iterN (den z γ) (fun n r => den s (r :: n :: γ)) (den m γ)
  | call f a b, γ => den f (den b γ :: den a γ :: List.nil)

/-- The variables are below `k`. -/
def bnd : PR → Nat → Bool
  | var i, k => decide (i < k)
  | zero, _ => true
  | succ a, k => bnd a k
  | prec z s m, k => bnd z k && bnd s (k + 2) && bnd m k
  | call f a b, k => bnd f 2 && bnd a k && bnd b k

/-! ## The definitions of the operations

The first argument `x` is the variable `1`, the second `y` the variable `0`. -/

def addP : PR := .prec (.var 1) (.succ (.var 0)) (.var 0)
def subP : PR := .prec (.var 1) (.prec .zero (.var 1) (.var 0)) (.var 0)
def mulP : PR := .prec .zero (.call addP (.var 0) (.var 3)) (.var 0)
def powP : PR := .prec (.succ .zero) (.call mulP (.var 0) (.var 3)) (.var 0)
/-- `(x - y) + (y - x)`: zero exactly when `x = y`. -/
def distP : PR := .call addP (.call subP (.var 1) (.var 0)) (.call subP (.var 0) (.var 1))
/-- The remainder of `x`, counted up: `0` when the next one would be `y`. -/
def modP : PR :=
  .prec .zero (.prec .zero (.succ (.var 2)) (.call distP (.succ (.var 0)) (.var 2))) (.var 1)
/-- The quotient: one more each time the remainder returns to `0`. -/
def divP : PR :=
  .prec .zero (.prec (.succ (.var 0)) (.var 2)
    (.call distP (.succ (.call modP (.var 1) (.var 2))) (.var 2))) (.var 1)
def shlP : PR := .prec (.var 1) (.call addP (.var 0) (.var 0)) (.var 0)
def shrP : PR := .prec (.var 1) (.call divP (.var 0) (.succ (.succ .zero))) (.var 0)
/-- The largest `d ≤ x + y` that divides `x` and `y`. -/
def gcdP : PR :=
  .prec .zero (.prec (.succ (.var 1)) (.var 2) (.call addP (.call modP (.var 3) (.succ (.var 1)))
    (.call modP (.var 2) (.succ (.var 1))))) (.call addP (.var 1) (.var 0))
/-- The bit `y` of `x`. -/
def bitP : PR :=
  .call modP (.call divP (.var 1) (.call powP (.succ (.succ .zero)) (.var 0))) (.succ (.succ .zero))
/-- The number whose bits are `f` of the bits of `x` and `y`, below `x + y` bits. -/
def bitsP (f : PR) : PR :=
  .prec .zero (.call addP (.var 0) (.call mulP (.call powP (.succ (.succ .zero)) (.var 1))
    (.call f (.call bitP (.var 3) (.var 1)) (.call bitP (.var 2) (.var 1))))) (.call addP (.var 1) (.var 0))
def landP : PR := bitsP mulP
def lorP : PR := bitsP (.call subP (.call addP (.var 1) (.var 0)) (.call mulP (.var 1) (.var 0)))
def xorP : PR := bitsP (.call modP (.call addP (.var 1) (.var 0)) (.succ (.succ .zero)))

variable (x y : Nat)

theorem den_add : addP.den (y :: x :: List.nil) = x + y := by
  show iterN x (fun _ r => r + 1) y = x + y
  induction y with
  | zero => rfl
  | succ y ih => rw [iterN, ih]; rfl

theorem den_pred (n : Nat) : iterN 0 (fun n _ => n) n = n - 1 := by cases n <;> rfl

theorem den_sub : subP.den (y :: x :: List.nil) = x - y := by
  show iterN x (fun _ r => iterN 0 (fun n _ => n) r) y = x - y
  induction y with
  | zero => rfl
  | succ y ih => rw [iterN, ih, den_pred]; omega

theorem den_mul : mulP.den (y :: x :: List.nil) = x * y := by
  show iterN 0 (fun _ r => addP.den (x :: r :: List.nil)) y = x * y
  induction y with
  | zero => rfl
  | succ y ih => rw [iterN, ih, den_add]; rfl

theorem den_pow : powP.den (y :: x :: List.nil) = x ^ y := by
  show iterN 1 (fun _ r => mulP.den (x :: r :: List.nil)) y = x ^ y
  induction y with
  | zero => rfl
  | succ y ih => rw [iterN, ih, den_mul]; rfl

theorem den_dist : distP.den (y :: x :: List.nil) = (x - y) + (y - x) := by
  show addP.den (subP.den (x :: y :: List.nil) :: subP.den (y :: x :: List.nil) :: List.nil) = _
  rw [den_add, den_sub, den_sub]

/-- A recursion that does not use its arguments is a test for zero. -/
theorem iterN_test (a b n : Nat) : iterN a (fun _ _ => b) n = if n = 0 then a else b := by
  cases n <;> simp [iterN]

theorem succ_mod_ite : (x + 1) % y = if x % y + 1 = y then 0 else x % y + 1 := by
  rw [← Nat.mod_add_mod]
  by_cases h : x % y + 1 = y
  · rw [ite_eq_left h, h, Nat.mod_self]
  · rw [ite_eq_right h]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp
    · have := Nat.mod_lt x hy
      exact Nat.mod_eq_of_lt (by omega)

theorem den_mod : modP.den (y :: x :: List.nil) = x % y := by
  show iterN 0 (fun _ r => iterN 0 (fun _ _ => r + 1) (distP.den (y :: (r + 1) :: List.nil))) x = _
  induction x with
  | zero => simp [iterN]
  | succ x ih =>
    rw [iterN, ih, iterN_test, den_dist, succ_mod_ite]
    by_cases h : x % y + 1 = y
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem den_div : divP.den (y :: x :: List.nil) = x / y := by
  show iterN 0 (fun n r => iterN (r + 1) (fun _ _ => r)
    (distP.den (y :: (modP.den (y :: n :: List.nil) + 1) :: List.nil))) x = _
  induction x with
  | zero => simp [iterN]
  | succ x ih =>
    rw [iterN, ih, iterN_test, den_dist, den_mod, Nat.succ_div]
    by_cases h : x % y + 1 = y
    · have : y ∣ x + 1 := by rw [Nat.dvd_iff_mod_eq_zero, succ_mod_ite, ite_eq_left h]
      simp [h, this]
    · have : ¬ y ∣ x + 1 := by rw [Nat.dvd_iff_mod_eq_zero, succ_mod_ite, ite_eq_right h]; omega
      rw [ite_eq_right (by omega), ite_eq_right this, Nat.add_zero]

theorem den_shl : shlP.den (y :: x :: List.nil) = x <<< y := by
  show iterN x (fun _ r => addP.den (r :: r :: List.nil)) y = _
  induction y with
  | zero => rfl
  | succ y ih => rw [iterN, ih, den_add, Nat.shiftLeft_succ]; omega

theorem den_shr : shrP.den (y :: x :: List.nil) = x >>> y := by
  show iterN x (fun _ r => divP.den (2 :: r :: List.nil)) y = _
  induction y with
  | zero => rfl
  | succ y ih => rw [iterN, ih, den_div, Nat.shiftRight_succ]

/-- The step of the search for the greatest common divisor. -/
def gcdStep (x y n r : Nat) : Nat := if x % (n + 1) + y % (n + 1) = 0 then n + 1 else r

/-- The search for the greatest common divisor below `k`. -/
theorem den_gcd_aux (k : Nat) :
    (∀ d, d ≤ k → d ∣ x → d ∣ y → d ≤ iterN 0 (gcdStep x y) k) ∧
      (0 < k → iterN 0 (gcdStep x y) k ∣ x ∧ iterN 0 (gcdStep x y) k ∣ y) := by
  induction k with
  | zero => exact ⟨fun d hd _ _ => hd, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ k ih =>
    rw [iterN, gcdStep]
    by_cases h : x % (k + 1) + y % (k + 1) = 0
    · rw [ite_eq_left h]
      exact ⟨fun d hd _ _ => hd,
        fun _ => ⟨Nat.dvd_of_mod_eq_zero (by omega), Nat.dvd_of_mod_eq_zero (by omega)⟩⟩
    · rw [ite_eq_right h]
      refine ⟨fun d hd h1 h2 => ?_, fun _ => ih.2 (Nat.pos_of_ne_zero fun hk => h ?_)⟩
      · rcases Nat.lt_or_ge k d with hk | hk
        · obtain rfl : d = k + 1 := by omega
          exact absurd (by rw [Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd h2]) h
        · exact ih.1 d hk h1 h2
      · subst hk
        simp [Nat.mod_one]

theorem den_gcd : gcdP.den (y :: x :: List.nil) = Nat.gcd x y := by
  have e : gcdP.den (y :: x :: List.nil) = iterN 0 (gcdStep x y) (x + y) := by
    show iterN 0 (fun n r => iterN (n + 1) (fun _ _ => r) (addP.den (modP.den ((n + 1) :: y :: List.nil) ::
      modP.den ((n + 1) :: x :: List.nil) :: List.nil))) (addP.den (y :: x :: List.nil)) = _
    simp only [den_add, den_mod, iterN_test]
    rfl
  rw [e]
  obtain ⟨h1, h2⟩ := den_gcd_aux x y (x + y)
  rcases Nat.eq_zero_or_pos (x + y) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
    rfl
  · obtain ⟨h3, h4⟩ := h2 h0
    refine Nat.le_antisymm (Nat.le_of_dvd (Nat.gcd_pos_iff.2 (by omega)) (Nat.dvd_gcd h3 h4)) ?_
    refine h1 _ ?_ (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx; simp
    · exact Nat.le_trans (Nat.gcd_le_left y hx) (Nat.le_add_right x y)

theorem den_bit : bitP.den (y :: x :: List.nil) = x / 2 ^ y % 2 := by
  show modP.den (2 :: divP.den (powP.den (y :: 2 :: List.nil) :: x :: List.nil) :: List.nil) = _
  rw [den_mod, den_div, den_pow]

/-- The bits of a number, summed. -/
theorem den_bits {f : PR} {g : Nat} (hg : g < 2 ^ (x + y))
    (hf : ∀ i, f.den ((y / 2 ^ i % 2) :: (x / 2 ^ i % 2) :: List.nil) = g / 2 ^ i % 2) :
    (bitsP f).den (y :: x :: List.nil) = g := by
  show iterN 0 (fun n r => addP.den (mulP.den (f.den (bitP.den (n :: y :: List.nil) ::
    bitP.den (n :: x :: List.nil) :: List.nil) :: powP.den (n :: 2 :: List.nil) :: List.nil) :: r :: List.nil))
    (addP.den (y :: x :: List.nil)) = g
  simp only [den_add, den_mul, den_pow, den_bit, hf]
  have key : ∀ k, iterN 0 (fun n r => r + 2 ^ n * (g / 2 ^ n % 2)) k = g % 2 ^ k := by
    intro k
    induction k with
    | zero => simp [iterN, Nat.mod_one]
    | succ k ih => rw [iterN, ih, Nat.mod_pow_succ]
  exact (key (x + y)).trans (Nat.mod_eq_of_lt hg)

theorem bit_eq (n i : Nat) : n / 2 ^ i % 2 = (n.testBit i).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

theorem lt_two_pow_add : x < 2 ^ (x + y) ∧ y < 2 ^ (x + y) :=
  ⟨Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega)),
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem den_land : landP.den (y :: x :: List.nil) = x &&& y := by
  refine den_bits x y (Nat.and_lt_two_pow x (lt_two_pow_add x y).2) fun i => ?_
  rw [den_mul, bit_eq, bit_eq, bit_eq, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

theorem den_lor : lorP.den (y :: x :: List.nil) = x ||| y := by
  refine den_bits x y (Nat.or_lt_two_pow (lt_two_pow_add x y).1 (lt_two_pow_add x y).2) fun i => ?_
  show subP.den (mulP.den (_ :: _ :: List.nil) :: addP.den (_ :: _ :: List.nil) :: List.nil) = _
  rw [den_sub, den_mul, den_add, bit_eq, bit_eq, bit_eq, Nat.testBit_or]
  cases x.testBit i <;> cases y.testBit i <;> rfl

theorem den_xor : xorP.den (y :: x :: List.nil) = x ^^^ y := by
  refine den_bits x y (Nat.xor_lt_two_pow (lt_two_pow_add x y).1 (lt_two_pow_add x y).2) fun i => ?_
  show modP.den (2 :: addP.den (_ :: _ :: List.nil) :: List.nil) = _
  rw [den_mod, den_add, bit_eq, bit_eq, bit_eq, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> rfl

end PR

/-! ## The table -/

/-- The result type of a two-place operation. -/
inductive OpRes where
  | nat | bool
deriving DecidableEq

/-- The definitions of the operations; for a comparison, a number that is zero when it holds. -/
def opTab : List (Name × PR × OpRes) :=
  [(``Nat.add, .addP, .nat), (``Nat.sub, .subP, .nat), (``Nat.mul, .mulP, .nat), (``Nat.div, .divP, .nat),
    (``Nat.mod, .modP, .nat), (``Nat.pow, .powP, .nat), (``Nat.gcd, .gcdP, .nat), (``Nat.land, .landP, .nat),
    (``Nat.lor, .lorP, .nat), (``Nat.xor, .xorP, .nat), (``Nat.shiftLeft, .shlP, .nat),
    (``Nat.shiftRight, .shrP, .nat), (``Nat.beq, .distP, .bool), (``Nat.ble, .subP, .bool)]

/-- The definition of an operation. -/
def opPR (c : Name) : Option (PR × OpRes) := (opTab.find? (·.1 == c)).map (·.2)

/-- The result of an operation with the definition `t`. -/
def resOf (t : PR) : OpRes → Nat → Nat → NatRes
  | .nat, x, y => .nat (t.den (y :: x :: List.nil))
  | .bool, x, y => .bool (t.den (y :: x :: List.nil) == 0)

/-- What an entry of the table says. -/
def OpSpec (e : Name × PR × OpRes) : Prop :=
  e.2.1.bnd 2 = true ∧ ∃ op, kernelOp? e.1 = some op ∧ op.ar = 2 ∧
    ∀ x y, op.f (x :: y :: List.nil) = resOf e.2.1 e.2.2 x y

theorem opSpec_nat {c : Name} {t : PR} {f : Nat → Nat → Nat} (hb : t.bnd 2 = true)
    (hk : kernelOp? c = some (op2 c fun a b => .nat (f a b)))
    (hd : ∀ x y, t.den (y :: x :: List.nil) = f x y) : OpSpec (c, t, .nat) :=
  ⟨hb, _, hk, rfl, fun x y => congrArg NatRes.nat (hd x y).symm⟩

theorem opSpec_bool {c : Name} {t : PR} {f : Nat → Nat → Bool} (hb : t.bnd 2 = true)
    (hk : kernelOp? c = some (op2 c fun a b => .bool (f a b)))
    (hd : ∀ x y, (t.den (y :: x :: List.nil) == 0) = f x y) : OpSpec (c, t, .bool) :=
  ⟨hb, _, hk, rfl, fun x y => congrArg NatRes.bool (hd x y).symm⟩

theorem opTab_spec : ∀ e ∈ opTab, OpSpec e := by
  simp only [opTab, List.forall_mem_cons]
  refine ⟨opSpec_nat rfl rfl PR.den_add, opSpec_nat rfl rfl PR.den_sub, opSpec_nat rfl rfl PR.den_mul,
    opSpec_nat rfl rfl PR.den_div, opSpec_nat rfl rfl PR.den_mod, opSpec_nat rfl rfl PR.den_pow,
    opSpec_nat rfl rfl PR.den_gcd, opSpec_nat rfl rfl PR.den_land, opSpec_nat rfl rfl PR.den_lor,
    opSpec_nat rfl rfl PR.den_xor, opSpec_nat rfl rfl PR.den_shl, opSpec_nat rfl rfl PR.den_shr,
    opSpec_bool rfl rfl fun x y => ?_, opSpec_bool rfl rfl fun x y => ?_, by simp⟩
  · rw [PR.den_dist, Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    omega
  · rw [PR.den_sub, Bool.eq_iff_iff, beq_iff_eq, Nat.ble_eq]
    omega

/-- **The definitions compute the operations of the kernel table.** -/
theorem opPR_spec {c : Name} {t : PR} {r : OpRes} (h : opPR c = some (t, r)) : OpSpec (c, t, r) := by
  obtain ⟨⟨c', t', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  have e : c' = c := by simpa using List.find?_some h1
  subst e
  exact opTab_spec _ (List.mem_of_find?_eq_some h1)

end Middle.Typed
