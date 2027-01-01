import Middle.Inline.Arr.ImplO

/-!
# A match on a number whose result has a variable as its type

The theorem of the front `.kernel` (`frontChecksCB`) admits a match on a number if the type of the result ends in an inductive type. In the loops of
Lean's library, as `Array.foldlM.loop`, it is a type variable. There the match is **`casesN`**, a match on a Boolean, which has no such condition; it is
equal to the match on the number. `Unfold.lean` finds these matches by the condition, not by the name of the function.
-/

namespace Middle.Inline.Arr.ImplN

universe u

/-- `Nat.casesOn` as a definition: the front replaces definitions only. The last argument is a λ since the check of the front wants one there. -/
@[reducible] def natCases {motive : Nat → Sort u} (t : Nat) (z : motive 0) (s : (n : Nat) → motive (n + 1)) : motive t :=
  @Nat.casesOn motive t z fun n => s n

theorem zero_of (t : Nat) (h : Nat.beq t 0 = true) : 0 = t := (Nat.eq_of_beq_eq_true h).symm
theorem succ_of (t : Nat) (h : Nat.beq t 0 = false) : t - 1 + 1 = t := by
  cases t with
  | zero => cases h
  | succ n => rfl

/-- The match on a number by a test and a subtraction. -/
def casesN {motive : Nat → Sort u} (t : Nat) (z : motive 0) (s : (n : Nat) → motive (n + 1)) : motive t :=
  @Bool.casesOn (fun b => Nat.beq t 0 = b → motive t) (Nat.beq t 0) (fun h => succ_of t h ▸ s (t - 1)) (fun h => zero_of t h ▸ z) rfl

theorem natCases_eq : @natCases = @casesN := by
  funext motive t z s
  cases t <;> rfl

theorem natCases._hydropus_eq : @natCases = @casesN := natCases_eq

/-! ## The logarithm

Lean defines `Nat.log2 n` by the recursor on a bound for the number of steps, and the bound is `n`. The front computes the recursor from the bound
downwards, which takes `n` steps. `log2` is a recursive function, which stops when the number is small. The front `.kernel` needs it, since the typed
environment has no equation for the operation; the front `.compiler` calls the builtin. -/

def log2Go (k n : Nat) : Nat := match k with
  | 0 => 0
  | k + 1 => bif Nat.ble 2 n then Nat.succ (log2Go k (n / 2)) else 0

def log2 (n : Nat) : Nat := log2Go n n

theorem log2Go_eq (k n : Nat) (h : n ≤ k) : log2Go k n = Nat.log2 n := by
  induction k generalizing n with
  | zero => obtain rfl : n = 0 := by omega
            rfl
  | succ k ih =>
    rw [Nat.log2_def, log2Go]
    by_cases hn : 2 ≤ n
    · rw [ih _ (by omega), show Nat.ble 2 n = true from Nat.ble_eq_true_of_le hn,ite_eq_left hn]
      rfl
    · rw [show Nat.ble 2 n = false from Bool.eq_false_iff.2 fun h => hn (Nat.le_of_ble_eq_true h), ite_eq_right hn]
      rfl

theorem _root_.Nat.log2._hydropus_eq : @Nat.log2 = @log2 := by
  funext n
  exact (log2Go_eq n n (Nat.le_refl n)).symm

end Middle.Inline.Arr.ImplN
