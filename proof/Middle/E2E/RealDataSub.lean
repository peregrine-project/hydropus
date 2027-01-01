import Middle.E2E.RealDataCmd

/-!
# A typed program on positive numbers: `{n : Nat // 0 < n} → {n : Nat // 0 < n}`

`succP_total`: the end theorem for a subtype as the type of the argument and of the result. The program has the constants `dec`, `yes` and `no`, by
which the source decides `0 < n`. The value of `dec n` is `trueE` or `falseE` of `RealRunsData.lean`, with the names of the binders `P` and `a`.
-/

set_option autoImplicit false

namespace KleeneReal.DataSub
open Lean

theorem succ_pos' : ∀ x : {n : ℕ // 0 < n}, 0 < Nat.succ x.1 := fun x => Nat.succ_pos x.1

/-- The program. -/
def succP : {n : ℕ // 0 < n} → {n : ℕ // 0 < n} := fun x => ⟨Nat.succ x.1, succ_pos' x⟩

/-- The predicate `0 < n` by recursion on `n`. -/
def dec : ℕ → Prop := fun n => Nat.rec (motive := fun _ => Prop) (∀ P : Prop, P) (fun _ _ => ∀ (P : Prop) (a : P), P) n

theorem yes : ∀ n, dec n → 0 < n := fun n =>
  Nat.rec (motive := fun n => dec n → 0 < n) (fun h => h (0 < 0)) (fun k _ _ => Nat.succ_pos k) n

theorem no : ∀ n, 0 < n → dec n := fun n =>
  Nat.rec (motive := fun n => 0 < n → dec n) (fun h _ => False.elim (Nat.not_lt_zero 0 h)) (fun _ _ _ _ p => p) n

/-- The type of data of the positive numbers. -/
def Pos : DTy {n : ℕ // 0 < n} := .sub .nat ⟨src% (fun n : ℕ => 0 < n), ``dec, ``yes, ``no⟩ (fun n => 0 < n) ⟨1, Nat.succ_pos 0⟩

#realize sp := succP : Pos → Pos

/-- The value of `dec n`. -/
def val : ℕ → Lean.Expr
  | 0 => falseE
  | _ + 1 => trueE

theorem dec_run (n : ℕ) : Runs sp_P (.app (.const ``dec .nil) (.lit (.natVal n))) (val n) := by
  have hP : natRecB sp_P = true := by krfl
  have hF : Runs sp_P falseE falseE := .of_eval (n := 10) (by krfl)
  have hT : Runs sp_P trueE trueE := .of_eval (n := 10) (by krfl)
  have hv : ∀ k, Runs sp_P (val k) (val k)
    | 0 => hF
    | _ + 1 => hT
  refine Runs.unfold rfl rfl rfl (.lit n) ?_
  exact Runs.natRec hP _ _ hF (.lam _ _ _ _) hF (.lam _ _ _ _) val hF (fun k => Runs.beta₂ (.lit k) (hv k) (b' := trueE) rfl (show Runs _ trueE trueE from hT)) n

/-- The source decides `0 < n`. -/
theorem pos_decides : Pos.Decides sp_P := by
  refine ⟨trivial, rfl, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
    exact dec_run (k + 1)
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    exact dec_run 0

/-- **The source semantics computes `succP`.** -/
theorem succP_run : RunsToD sp_P ``succP Pos Pos succP where
  check := by krfl
  run x := ⟨_, .of_eval (n := 100) (by krfl), _, .app (.const ``succ_pos' .nil) (Pos.srcE x), rfl, .succ (.lit x.1)⟩
  decides := ⟨pos_decides, pos_decides⟩

/-- **The emitted code of `succP` computes `succP`.** -/
theorem succP_total [PureVeir.Proof.RcMain.Free.LiveB] {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    EmitsD sp_P sp_out Pos Pos succP := sp_code hm hi succP_run

end KleeneReal.DataSub
