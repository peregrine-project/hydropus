import Middle.E2E.RealTypedCmd
import Middle.E2E.RealRunsRec

/-!
# Doubling: a typed program by recursion on its argument

A computation with a free number does not prove `RunsTo` here, so `#realize` leaves it as a premise. `dbl_run` proves it by induction on the
argument (`Runs.natRec`), and `dbl_total` is the end theorem without this premise.
-/

set_option autoImplicit false

namespace KleeneReal.Dbl
open Lean

/-- The program. -/
noncomputable def dbl : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) Nat.zero (fun _ r => Nat.succ (Nat.succ r)) n

theorem dbl_eq (n : ℕ) : dbl n = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => show dbl n + 2 = _; omega

#realize db := dbl

/-- The numeral of `2 * k` that the run returns. -/
def num : ℕ → Lean.Expr
  | 0 => .const ``Nat.zero .nil
  | k + 1 => .app (.const ``Nat.succ .nil) (.app (.const ``Nat.succ .nil) (num k))

theorem num_isNum : ∀ k, IsNum (num k) (dbl k)
  | 0 => .zero
  | k + 1 => .succ (.succ (num_isNum k))

/-- **The source semantics computes `dbl`**, by induction on the argument. -/
theorem dbl_run : RunsTo db_P ``dbl dbl := by
  have hP : natRecB db_P = true := by krfl
  have hc : natCtorsOK db_P = true := by krfl
  refine ⟨by krfl, fun k => ⟨num k, ?_, num_isNum k⟩⟩
  refine Runs.unfold rfl rfl rfl (.lit k) ?_
  refine Runs.natRec hP _ _ (.zero hc) (.lam _ _ _ _) (.zero hc) (.lam _ _ _ _) num (.zero hc) (fun k => ?_) k
  refine Runs.beta₂ (.lit k) ((num_isNum k).runs hc) rfl ?_
  show Runs _ (.app _ (.app _ ((num k).liftLooseBVars' 0 0))) _
  rw [(num_isNum k).lift]
  exact .succ hc (.succ hc ((num_isNum k).runs hc))

/-- **The emitted code of `dbl` computes `dbl`.** -/
theorem dbl_total [PureVeir.Proof.RcMain.Free.LiveB] {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    Emits db_out dbl := db_code hm hi dbl_run

end KleeneReal.Dbl
