import Middle.E2E.RealDataCmd

/-!
# The sum of a list of numbers: a typed program `List Nat → Nat`

The sum is by recursion on the list, and the addition by recursion on a number. `sumL_run` proves the runs of the source by both inductions, and
`sumL_total` is the end theorem without a premise on runs.
-/

set_option autoImplicit false

namespace KleeneReal.DataSum
open Lean

/-- The addition, by recursion on the second argument. -/
noncomputable def add : ℕ → ℕ → ℕ := fun m n => Nat.rec (motive := fun _ => ℕ) m (fun _ r => Nat.succ r) n

/-- The program. -/
noncomputable def sumL : List ℕ → ℕ := fun l => List.rec (motive := fun _ => ℕ) Nat.zero (fun x _ r => add r x) l

theorem add_eq (m n : ℕ) : add m n = m + n := by
  induction n with
  | zero => rfl
  | succ n ih => show Nat.succ (add m n) = _; rw [ih]; rfl

theorem sumL_eq (l : List ℕ) : sumL l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => show add (sumL l) x = _; rw [add_eq, ih, List.sum_cons, Nat.add_comm]

#realize sm := sumL

/-- The successor, `n` times. -/
def succs (v : Lean.Expr) : ℕ → Lean.Expr
  | 0 => v
  | n + 1 => .app (.const ``Nat.succ .nil) (succs v n)

theorem succs_isNum {v : Lean.Expr} {m : ℕ} (h : IsNum v m) : ∀ n, IsNum (succs v n) (add m n)
  | 0 => h
  | n + 1 => .succ (succs_isNum h n)

/-- The value that the run returns. -/
def val : List ℕ → Lean.Expr
  | .nil => .const ``Nat.zero .nil
  | .cons x l => succs (val l) x

theorem val_isNum : ∀ l, IsNum (val l) (sumL l)
  | .nil => .zero
  | .cons x l => succs_isNum (val_isNum l) x

theorem hn : natCtorsOK sm_P = true := by krfl

/-- The runs of the addition. -/
theorem add_run {v : Lean.Expr} {m : ℕ} (h : IsNum v m) (n : ℕ) : Runs sm_P (.app (.app (.const ``add .nil) v) (.lit (.natVal n))) (succs v n) := by
  have hP : natRecB sm_P = true := by krfl
  have hv := h.runs hn
  refine Runs.app rfl rfl (Runs.unfold rfl rfl rfl hv (.lam _ _ _ _)) (.lit n) ?_
  show Runs _ (.app (.app (.app (.app _ _) ((v.liftLooseBVars' 0 1).instantiate1' (.lit (.natVal n)) 0)) _) _) _
  rw [h.lift, h.inst]
  refine Runs.natRec hP _ _ hv (.lam _ _ _ _) hv (.lam _ _ _ _) (succs v) hv (fun k => ?_) n
  have hk := (succs_isNum h k).runs hn
  refine Runs.beta₂ (.lit k) hk rfl ?_
  show Runs _ (.app _ ((succs v k).liftLooseBVars' 0 0)) _
  rw [(succs_isNum h k).lift]
  exact .succ hn hk

/-- **The source semantics computes `sumL`**, by induction on the list. -/
theorem sumL_run : RunsToD sm_P ``sumL (.list .nat) .nat sumL := by
  have hP : listRecB sm_P = true := by krfl
  have hc : listCtorsOK sm_P = true := by krfl
  have hT : Runs sm_P DTy.nat.tyE DTy.nat.tyE := .of_eval (n := 10) (by krfl)
  refine ⟨by krfl, fun l => ⟨val l, ?_, val_isNum l⟩, .of_plain rfl, .of_plain rfl⟩
  refine Runs.unfold rfl rfl rfl (listE_runs hc hT (fun k => .lit k) l) ?_
  show Runs _ (.app _ ((DTy.srcE (.list .nat) l).liftLooseBVars' 0 0)) _
  rw [((DTy.srcE_val (.list .nat) l)).lift]
  refine Runs.listRec hP _ hT _ (fun k => .lit k) (.zero hn) (.lam _ _ _ _) (.zero hn) (.lam _ _ _ _) val (.zero hn) (fun x l => ?_) l
  refine Runs.beta₃ (.lit x) (listE_runs hc hT (fun k => .lit k) l) ((val_isNum l).runs hn) rfl rfl ?_
  show Runs _ (.app (.app _ ((val l).liftLooseBVars' 0 0)) _) _
  rw [(val_isNum l).lift]
  exact add_run (val_isNum l) x

/-- **The emitted code of `sumL` computes `sumL`.** -/
theorem sumL_total [PureVeir.Proof.RcMain.Free.LiveB] {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    EmitsD sm_P sm_out (.list .nat) .nat sumL := sm_code hm hi sumL_run

end KleeneReal.DataSum
