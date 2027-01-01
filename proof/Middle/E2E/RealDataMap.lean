import Middle.E2E.RealDataCmd

/-!
# The successor on a list of numbers: a typed program `List Nat → List Nat`

`mapS_run` proves the runs of the source by induction on the list (`Runs.listRec`), and `mapS_total` is the end theorem without a premise on runs.
-/

set_option autoImplicit false

namespace KleeneReal.DataMap
open Lean

/-- The program. -/
noncomputable def mapS : List ℕ → List ℕ := fun l =>
  List.rec (motive := fun _ => List ℕ) List.nil (fun x _ r => List.cons (Nat.succ x) r) l

theorem mapS_eq (l : List ℕ) : mapS l = l.map Nat.succ := by
  induction l with
  | nil => rfl
  | cons x l ih => show Nat.succ x :: mapS l = _; rw [ih]; rfl

#realize mp := mapS

/-- The value that the run returns. -/
def val (l : List ℕ) : Lean.Expr := listE DTy.nat.tyE (fun k => .app (.const ``Nat.succ .nil) (.lit (.natVal k))) l

theorem val_isVal : ∀ l, DTy.IsVal (.list .nat) (val l) (mapS l)
  | .nil => ListVal.nil
  | .cons x l => ListVal.cons (IsNum.succ (IsNum.lit x)) (val_isVal l)

/-- **The source semantics computes `mapS`**, by induction on the list. -/
theorem mapS_run : RunsToD mp_P ``mapS (.list .nat) (.list .nat) mapS := by
  have hP : listRecB mp_P = true := by krfl
  have hc : listCtorsOK mp_P = true := by krfl
  have hn : natCtorsOK mp_P = true := by krfl
  have hT : Runs mp_P DTy.nat.tyE DTy.nat.tyE := .of_eval (n := 10) (by krfl)
  refine ⟨by krfl, fun l => ⟨val l, ?_, val_isVal l⟩, .of_plain rfl, .of_plain rfl⟩
  refine Runs.unfold rfl rfl rfl (listE_runs hc hT (fun k => .lit k) l) ?_
  show Runs _ (.app _ ((DTy.srcE (.list .nat) l).liftLooseBVars' 0 0)) _
  rw [((DTy.srcE_val (.list .nat) l)).lift]
  refine Runs.listRec hP _ hT _ (fun k => .lit k) (.nilE hc hT) (.lam _ _ _ _) (.nilE hc hT) (.lam _ _ _ _) val (.nilE hc hT) (fun x l => ?_) l
  have hv : Runs mp_P (val l) (val l) := listE_runs hc hT (fun k => .succ hn (.lit k)) l
  refine Runs.beta₃ (.lit x) (listE_runs hc hT (fun k => .lit k) l) hv rfl rfl ?_
  show Runs _ (consE _ _ ((val l).liftLooseBVars' 0 0)) _
  rw [(val_isVal l).lift]
  exact .consE hc hT (.succ hn (.lit x)) hv

/-- **The emitted code of `mapS` computes `mapS`.** -/
theorem mapS_total [PureVeir.Proof.RcMain.Free.LiveB] {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    EmitsD mp_P mp_out (.list .nat) (.list .nat) mapS := mp_code hm hi mapS_run

end KleeneReal.DataMap
