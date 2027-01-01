import Middle.E2E.RealDataMapRunE

/-!
# A run of the emitted code of `mapS` at a list returns

`mapS_returns`: `main` returns a closure, a client builds the word of `[0]`, and the application returns a representation of the word of `[1]`. No
premise is left. Each constructor of a list has a slot with the value of `□`, and the client allocates a closure for each.

The runs are evaluated inside Lean with a proof (`EvalSteps.lean`); the compiled interpreter is not used.
-/

set_option autoImplicit false

namespace KleeneReal.DataMap
open LcnfProof.PassB
open PureVeir.Compiler (sym)
open PureVeir.WeakForm (runC failC)
open PureVeir.WeakForm.Example (TE)
open PureVeir.Proof.RcMain (fueled)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode

steps_def mpM3 := memD mp21

theorem mp_app : mpK (sym "pg_apply_1") #[adr 65872, adr 66000] mpM2 = .ok (mpM3, #[adr 66608]) := by
  rw [mp_b, mp_c, mp_d, mp_e]; rfl

theorem mp_linked : linkedB mpDs = true := by
  have h : compiledDB mp_P (.list .nat) (.list .nat) mp_out = true := mp_compiled
  rw [compiledDB, Bool.and_eq_true, mpDs_eq] at h
  exact h.2

/-- **The runs of the emitted code of `mapS` at `[0]` return**, and the result represents `mapS [0]`, which is `[1]`. -/
theorem mapS_returns : ReturnsD mp_P mp_out (.list .nat) (.list .nat) mapS (.cons 0 .nil) 12 6 10 :=
  returnsD_of_eval (k := 60) (h := .num `passB.lam 0) (m₁ := mpM1) (m₂ := mpM2) (y := 66000) mpDs_eq mpCs_eq
    (by rw [mpT0_eq, mpT1_eq, mpT_eq]) mp_linked (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by krfl) (by krfl) (by krfl) (by krfl) (by decide +kernel) mpM0_eq (by decide +kernel)
    (by rw [show runC TE 12 (fueled 6 mpT) failC 3 10 _ _ _ = _ from mpR1_eq]; rfl) (by decide)
    (by rw [mpArg_eq, mpB_eq]; exact mpB_ok) mp_app (by decide)

end KleeneReal.DataMap
