import Middle.E2E.RealDataSwapRunD

/-!
# A run of the emitted code of `swapN` at a pair returns

`swapN_returns`: `main` returns a closure, a client builds the word of `(0, true)`, and the application returns a representation of the word of
`(true, 0)`. No premise is left. The word of a pair has two slots with the value of `□`, and the client allocates a closure for each.

The runs are evaluated inside Lean with a proof (`EvalSteps.lean`); the compiled interpreter is not used.
-/

set_option autoImplicit false

namespace KleeneReal.DataRev
open LcnfProof.PassB
open PureVeir.Compiler (sym)
open PureVeir.WeakForm (runC failC)
open PureVeir.WeakForm.Example (TE)
open PureVeir.Proof.RcMain (fueled)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode

steps_def swM3 := memD sw17

theorem sw_app : swK (sym "pg_apply_1") #[adr 65936, adr 66032] swM2 = .ok (swM3, #[adr 66576]) := by
  rw [sw_b, sw_c, sw_d]; rfl

theorem sw_linked : linkedB swDs = true := by
  have h : compiledDB sw_P (.prod .nat .bool) (.prod .bool .nat) sw_out = true := sw_compiled
  rw [compiledDB, Bool.and_eq_true, swDs_eq] at h
  exact h.2

/-- **The runs of the emitted code of `swapN` at `(0, true)` return**, and the result represents `(true, 0)`. -/
theorem swapN_returns : ReturnsD sw_P sw_out (.prod .nat .bool) (.prod .bool .nat) swapN (0, true) 11 4 7 :=
  returnsD_of_eval (k := 60) (h := .num `passB.lam 0) (m₁ := swM1) (m₂ := swM2) (y := 66032) swDs_eq swCs_eq
    (by rw [swT0_eq, swT1_eq, swT_eq]) sw_linked (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by krfl) (by krfl) (by krfl) (by krfl) (by decide +kernel) swM0_eq (by decide +kernel)
    (by rw [show runC TE 11 (fueled 4 swT) failC 3 7 _ _ _ = _ from swR1_eq]; rfl) (by decide)
    (by rw [swArg_eq, swB_eq]; exact swB_ok) sw_app (by decide)

end KleeneReal.DataRev
