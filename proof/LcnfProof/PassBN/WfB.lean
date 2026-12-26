import Pipeline.Spec.Compose
import LcnfProof.PassBN.Instance

/-!
# Pass B is correct under `WfLB`

`passB_correct_wfLB`: if a λ□ program satisfies `WfLB` and evaluates to the encoding of a number `n`,
and pass B compiles it, then the λpure program returns `n`. The proof composes
`lbox_env_correct_natS` (λ□ to λ□env) with `lbox_to_pure_num` (λ□env to λpure).

`WfLB` does not imply that the output satisfies `WfPure`, the precondition of the next pass:
`B_wf_counterexample` in `WfCex.lean` is a program with the operation `Nat.pred`. `WfBC.lean`,
`WfBC2.lean` and `WfBC3.lean` add conditions on the program.

Counterpart: CertiRocq's `correct_rel` instance of the λ□ → λANF translation
(`LambdaANF/toplevel_theorems.v`).
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat AsmNat.NonVacuity
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

/-! ## `pass_wf` as pinned is false -/

/-- `(L2, T2)` satisfies `WfLB`. -/
theorem wfLB_L2 : WfLB (L2, T2) :=
  wfLB_of_checks (by decide +kernel) Instance.chk2

/-- `Nat.pred` as an axiom. -/
def LL : GlobalDeclarations := [(kN "pred", .constantDecl ⟨none⟩)]

/-- `Nat.pred 6`. -/
def TL : LBTerm := .app (.const (kN "pred")) (primN 6)

/-- Pass B's output on `(LL, TL)`. -/
def outL : PassBOut := Instance3.outOf (passBOut LL TL)

theorem passBOutL : passBOut LL TL = .ok outL := Instance3.eq_ok_outOf (by decide +kernel)

/-- `(LL, TL)` satisfies `WfLB`. -/
theorem wfLB_LL : WfLB (LL, TL) := wfLB_of_checks (by decide +kernel) (by decide +kernel)

/-- Pass B's output on `(LL, TL)` calls `Nat.pred`, which `wcheck` excludes. -/
theorem wcheck_outL : wcheck outL.decls = false := by decide +kernel

/-- **`WfLB` does not suffice**: pass B compiles a program that satisfies `WfLB` to one that does not
satisfy `WfPure`. -/
theorem B_wf_counterexample :
    ¬ ∀ (p : LProg) (out : PassBOut), WfLB p → passBOut p.1 p.2 = .ok out → WfPure out.decls := by
  intro h
  have hw := (h (LL, TL) outL wfLB_LL passBOutL).wcheck
  rw [wcheck_outL] at hw
  cases hw

/-- **The pinned `B_statement` is false** (its first conjunct). -/
theorem not_B_statement : ¬ B_statement := fun h => B_wf_counterexample h.1

/-! ## Correctness -/

/-- **Pass B is correct under `WfLB`**: a λ□
program satisfying `WfLB` that evaluates to `enc n` (`LBEvalS RNatS`) is compiled by pass B to a
λpure program whose entry returns `num n`. Counterpart: the `correct_rel` part of CertiRocq's
λ□ → λANF translation (`LambdaANF/toplevel_theorems.v`). -/
theorem passB_correct_wfLB (p : LProg) (out : PassBOut) (n : Nat) (hp : WfLB p)
    (hout : passBOut p.1 p.2 = .ok out) (hv : LBoxN.Eval p n) : PureN.Eval out.decls n := by
  obtain ⟨rv, d, r, s⟩ := lbox_env_correct_natS hp.bodies hp.lenvWfix hp.satL hp.axNoBody
    hp.axRes hv hp.closed hp.wfix hp.sat
  have hd := LcnfProof.LBEnv.G0.N.decV_of_decS r s (decS_enc n)
  exact lbox_to_pure_num hv.toRNat ⟨rv, d, hd⟩ hout hp.input

/-- The second conjunct of `B_statement`. -/
theorem B_correct_statement :
    ∀ (p : LProg) (out : PassBOut) (n : Nat), WfLB p →
      passBOut p.1 p.2 = .ok out → LBoxN.Eval p n → PureN.Eval out.decls n :=
  passB_correct_wfLB

/-- Non-vacuity of `passB_correct_wfLB`: the program `(L2, T2)` of `Asm/Nat/NonVacuity.lean` with `Nat.gcd`,
which evaluates to `enc v2`. -/
theorem passB_correct_L2 : PureN.Eval Instance.out2.decls v2 :=
  passB_correct_wfLB (L2, T2) Instance.out2 v2 wfLB_L2 Instance.passBOut2
    (evalS_sound Instance.evS2)

end LcnfProof.PassB.N.WfB
