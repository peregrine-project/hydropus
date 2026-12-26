import EraseProof.Machine.Iface3.PlusRun

/-!
# The erasure statement's `WfLB` conjunct is false at a partial application

The erasure statement asserts `WfLB` of `erasePureD`'s output, whose field `satL` asks every stored
body to be saturated (`satT`: a realised operation such as `Nat.add` occurs applied to its arity).
The eraser does not η-expand a realised operation that occurs with fewer arguments in a
declaration's value, so the fields `sat` and `satL` need a condition on the source:

* the program `t6Plus 3`, with `t6Plus n := t6App (Nat.add 1) n`, over the closure of a root
  mentioning `natMachineDeps`, satisfies `K1Pre` (kernel checks `t6EnvB`, `t6CollectB`),
  `CasesShapeOK` (`t6ShapeB`) and `SuccLamOK` (`t6SuccLamB`);
* the kernel evaluates `t6Check`: the run of the front succeeds and the stored body of `t6Plus`
  (`t6App (Nat.add 1) n`) fails `satT`;
* `not_erasePureD_erasesMR_statementL`: the erasure statement with the premise that successor
  alternatives are λs (`SuccLamOK`) is false;
  `not_erasePureD_erasesMR_statement'`: the statement without this premise is false at this program.

The same failure occurs at `n + 1` through `HAdd`/`Add`: the stored body of `instAddNat := ⟨Nat.add⟩`
applies the constructor to the bare `Nat.add` (`PlusEval.lean`, evaluated; the kernel check of
the program's `MachineSrc` exceeds the language server's memory).

Counterpart: none (MetaRocq's erasure has no realised operations; CertiRocq's λ□ has no saturation
condition).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Test EraseProof.MachineEnv EraseProof.Machine.NV
open Pipeline Pipeline.Spec

namespace EraseProof.Machine.Iface3

theorem not_satL_of_bodyUnsatB {lenv : GlobalDeclarations} {kn : Kername}
    (h : bodyUnsatB lenv kn = true) : ¬ LcnfProof.PassB.N.SatL lenv := by
  intro hs
  unfold bodyUnsatB at h
  split at h
  case h_2 => cases h
  rename_i cb hl
  split at h
  case h_2 => cases h
  rename_i b hb
  have := hs kn cb b hl hb
  rw [this] at h
  cases h

/-- **The erasure statement corrected for λ successor alternatives is false** at `t6Plus 3`
(`Nat.add 1` as a function): its `WfLB` conjunct fails (`satL` at `t6Plus`). -/
theorem not_erasePureD_erasesMR_statementL : ¬ erasePureD_erasesMR_statementL := by
  intro H
  obtain ⟨p, hP, hv, hcf, he, hp, hnat, -, -⟩ := k1PreP_of_checks t6EnvB t6CollectB rfl
  have hC : CasesShapeOK p.P := hP ▸ casesShapeOK_of_B t6ShapeB
  have hL : SuccLamOK p.P p.e := by rw [hP, he]; exact succLamOK_of_B t6SuccLamB
  have hc := t6CheckB
  unfold t6Check at hc
  split at hc
  case h_1 => cases hc
  rename_i decls hcd
  split at hc
  case h_2 => cases hc
  case h_3 => cases hc
  rename_i lenv tb inl hep
  have hcf' : p.cfg = cfgK := hcf
  have hcd' : collectDepsMachine p.view p.cfg p.e = .ok decls := by
    rw [hv, hcf', he]; exact hcd
  have hep' : erasePureD p.view p.cfg decls p.e = .ok (.untyped lenv (some tb), inl) := by
    rw [hv, hcf', he]; exact hep
  obtain ⟨lenv', tb', hpq, -, -, -, hwf, -⟩ :=
    H hp.henv hp.hwf hp.hview ⟨hp.hpre, hC⟩ hnat hL hp.he hp.hty hcd' hep'
  cases hpq
  exact not_satL_of_bodyUnsatB hc hwf.satL

/-- The pinned erasure statement is false at `t6Plus 3` as well. -/
theorem not_erasePureD_erasesMR_statement' : ¬ erasePureD_erasesMR_statement :=
  fun h => not_erasePureD_erasesMR_statementL (erasePureD_erasesMR_statementL_of h)

end EraseProof.Machine.Iface3
