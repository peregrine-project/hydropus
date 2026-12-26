import EraseProof.MachineEnv.NECheck
import EraseProof.MachineEnv.Ops
import Middle.FrontProg.Closed.FrontCheck

/-!
# `MachineSrc` from the checks

`frontGen` generates and checks a front program `p` (`FrontOK s`: the Metalean model of the program,
built by `buildEnv`, with `FrontHyp p`). `k1EnvB k p` runs these checks on it, each for some fields
of `MachineSrc`:

* `machineSigmaB` on the source environment: `table`, `natDecl`, `boolDecl`, `tableKn`, `tableLvl`,
  `natRecKn`, `natCases`;
* `natBindsB`, `boolBindsB`, `boolNPB` on the name table: `natBinds`, `boolNP`;
* `kernelOpsB`: `defeq`, through `kernelOpsDefeq_of_natOpEq`, and `dec`, through `decOpsOK_of_B`;
* `foChecksB`: `natNE`, `spineNE`, and `tableNS` (a table constant is bound to a Metalean constant).

`machineSrc_of_checks`: when the checks hold, `p` satisfies `MachineSrc`. `k1EnvCheck k tk k' s` runs
`frontGen` and the checks.

Counterpart: none (MetaRocq's environment hypotheses `wf_ext Σ` are not checked per program).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Middle.FrontProg.Closed
open EraseProof.ProgModel.SlowF (holds_of_toBool)

namespace EraseProof.MachineEnv

/-- **The checks of `MachineSrc`** on a generated front program. -/
def k1EnvB (k : Nat) {s : FrontSrc} (r : FrontOK s) : Bool :=
  machineSigmaB r.1.view r.1.cfg r.1.P && natBindsB r.1.B && boolBindsB r.1.B &&
    boolNPB r.1.E r.1.B && kernelOpsB k r.1.E r.2.2.2.2.2.2.hwf r.1.B &&
    foChecksB k r.1.E r.2.2.2.2.2.2.hwf r.1.B

/-- **`MachineSrc` from the checks.** -/
theorem machineSrc_of_checks {k : Nat} {s : FrontSrc} (r : FrontOK s) (h : k1EnvB k r = true) :
    MachineSrc r.1.E r.1.B r.1.lps r.1.σ := by
  simp only [k1EnvB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hσ, hN⟩, hBo⟩, hNP⟩, hops⟩, hfo⟩ := h
  have hE := r.2.2.2.2.2.2.hwf
  obtain ⟨htab, hnd, hbd, hkn, hlvl, hrec, hcases⟩ := machineSigma_of_B hσ
  obtain ⟨ηN, hT, hNB, hlN⟩ := foChecks_of_B hfo
  have hdec : DecOpsOK r.1.E r.1.B r.1.lps r.1.σ := by
    have hl : r.1.lps = List.nil := r.2.2.2.2.1
    rw [hl]
    refine decOpsOK_of_B r.2.2.2.2.2.2.henv rfl (decOpB_of_kernelOpsB hops) (natBinds_of_B hN)
      (kernelOpsDefeq_of_B hops hN hBo) ?_
    rintro c o ho ⟨c', us', bb, h1, h2, h3⟩
    cases h1
    obtain ⟨op, hk⟩ : ∃ op, kernelOp? c = some op := by
      rcases (decName_cases ho).2 with rfl | rfl | rfl
      · exact ⟨opDecEq, rfl⟩
      · exact ⟨opDecLt, rfl⟩
      · exact ⟨opDecLe, rfl⟩
    obtain ⟨_, _, _, rfl, -⟩ := hT c op bb hk h2
    cases h3
  exact {
    dec := hdec
    table := htab
    natNE := natNE_of hE hT hNB hlN
    spineNE := spineNE_of hE hT hNB hlN
    tableNS := fun c op bb hk hb => by
      obtain ⟨_, _, _, rfl, -⟩ := hT c op bb hk hb
      rfl
    natDecl := hnd
    tableKn := hkn
    tableLvl := hlvl
    natRecKn := hrec
    natCases := hcases
    boolNP := boolNP_of_B hNP
    defeq := kernelOpsDefeq_of_B hops hN hBo
    boolDecl := hbd
    natBinds := natBinds_of_B hN }

/-- `frontGen` and the checks of `MachineSrc`. -/
def k1EnvCheck (k tk k' : Nat) (s : FrontSrc) : Bool :=
  match frontGen k tk s with
  | .ok r => k1EnvB k' r
  | .error _ => false

/-- **A front program with `FrontHyp` and `MachineSrc`** from one run of the checks. -/
theorem frontHyp_machineSrc_of_check {k tk k' : Nat} {s : FrontSrc}
    (h : k1EnvCheck k tk k' s = true) :
    ∃ p : Pipeline.FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧
      p.e = s.e ∧ Pipeline.FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ := by
  unfold k1EnvCheck at h
  split at h
  · rename_i r _
    obtain ⟨p, hP, hv, hc, hl, he, hH⟩ := r
    exact ⟨p, hP, hv, hc, hl, he, hH, machineSrc_of_checks ⟨p, hP, hv, hc, hl, he, hH⟩ h⟩
  · cases h

end EraseProof.MachineEnv
