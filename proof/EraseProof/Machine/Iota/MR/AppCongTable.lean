import EraseProof.Machine.AppCong
import EraseProof.Machine.AppCongTable
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.App
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.AppCong

/-!
# Erasure of a partial spine of a kernel operation

The kernel table assigns operations on `Nat` to constants such as `Nat.add`; in λ□ these constants
are axioms with a realizer. `erasesM_tableSpine`: a spine of such a constant with fewer arguments
than the operation's arity erases to the λ□ axiom applied to erasures of the arguments. Such a
spine is not erasable (`MachineEnv.spineNE`).

Counterpart: the `eval_app_cong` case of MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v`),
with CertiRocq's primitive application of an axiom with a realizer in place of a stuck application.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}


/-- **An erasure of a partial table spine** is the λ□ axiom applied to as many erasures. -/
theorem erasesM_tableSpine (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level}
    {op : NatOp} (hk : kernelOp? c = some op) :
    ∀ (xs : List Lean.Expr) {vf : LBTerm},
      ErasesMR E B lps σ .nil List.nil (mkAppN (.const c us) xs.toArray) vf → xs.length < op.ar →
      ∃ xs' : List LBTerm, vf = mkApps (.const (toKername c)) xs' ∧ xs'.length = xs.length := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro vf h hlt
    rcases ErasesMR.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) h with
      ⟨rfl, hbx⟩ | ⟨_, _, _, _, he', -⟩ | ⟨_, -, rfl⟩
    · exact absurd hbx (H.spineNE c us List.nil op hk hlt)
    · cases he'
    · exact ⟨List.nil, rfl, rfl⟩
  | append_singleton xs x ih =>
    intro vf h hlt
    rw [SrcDefeq.mkAppN_snoc] at h
    rcases ErasesMR.plain_inv (H.table _ _ hk)
      (by rw [← SrcDefeq.mkAppN_snoc]; exact SrcDefeq.getAppFn_mkAppN_const c us _)
      (findFix_nil (ζ := ζ) (lps := lps)) h with
      ⟨rfl, hbx⟩ | ⟨f, a, f', a', he', rfl, hf, -⟩ | ⟨_, he', -⟩
    · rw [← SrcDefeq.mkAppN_snoc] at hbx
      exact absurd hbx (H.spineNE c us (xs ++ [x]) op hk hlt)
    · cases he'
      obtain ⟨xs', rfl, hl⟩ := ih hf (by simp at hlt; omega)
      exact ⟨xs' ++ [a'], (RecEval.mkApps_snoc _ _ _).symm, by simp [hl]⟩
    · exact absurd he' (fun h' => by cases h')


end EraseProof.MachineMR
