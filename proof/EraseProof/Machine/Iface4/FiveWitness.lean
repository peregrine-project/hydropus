import EraseProof.Machine.Iface4.EntriesL
import EraseProof.Machine.Iface2.MachineEnvNV

/-!
# The conclusion of `TravMRStatement` at the literal program `5`

The hypothesis of `erasePureD_erasesMR_statementLSC_of` is `TravMRStatement` (`Assemble.lean`).
At the program `5` (a literal, with the precondition `K1Pre` of the erasure pass), its conclusion
holds (`five_travMR_instance`): the output of `frontM` is
`(lenv, primN 5)`, with the `ErasesMR` erasure `litSmall`, `ErasesDepsMR`, `LenvClosed` (no λ□
constant has a body), `MachineLenv` (by checks and `ResDeps`, `MachineEnvNV.lean`),
`EntriesMR` (`entriesMR_of_noBodies`) and `AxResOK` (from `WfLB`'s decidable checks, `wfRunB`).
So the conjuncts of `TravMRStatement` are satisfiable together at a program that satisfies the
premises.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline Pipeline.Spec
open EraseProof.MachineEnv Middle.FrontProg.Inst
open EraseProof.Machine EraseProof.Machine.NV EraseProof.Machine.Iface2

namespace EraseProof.Machine.Iface4

/-- A λ□ environment without bodies satisfies `EntriesMR`. -/
theorem entriesMR_of_noBodies {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {σ : EvalEnv} {lenv : GlobalDeclarations} (h : noBodiesB lenv = true) :
    EntriesMR E B σ lenv := by
  intro d hd cb hcb
  have := List.all_eq_true.mp h d hd
  rw [hcb] at this
  simp only [Option.isNone_iff_eq_none] at this
  exact .inl this

/-- `WfLB` of the output at `5` by its decidable checks (kernel). -/
theorem fiveWfRunB : wfRunB (frontMDOf allS.view cfgK eFive) = true := by decide +kernel

/-- **The conclusion of `TravMRStatement` at the literal program `5`**, for a program with K1's
precondition. Counterpart: none. -/
theorem five_travMR_instance :
    ∃ (p : FrontProg) (decls : List ConstantInfo) (lenv : GlobalDeclarations) (tb : LBTerm),
      K1Pre p ∧ p.e = eFive ∧ collectDepsMachine p.view p.cfg p.e = .ok decls ∧
      frontM p = .ok (lenv, tb) ∧
      ErasesMR p.E p.B p.lps (evalEnvOf p.view p.cfg decls) .nil List.nil p.e tb ∧
      ErasesDepsMR p.E p.B (evalEnvOf p.view p.cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv p.E p.B (evalEnvOf p.view p.cfg decls) lenv ∧
      EntriesMR p.E p.B (evalEnvOf p.view p.cfg decls) lenv ∧
      LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  obtain ⟨p, hP, hv, hc, he, hpre⟩ := k1PreP_allLit 5
  obtain ⟨decls, lenv, tb, hcd, hrun, hchk⟩ := runLenv_of_B fiveLenvB
  obtain ⟨decls', lenv', tb', hcd2, hrun2, hax, hbi⟩ := runRes_of_B fiveResB
  obtain ⟨decls'', lenv'', tb'', hcd3, hrun3, hnb, hp5, -⟩ := runInst_of_B fiveInstB
  rw [hcd] at hcd2 hcd3
  cases hcd2
  cases hcd3
  rw [hrun] at hrun2 hrun3
  cases hrun2
  cases hrun3
  obtain ⟨q, hq, hwf⟩ := wfRun_of_B fiveWfRunB
  rw [hrun] at hq
  cases hq
  have hcd' : collectDepsMachine p.view p.cfg p.e = .ok decls := by
    rw [hv, hc, he]; exact hcd
  have hpre' := hpre
  obtain ⟨hH, -, hS, hC⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, -, hS'⟩ :=
    collectMSpec'_of hH.henv hH.hview hH.hpre hH.he hC hS hcd'
  have hEB := erasesInd_bool_of_B (σ := evalEnvOf p.view p.cfg decls) rfl hbi hS'.boolNP
  have htb := prim5_of_B hp5
  subst htb
  refine ⟨p, decls, lenv, primN 5, hpre', he, hcd', by rw [NV.frontM_eq, hv, hc, he]; exact hrun,
    by rw [he]; exact .litSmall (by decide), .prim, lenvClosed_of_noBodies hnb,
    machineLenv_of_check hchk (resDeps_of_B hax hS'.boolDecl hEB), entriesMR_of_noBodies hnb,
    hwf.axRes⟩

end EraseProof.Machine.Iface4
