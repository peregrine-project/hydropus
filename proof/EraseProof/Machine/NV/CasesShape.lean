import EraseProof.Machine.NV.Main
import Pipeline.Spec.CasesShape

/-!
# The `casesOn` shape at five test programs

The condition on programs used here (`Pipeline/Spec/CasesShape.lean`) is `PreDefsOK` with
`CasesShapeOK`: every recognized `casesOn` definition of the program has `casesArity` leading Πs
in its type. At each of five test programs (`Nat.ble 1 2`, `5`, `2 ^ 62 + 1`, a `Nat.casesOn`
program at `3`, a structural recursion at `2`) a program with the precondition `K1Pre` satisfies
this condition, and the
compiler `frontM` (with `erasePureD`) succeeds with `WfLB` (`k1nvC_all_five`). `CasesShapeOK` holds by the
check `casesShapeB` evaluated by the kernel on the program's declarations.

Counterpart: none (non-vacuity witnesses).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv
open Pipeline Pipeline.Spec

namespace EraseProof.Machine.NV

/-- `K1Pre` from the environment checks, with the program's declarations. -/
theorem k1PreP_of_checks {s : FrontSrc} (h : k1EnvCheck 300 300 300 s = true)
    (hc : collectMHypB s.P s.view s.cfg = true) (hcfg : s.cfg = cfgK) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ K1Pre p := by
  obtain ⟨p, hP, hv, hcf, -, he, hH, hS⟩ := frontHyp_machineSrc_of_check h
  refine ⟨p, hP, hv, hcf, he, hH, by rw [hcf, hcfg]; rfl, hS, ?_⟩
  rw [hP, hv, hcf]
  exact collectMHyp_iff.1 hc

/-- `K1Pre` of the literal `k` over the program `allS`, with the program's declarations. -/
theorem k1PreP_allLit (k : Nat) :
    ∃ p : FrontProg, p.P = allS.P ∧ p.view = allS.view ∧ p.cfg = cfgK ∧
      p.e = .lit (.natVal k) ∧ K1Pre p := by
  obtain ⟨p, hP, hv, hc, -, -, hH, hS, hC⟩ := machineSrc_and_collect
  have hp : K1Pre p := ⟨hH, by rw [hc]; rfl, hS, hC⟩
  obtain ⟨hH, hnat, hS, hC⟩ := hp
  obtain ⟨ηNat, o₀, o₁, hN, h0, h1⟩ := hS.natBinds
  exact ⟨{ p with e := .lit (.natVal k), t := natLitM ηNat k }, hP, hv, hc, rfl,
    ⟨hH.henv, hH.hwf, hH.hview, hH.hpre, TrM.lit hN h0 h1,
      ⟨_, OracleInfer.natLitM_typed (lps := p.lps) ηNat k⟩⟩, hnat, hS, hC⟩

/-- From a `K1Pre` program, the check of the `casesOn` shape on its declarations and the check of
the pinned compiler's run: `PreDefsOK` with the `casesOn` shape, the successful run and `WfLB`. -/
theorem preC_wf_of {Ps : List ConstantInfo} {view : EnvView} {e : Lean.Expr}
    (hp : ∃ p : FrontProg, p.P = Ps ∧ p.view = view ∧ p.cfg = cfgK ∧ p.e = e ∧ K1Pre p)
    (hs : casesShapeB Ps = true) (hw : wfRunB (frontMDOf view cfgK e) = true) :
    ∃ p q, K1Pre p ∧ PreDefsOKC p.E p.B p.view p.cfg p.P ∧ p.e = e ∧ frontM p = .ok q ∧
      WfLB q := by
  obtain ⟨p, hP, hv, hc, he, hpre⟩ := hp
  obtain ⟨q, hq, hwq⟩ := wfRun_of_B hw
  exact ⟨p, q, hpre, ⟨hpre.1.hpre, hP ▸ casesShapeOK_of_B hs⟩, he,
    by rw [frontM_eq, hv, hc, he, hq], hwq⟩

/-- The `casesOn` shape of the program `allS` (kernel). -/
theorem allShapeB : casesShapeB allS.P = true := by decide +kernel

/-- The `casesOn` shape of the `Nat.casesOn` program (kernel). -/
theorem casesShapeB' : casesShapeB casesS.P = true := by decide +kernel

/-- The `casesOn` shape of the recursion program (kernel). -/
theorem recShapeB : casesShapeB recS.P = true := by decide +kernel

/-- The `casesOn` shape of the program of `Nat.ble 1 2` (kernel). -/
theorem bleShapeB : casesShapeB bleS'.P = true := by decide +kernel

/-- **The five test programs**: each has the precondition `K1Pre`, the `casesOn`
shape of its declarations, and a successful compilation by `frontM` with `WfLB`. -/
theorem k1nvC_all_five :
    (∃ p q, K1Pre p ∧ PreDefsOKC p.E p.B p.view p.cfg p.P ∧ p.e = eBle ∧ frontM p = .ok q ∧
      WfLB q) ∧
    (∃ p q, K1Pre p ∧ PreDefsOKC p.E p.B p.view p.cfg p.P ∧ p.e = eFive ∧ frontM p = .ok q ∧
      WfLB q) ∧
    (∃ p q, K1Pre p ∧ PreDefsOKC p.E p.B p.view p.cfg p.P ∧ p.e = eBig ∧ frontM p = .ok q ∧
      WfLB q) ∧
    (∃ p q, K1Pre p ∧ PreDefsOKC p.E p.B p.view p.cfg p.P ∧ p.e = eCases ∧ frontM p = .ok q ∧
      WfLB q) ∧
    (∃ p q, K1Pre p ∧ PreDefsOKC p.E p.B p.view p.cfg p.P ∧ p.e = eRec ∧ frontM p = .ok q ∧
      WfLB q) :=
  ⟨preC_wf_of (k1PreP_of_checks bleEnvB bleCollectB rfl) bleShapeB bleWfDB,
   preC_wf_of (k1PreP_allLit 5) allShapeB fiveWfDB,
   preC_wf_of (k1PreP_allLit (2 ^ 62 + 1)) allShapeB bigWfDB,
   preC_wf_of (k1PreP_of_checks casesEnvB casesCollectB rfl) casesShapeB' casesWfDB,
   preC_wf_of (k1PreP_of_checks recEnvB recCollectB rfl) recShapeB recWfDB⟩

end EraseProof.Machine.NV
