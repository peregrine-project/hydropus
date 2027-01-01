import Middle.Inline.Hyd.LoopLink
import Middle.Inline.Hyd.Pass
import Middle.Mpn.RcCntFront
import Middle.RouteRR.Rc0.Eval

/-!
# The checked inliner with the other runtimes and tables of builtins

* **`leanVeirCntHyd_of_front`**: `leanVeirCnt_of_front` (numbers of any size, with a number runtime that counts and frees)
  with the inliner between the front and the emitter.
* **`optP_eval`**, `optP_div`: the optimiser for any table `pr` of builtins.
* `mulFree_rtH`: the linked side of the tests meets the premise of the jumps.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Middle.M4 (Prims progP)

namespace Middle.Inline.Hyd

/-! ## Any table of builtins -/

section
open LcnfProof.Impure

/-- The passes of the optimiser, and the step for self tail calls, with the builtins `pr`. -/
def optP (pr : Prims) (root : Name) (o : Opt.Opts) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let ds' := optSteps (optStep pr root) o root ds
  acceptDs pr fuelG (tailProps ds') ds'

/-- The optimiser of the route is the instance for `Nat`. -/
theorem optP_nat (o : Opt.Opts) (ds : Array (Decl .impure)) :
    optP LcnfProof.PassB.N.natPrimsB LcnfProof.PassB.mainName o ds = optRounds o ds := rfl

/-- **The optimiser keeps the value of every entry `f`**, for every table of builtins. -/
theorem optP_eval {pr : Prims} {root f : Name} {o : Opt.Opts} {ds : Array (Decl .impure)} {v : IVal}
    (h : ∃ n, evalDecl (progP pr ds) n f = .ok v) : ∃ n, evalDecl (progP pr (optP pr root o ds)) n f = .ok v :=
  acceptDs_eval (optSteps_ind (M := fun ds => ∃ n, evalDecl (progP pr ds) n f = .ok v) (fun _ _ h => acceptDs_eval h) _ _ h)

theorem optP_div {pr : Prims} {root f : Name} {o : Opt.Opts} {ds : Array (Decl .impure)}
    (h : ∀ n, evalDecl (progP pr ds) n f = .timeout) : ∀ n, evalDecl (progP pr (optP pr root o ds)) n f = .timeout :=
  acceptDs_div (optSteps_ind (M := fun ds => ∀ n, evalDecl (progP pr ds) n f = .timeout) (fun _ _ h => acceptDs_div h) _ _ h)

end

/-! ## Numbers of any size -/

section
open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.EmitWf Middle.ComposeK Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface15
open Middle.RouteRR.RcB (leanPure_of_gen gen_of_front)
open Middle.Mpn.RcCat PureVeir.Proof.Mpn
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

/-- **`leanVeirCntHyd_of_front` at a generated environment** `r` that passes the two checks, whatever generator and fuel gave
it. -/
theorem leanVeirCntHyd_of_gen {s : FrontSrc} (r : FrontOK s) {k' k'' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvB k' r = true) (ho : EraseProof.Machine.Iface2.opTypesR k'' r = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (o : Opt.Opts) (n₀ l : Nat) (ds : Array (Decl .impure)) (c : Cut) (q : CntProg),
        compileK4E n₀ p = .ok ds → cntCheck c (hydDs o ds) = true → emitCnt c (hydDs o ds) = .ok q →
        cntGate c (hydDs o ds) l q = true → CntCost c (hydDs o ds) < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → ∀ K, KernelRuns K → VeirNumCnt K l c (hydDs o ds) q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH, H⟩ := leanPure_of_gen r hcfg h ho hf hc
  exact ⟨p, hP, hv, hcf, hl, he, hH, fun o n₀ l ds c q hcp hk hq hg hcost n hev K hK =>
    veirNumCnt_of_pure hK (hydDs_num (H n₀ ds hcp n hev).1) (hydDs_wcheck (H n₀ ds hcp n hev).2.wcheck) hk hq hg hcost⟩

/-- **From Lean to VeIR with the checked inliner, for a number runtime that frees**: `leanVeirCnt_of_front`, where the
check, the emitter, the gate and the cost speak of the program after the inliner. -/
theorem leanVeirCntHyd_of_front {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (o : Opt.Opts) (n₀ l : Nat) (ds : Array (Decl .impure)) (c : Cut) (q : CntProg),
        compileK4E n₀ p = .ok ds → cntCheck c (hydDs o ds) = true → emitCnt c (hydDs o ds) = .ok q →
        cntGate c (hydDs o ds) l q = true → CntCost c (hydDs o ds) < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → ∀ K, KernelRuns K → VeirNumCnt K l c (hydDs o ds) q n :=
  have ⟨r, _, h, ho⟩ := gen_of_front h ho
  leanVeirCntHyd_of_gen r hcfg h ho hf hc

end

/-! ## The linked side of the tests -/

/-- The premise of the jumps holds for the linked side of VeIR's test harness. -/
theorem mulFree_rtH : MulFree Middle.RouteRR.Rc0.rtH := by
  intro f hf
  have h : Middle.RouteRR.Rc0.rtH.ext (PureVeir.Compiler.sym mulName) = some PureVeir.Proof.ovfMulModel := rfl
  rw [h] at hf
  cases hf
  exact frameFree_ovfMulModel

end Middle.Inline.Hyd
