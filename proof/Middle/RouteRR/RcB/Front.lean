import Middle.RouteRR.RcB.Emit
import Middle.RouteRR.RcB.Pure

/-!
# The compiler theorem for a module that frees its memory, with borrowed parameters

`leanVeirRC_of_front` (`Rc0/Front.lean`) for the emitter `compileProgRCB` with `projB = true`: the
front half is `leanPure_of_frontK` (`Pure.lean`), the last step is `veirNumRCB0_of_pure` (`Emit.lean`).
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.RouteRR.RcB

open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK Middle.ComposeK.Iface9 Middle.ComposeK.Iface15
open Middle.RouteRR.Rc0 (RcRt VProgRC EmitResRC RunCost)

/-- **The compiler theorem for a module that frees its memory and borrows parameters**, with the fuels of the
checks of the environment as parameters (`k`, `tk`, `k'`).

Hypotheses on the front source `s`, as in `leanVeir_of_frontK`: the configuration is `cfgK` (`hcfg`); the
environment type checks and declares `Nat`, `Bool` and the kernel's operations on `Nat` as in Lean (`h`);
`Nat.beq` and `Nat.sub` have their usual types (`ho`); the conditions on the declarations hold (`hf`); the
declarations that the main term uses pass the checks of the correctness proof of erasure (`hc`).

Conclusion: there is a typed program `p` with the data of `s` such that the following holds. Suppose the
compiler gives a λpure program `ds` that passes the check `rcCheckB0`, the emitter with borrowed parameters
gives a module `q` that passes the check `rcGateB0`, the start memory with heap limit `l` lies below
`2 ^ 64`, and the run creates fewer than `2 ^ 32` references. If Lean evaluates `p` to `n`, then for every
allocator and release function `rt` the VeIR run of `q` returns `n` and frees every heap object that it
allocated, or the model of the run fails at every fuel and level. -/
theorem leanVeirRCB_of_frontK {s : FrontSrc} {k tk k' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck k tk k' s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR k' r) k tk s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgRC),
        compileK4E n₀ p = .ok ds → rcCheckB0 ds = true → emitCompileRCB0 ds = .ok q →
        rcGateB0 ds q = true → EmitResRC l q → RunCost ds < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNumRCB0 rt l ds q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH, H⟩ := leanPure_of_frontK hcfg h ho hf hc
  exact ⟨p, hP, hv, hcf, hl, he, hH, fun n₀ l ds q hcp hk hq hg hres hcost n hev rt =>
    veirNumRCB0_of_pure rt (H n₀ ds hcp n hev).1 (H n₀ ds hcp n hev).2.wcheck hk hq hg hres hcost⟩

/-- **The compiler theorem for a module that frees its memory and borrows parameters**:
`leanVeirRCB_of_frontK` with all fuels `300`.

Hypotheses on the front source `s`: the configuration is `cfgK`; the environment type checks and declares
`Nat`, `Bool` and the kernel's operations on `Nat` as in Lean; `Nat.beq` and `Nat.sub` have their usual types; the
conditions on the declarations hold; the declarations that the main term uses pass the checks of the
correctness proof of erasure. Conclusion: a typed program `p` with the data of `s` exists. If compiler and
emitter succeed on it with the checks `rcCheckB0` and `rcGateB0`, the start memory lies below `2 ^ 64`, the run
creates fewer than `2 ^ 32` references, and Lean evaluates `p` to `n`, then the VeIR run returns `n` and frees
every heap object that it allocated, or the model of the run fails at every fuel and level. -/
theorem leanVeirRCB_of_front {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgRC),
        compileK4E n₀ p = .ok ds → rcCheckB0 ds = true → emitCompileRCB0 ds = .ok q →
        rcGateB0 ds q = true → EmitResRC l q → RunCost ds < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNumRCB0 rt l ds q n :=
  leanVeirRCB_of_frontK hcfg h ho hf hc

end Middle.RouteRR.RcB
