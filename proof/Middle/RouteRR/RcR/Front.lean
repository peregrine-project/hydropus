import Middle.RouteRR.RcR.Defs
import Middle.RouteRR.RcR.Link

/-!
# The compiler theorem for the emitter with reset and reuse

* `callDecl_srcB`: the number that the front's run of `ds` returns is returned by `nmP ds`, if that program passes `srcB`, the first
  part of the gate.
* `veirNumMR0_of_pureX`: from λpure to VeIR for a counted program `X`; `veirNumMR0_of_pure`: for the gate `rcCheckR0`.
* **`leanVeirMR_of_front`**: the theorem from Lean to VeIR.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.RouteRR.RcR

open Middle.RouteRR.Rc0 (RcRt eV)
open Middle.RouteRR.RcM (VBuilt buildC buildC_ok buildModule FewFuncs heap_of_few interp_of_levels handlers_of_decls)
open Middle.RouteRR.RcB (leanPure_of_frontK)

/-! ## The run of the emitted program -/

section
variable {e : FVarId} {root : Name} {ds : List (Decl .impure)}

/-- A run with the builtins of the front's program is a run with the full table. -/
theorem callDecl_fullP (h : srcB e root ds = true) {n k : Nat}
    (hr : callDecl (IProg.ofDeclsP ds) n root List.nil = .ok (.num k)) :
    callDecl (progFull ds) n root List.nil = .ok (.num k) := by
  obtain ⟨h1, -, h3, -, h5⟩ := srcB_sound h
  have hA : Agree (· ∈ reachD root ds) (progFull ds) (progC ds) := agree_progC (fun _ _ => rfl) h5 h3
  have hp : ∀ f, f ∈ reachD root ds → (progC ds).decl? f = none →
      (IProg.ofDeclsP ds).prim? f = (progFull ds).prim? f := fun f hf hn => by
    simp only [IProg.ofDeclsP, primsP, natPrimsC_spec f (h3 f hf hn), ite_true, progFull]
  exact callDecl_agree (S := (· ∈ reachD root ds)) (P := IProg.ofDeclsP ds) (Q := progFull ds)
    { decl := fun _ _ => rfl, prim := fun f hf hn => hp f hf hn, closed := hA.closed,
      res := fun f hf hn ar g hg vs w hw =>
        hA.res f hf hn ar g (by rw [← hp f hf hn]; exact hg) vs w hw } h1 hr

/-- **`nmP` changes no numeric result of the front's program.** No condition on `ds`. -/
theorem callDecl_nmS {n k : Nat} (hr : callDecl (IProg.ofDeclsP ds) n root List.nil = .ok (.num k)) :
    ∃ N, callDecl (IProg.ofDeclsP (Uniq.nmP ds)) N root List.nil = .ok (.num k) := by
  obtain ⟨N, v', h1, h2⟩ := (Gate.uq_aux (Q := IProg.ofDeclsP ds) (Q' := IProg.ofDeclsP (Uniq.nmP ds)) (Gate.nmP_decl ds) rfl
    (fun f ar g hp => by
      simp only [IProg.ofDeclsP, primsP] at hp
      split at hp
      · exact Gate.gvu_impure hp
      · cases hp) n).2.2.1 root List.nil List.nil _ .nil hr
  cases h2
  exact ⟨N, h1⟩

/-- **From the front's run of `ds` to the run of the emitted program**, from the first part of the gate. -/
theorem callDecl_srcB (h : srcB e root (Uniq.nmP ds) = true) {n k : Nat}
    (hr : evalDecl (IProg.ofDeclsP ds) n root = .ok (.num k)) :
    ∃ N, callDecl (progFull (Uniq.nmP ds)) N root List.nil = .ok (.num k) := by
  obtain ⟨N, hN⟩ := callDecl_nmS (callDecl_of_evalDecl hr)
  exact ⟨N, callDecl_fullP h hN⟩

end

/-- The two parts of the gate. -/
theorem rcCheckR0_parts {K : Kd} {ds : Array (Decl .impure)} (h : rcCheckR0 K ds = true) :
    rcCheckR (fuelR (cntR K ds)) eV LcnfProof.PassB.mainName (srcDs ds) (cntR K ds) = true ∧
      rcOutR LcnfProof.PassB.mainName (cntR K ds) = true := Bool.and_eq_true_iff.1 h

/-- `callDecl_srcB` for the front's program. -/
theorem callDecl_srcDs {fc n k : Nat} {ds : Array (Decl .impure)} {X : Cnt}
    (h : rcCheckR fc eV LcnfProof.PassB.mainName (srcDs ds) X = true)
    (hr : evalDecl (QW ds) n LcnfProof.PassB.mainName = .ok (.num k)) :
    ∃ N, callDecl (progFull (srcDs ds)) N LcnfProof.PassB.mainName List.nil = .ok (.num k) := by
  simp only [rcCheckR, Bool.and_eq_true] at h
  exact callDecl_srcB h.1.1 hr

/-! ## From λpure to VeIR -/

theorem emitBuildRCR0_ok {K : Kd} {ds : Array (Decl .impure)} {q : VBuilt} (h : emitBuildRCR0 K ds = some q) :
    emitR eV LcnfProof.PassB.mainName (srcDs ds) K = .ok q.C ∧ buildModule q.C.module = some q.b := by
  unfold emitBuildRCR0 at h
  split at h
  · rename_i C hC
    obtain ⟨h1, h2⟩ := buildC_ok h
    exact ⟨by rw [h1]; exact hC, h2⟩
  · cases h

/-- **From the λpure program to VeIR**, for the counted program `X`: the form for an instance, where the kernel computes the
check of the literal `X`. -/
theorem veirNumMR0_of_pureX (rt : RcRt) {K : Kd} {fc l n : Nat} {X : Cnt} {ds : Array (Decl .impure)}
    {q : VBuilt} (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hX : cntR K ds = X)
    (hk : rcCheckX fc ds X = true) (hO : rcOutR LcnfProof.PassB.mainName X = true)
    (hq : emitBuildRCR0 K ds = some q) (hl : FewFuncs q) : VeirNumMR0 rt l X q n := by
  obtain ⟨k, hk'⟩ := hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num hw hk'
  obtain ⟨hC, hb⟩ := emitBuildRCR0_ok hq
  have h1 := hk
  simp only [rcCheckX, rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨N, hN⟩ := callDecl_srcB h1.1.1 hr
  have hheap := ofModule_ok (q.M rt) l (heap_of_few hb hl rt l)
  have hM := handlers_of_decls hb (decls_reuse hX h1.1.2 hC) (M := q.M rt) rfl rt.alloc rt.free
  exact interp_of_levels fun fi fuel lv => rcFrontS_levelS ⟨tm_ptr, tm_int⟩ hM hX hk hC hO
    (shaped_reuse hb rfl hX h1.1.2 hC hO) hN hheap.1 hheap.2
    (nla_ofModule (q.M rt) l) fi fuel lv

/-- **From the λpure program to VeIR**, with the gate `rcCheckR0`. -/
theorem veirNumMR0_of_pure (rt : RcRt) {K : Kd} {l n : Nat} {ds : Array (Decl .impure)} {q : VBuilt}
    (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hk : rcCheckR0 K ds = true)
    (hq : emitBuildRCR0 K ds = some q) (hl : FewFuncs q) :
    VeirNumMR0 rt l (cntR K ds) q n := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hk
  exact veirNumMR0_of_pureX rt hm hw rfl h1 h2 hq hl

/-! ## From Lean to VeIR -/

section
open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK Middle.ComposeK.Iface9 Middle.ComposeK.Iface15

/-- **The compiler theorem for a module that frees its memory, borrows parameters and uses cells again, about the
built module.**

Hypotheses on the front source `s`, as in `leanVeir_of_front`: the configuration is `cfgK` (`hcfg`); the environment type
checks and declares `Nat`, `Bool` and the kernel's operations on `Nat` as in Lean (`h`); `Nat.beq` and `Nat.sub` have
their usual types (`ho`); the conditions on the declarations hold (`hf`); the declarations that the main term uses pass
the checks of the correctness proof of erasure (`hc`).

Conclusion: there is a typed program `p` with the data of `s` such that the following holds for every kind `K` of the
emitter. Suppose the compiler gives a λpure program `ds` that passes the check `rcCheckR0 K`, the emitter and
`buildModule` give the module `q`, and `q` has fewer than `2 ^ 59` functions. If Lean evaluates `p` to `n`, then for every
heap limit `l` and every allocator and release function `rt` the VeIR run of `q` returns `n` and frees every heap object
that it allocated, or the model of the run fails at every fuel and level (also where an object gets its `2^32`-th
reference). The module is the one in memory; no printer or parser is involved. -/
theorem leanVeirMR_of_front {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (K : Kd) (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VBuilt),
        compileK4E n₀ p = .ok ds → rcCheckR0 K ds = true → emitBuildRCR0 K ds = some q →
        FewFuncs q →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNumMR0 rt l (cntR K ds) q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH, H⟩ := leanPure_of_frontK hcfg h ho hf hc
  exact ⟨p, hP, hv, hcf, hl, he, hH, fun K n₀ l ds q hcp hk hq hfew n hev rt =>
    veirNumMR0_of_pure rt (H n₀ ds hcp n hev).1 (H n₀ ds hcp n hev).2.wcheck hk hq hfew⟩

end

end Middle.RouteRR.RcR
