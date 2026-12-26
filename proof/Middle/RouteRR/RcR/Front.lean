import Middle.RouteRR.RcR.Defs
import Middle.RouteRR.RcR.Link

/-!
# The compiler theorem for the emitter with reset and reuse

* `callDecl_srcB`: the number that the front's run of `ds` returns is returned by `srcRC e root ds`, if that program
  passes `srcB`, the first part of the gate (`callDecl_srcRC` asks for `rcCheckB`, the check of the other emitters).
* `veirNumMR0_of_pureX`: from λpure to VeIR for a counted program `X` and a table `A`; `veirNumMR0_of_pure`: for the
  gate `rcCheckR0`.
* **`leanVeirMR_of_front`**: the theorem from Lean to VeIR.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.RouteRR.RcR

open Middle.RouteRR.Rc0 (RcRt eV srcDs srcRC renP refsB callDecl_alpha callDecl_of_refsB)
open Middle.RouteRR.RcM (VBuilt buildC buildC_ok buildModule FewFuncs heap_of_few interp_of_levels handlers_of_decls)
open Middle.RouteRR.RcB (leanPure_of_frontK)

/-! ## The run of the emitted program -/

section
variable {e : FVarId} {root : Name} {ds : List (Decl .impure)}

/-- A run with the builtins `natPrimsC` is a run with the full table. -/
theorem callDecl_fullB (h : srcB e root ds = true) {n k : Nat}
    (hr : callDecl (progC ds) n root List.nil = .ok (.num k)) :
    callDecl (progFull ds) n root List.nil = .ok (.num k) := by
  obtain ⟨h1, -, h3, -, h5⟩ := srcB_sound h
  have hA : Agree (· ∈ reachD root ds) (progFull ds) (progC ds) := agree_progC (fun _ _ => rfl) h5 h3
  exact callDecl_agree (S := (· ∈ reachD root ds)) (P := progC ds) (Q := progFull ds)
    { decl := fun _ _ => rfl, prim := fun f hf hn => (hA.prim f hf hn).symm, closed := hA.closed,
      res := fun f hf hn ar g hg vs w hw =>
        hA.res f hf hn ar g (by rw [hA.prim f hf hn]; exact hg) vs w hw } h1 hr

/-- **From the front's run of `ds` to the run of the emitted program**, from the first part of the gate. -/
theorem callDecl_srcB (h : srcB e root (srcRC e root ds) = true) {n k : Nat}
    (hr : evalDecl (IProg.ofDeclsP ds) n root = .ok (.num k)) :
    callDecl (progFull (srcRC e root ds)) (n + 1) root List.nil = .ok (.num k) := by
  unfold srcRC at h ⊢
  split at h
  · rename_i h0
    rw [ite_eq_left h0]
    exact callDecl_of_evalR h hr
  · rename_i h0
    rw [ite_eq_right h0]
    unfold renP at h ⊢
    simp only at h ⊢
    split at h
    · rename_i hc
      rw [ite_eq_left hc]
      simp only [Bool.and_eq_true] at hc
      exact callDecl_fullB h (callDecl_alpha hc.2 (callDecl_of_refsB hc.1 hr))
    · rename_i hc
      rw [ite_eq_right hc]
      exact callDecl_of_evalR h hr

end

/-! ## From λpure to VeIR -/

theorem emitBuildRCR0_ok {K : Kd} {ds : Array (Decl .impure)} {q : VBuilt} (h : emitBuildRCR0 K ds = some q) :
    emitR eV LcnfProof.PassB.mainName (srcDs ds) K = .ok q.C ∧ buildModule q.C.module = some q.b := by
  unfold emitBuildRCR0 at h
  split at h
  · rename_i C hC
    obtain ⟨h1, h2⟩ := buildC_ok h
    exact ⟨by rw [h1]; exact hC, h2⟩
  · cases h

/-- **From the λpure program to VeIR**, for the counted program `X` and the table `A`: the form for an instance, where
the kernel computes the check of the literals `X` and `A`. -/
theorem veirNumMR0_of_pureX (rt : RcRt) {K : Kd} {fc fs l n : Nat} {A : Tab} {X : Cnt} {ds : Array (Decl .impure)}
    {q : VBuilt} (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hX : cntR K ds = X)
    (hk : rcCheckX fc fs A ds X = true) (hO : rcOutR LcnfProof.PassB.mainName X = true)
    (hq : emitBuildRCR0 K ds = some q) (hl : FewFuncs q) (hcost : BudgetR ds) : VeirNumMR0 rt l X q n := by
  obtain ⟨k, hk'⟩ := hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num hw hk'
  obtain ⟨hC, hb⟩ := emitBuildRCR0_ok hq
  have h1 := hk
  simp only [rcCheckX, rcCheckT, rcCheckR, Bool.and_eq_true] at h1
  have hheap := ofModule_ok (q.M rt) l (heap_of_few hb hl rt l)
  have hM := handlers_of_decls hb (decls_reuse hX h1.1.1.2 hC) (M := q.M rt) rfl rt.alloc rt.free
  exact interp_of_levels fun fi fuel lv => rcFrontS_levelS ⟨tm_ptr, tm_int⟩ hM hX hk hC hO
    (shaped_reuse hb rfl hX h1.1.1.2 hC hO) (callDecl_srcB h1.1.1.1 hr) hcost hheap.1 hheap.2
    (nla_ofModule (q.M rt) l) fi fuel lv

/-- **From the λpure program to VeIR**, with the gate `rcCheckR0`. -/
theorem veirNumMR0_of_pure (rt : RcRt) {K : Kd} {l n : Nat} {ds : Array (Decl .impure)} {q : VBuilt}
    (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hk : rcCheckR0 K ds = true)
    (hq : emitBuildRCR0 K ds = some q) (hl : FewFuncs q) (hcost : BudgetR ds) :
    VeirNumMR0 rt l (cntR K ds) q n := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hk
  exact veirNumMR0_of_pureX rt hm hw rfl h1 h2 hq hl hcost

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
`buildModule` give the module `q`, `q` has fewer than `2 ^ 59` functions, and the references that a run creates stay
within the 32-bit counters (`BudgetR`). If Lean evaluates `p` to `n`, then for every heap limit `l` and every allocator
and release function `rt` the VeIR run of `q` returns `n` and frees every heap object that it allocated, or the model of
the run fails at every fuel and level. The module is the one in memory; no printer or parser is involved. -/
theorem leanVeirMR_of_front {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (K : Kd) (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VBuilt),
        compileK4E n₀ p = .ok ds → rcCheckR0 K ds = true → emitBuildRCR0 K ds = some q →
        FewFuncs q → BudgetR ds →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNumMR0 rt l (cntR K ds) q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH, H⟩ := leanPure_of_frontK hcfg h ho hf hc
  exact ⟨p, hP, hv, hcf, hl, he, hH, fun K n₀ l ds q hcp hk hq hfew hcost n hev rt =>
    veirNumMR0_of_pure rt (H n₀ ds hcp n hev).1 (H n₀ ds hcp n hev).2.wcheck hk hq hfew hcost⟩

end

end Middle.RouteRR.RcR
