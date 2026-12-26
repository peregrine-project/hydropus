import Middle.RouteRR.RcM.Link
import Middle.RouteRR.RcB.Pure
import Middle.RouteRR.RcB.Emit

/-!
# The emitted module and VeIR's module built from it

The module is `buildModule C.module`, with no text and no parser.

* `VBuilt`, `buildC`: an emitted module together with the module built from it.
* `VBuilt.M`, `VBuilt.m₀`: its module environment with the externals of the linked side, and
  VeIR's start memory.
* `FewFuncs`: fewer than `2^59` functions; then the start memory lies below `2^64`
  (`heap_of_few`).
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.Ren
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.RouteRR.RcM

open Middle.RouteRR.Rc0 (RcRt eV rcCheck0 RunCost srcDs callDecl_srcRC)
open Middle.RouteRR.RcB (rcCheckB0 rcCheckB0_old rcInlB rcOutBB_of_parts leanPure_of_frontK)

/-- The emitted module and VeIR's module built from it. -/
structure VBuilt where
  C : Compiled
  b : Built

/-- The built module with the externals of the linked side. -/
def VBuilt.M (q : VBuilt) (rt : RcRt) : ModuleEnv q.b.ctx := { functions := q.b.functions, externals := rt.ext }

/-- VeIR's start memory with heap limit `l`. -/
abbrev VBuilt.m₀ (q : VBuilt) (rt : RcRt) (l : Nat) : MemoryState := MemoryState.ofModule (q.M rt) l

/-- VeIR's module of an emitted module. -/
def buildC (C : Compiled) : Option VBuilt :=
  match buildModule C.module with
  | some b => some ⟨C, b⟩
  | none => none

/-- **The counted emitter with owned parameters, and `buildModule`.** -/
def emitBuildRC0 (ds : Array (Decl .impure)) : Option VBuilt :=
  match emitRC0 eV LcnfProof.PassB.mainName (srcDs ds) with
  | .ok C => buildC C
  | .error _ => none

/-- **The counted emitter with borrowed parameters, and `buildModule`.** -/
def emitBuildRCB0 (ds : Array (Decl .impure)) : Option VBuilt :=
  match emitRCB0 eV LcnfProof.PassB.mainName (srcDs ds) true with
  | .ok C => buildC C
  | .error _ => none

theorem buildC_ok {C : Compiled} {q : VBuilt} (h : buildC C = some q) :
    q.C = C ∧ buildModule q.C.module = some q.b := by
  unfold buildC at h
  split at h
  · rename_i b hb; cases h; exact ⟨rfl, hb⟩
  · cases h

theorem emitBuildRC0_ok {ds : Array (Decl .impure)} {q : VBuilt} (h : emitBuildRC0 ds = some q) :
    emitRC0 eV LcnfProof.PassB.mainName (srcDs ds) = .ok q.C ∧ buildModule q.C.module = some q.b := by
  unfold emitBuildRC0 at h
  split at h
  · rename_i C hC
    obtain ⟨h1, h2⟩ := buildC_ok h
    exact ⟨by rw [h1]; exact hC, h2⟩
  · cases h

theorem emitBuildRCB0_ok {ds : Array (Decl .impure)} {q : VBuilt} (h : emitBuildRCB0 ds = some q) :
    emitRCB0 eV LcnfProof.PassB.mainName (srcDs ds) true = .ok q.C ∧ buildModule q.C.module = some q.b := by
  unfold emitBuildRCB0 at h
  split at h
  · rename_i C hC
    obtain ⟨h1, h2⟩ := buildC_ok h
    exact ⟨by rw [h1]; exact hC, h2⟩
  · cases h

/-- **The resource condition**: fewer than `2^59` functions. The start memory then lies below `2^64`. -/
def FewFuncs (q : VBuilt) : Prop := q.C.module.funcs.length < 2 ^ 59

/-- The start memory of the built module lies below `2^64`. -/
theorem heap_of_few {q : VBuilt} (hb : buildModule q.C.module = some q.b) (hl : FewFuncs q) (rt : RcRt) (l : Nat) :
    (q.m₀ rt l).nextBase < 2 ^ 64 := by
  have h := build_nextBase hb (M := q.M rt) rfl rfl l
  unfold FewFuncs at hl
  show (MemoryState.ofModule (q.M rt) l).nextBase < 2 ^ 64
  omega

/-! ## The conclusions -/

/-- **The conclusion for owned parameters**: VeIR's run of the built module returns the box of `n` and every heap
object that the run allocated is freed, or the counted model fails at every fuel and level. The model runs the module's own `lean_nat_overflow_mul`
(`ovfOf`) and fails where that does not return the box of a product below `2^63` with only dead new objects. -/
def VeirNumM0 (rt : RcRt) (l : Nat) (ds : Array (Decl .impure)) (q : VBuilt) (n : Nat) : Prop :=
  (∃ r, interpretSym (q.M rt) E2E.rootSym #[] (q.m₀ rt l) = .ok r ∧ RunFreed n (q.m₀ rt l) r) ∨
  ∀ fi fuel lv, ∃ op, @knotRC (ovfOf (q.M rt)) E2E.Tm fi
    (fueled fuel (tableG eV LcnfProof.PassB.mainName (srcDs ds))) lv E2E.rootSym #[] (q.m₀ rt l) = .fail op

/-- **The conclusion for borrowed parameters.** -/
def VeirNumMB0 (rt : RcRt) (l : Nat) (ds : Array (Decl .impure)) (q : VBuilt) (n : Nat) : Prop :=
  (∃ r, interpretSym (q.M rt) E2E.rootSym #[] (q.m₀ rt l) = .ok r ∧ RunFreed n (q.m₀ rt l) r) ∨
  ∀ fi fuel lv, ∃ op, @knotRCN (ovfOf (q.M rt)) E2E.Tm fi
    (fueled fuel (tableIB eV LcnfProof.PassB.mainName (srcDs ds) true)) lv E2E.rootSym #[] (q.m₀ rt l) = .fail op

/-! ## From λpure to VeIR -/

/-- **From the λpure program to VeIR**, owned parameters. -/
theorem veirNumM0_of_pure (rt : RcRt) {l n : Nat} {ds : Array (Decl .impure)} {q : VBuilt}
    (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hk : rcCheck0 ds = true) (hq : emitBuildRC0 ds = some q)
    (hl : FewFuncs q) (hcost : RunCost ds < 2 ^ 32) : VeirNumM0 rt l ds q n := by
  obtain ⟨k, hk'⟩ := hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num hw hk'
  obtain ⟨hC, hb⟩ := emitBuildRC0_ok hq
  have hO := Rc0.Typ.rcOutB_of_check hk hC
  have hheap := ofModule_ok (q.M rt) l (heap_of_few hb hl rt l)
  have hM := handlers_of_decls hb (decls_owned hC) (M := q.M rt) rfl rt.alloc rt.free
  exact interp_of_levels fun fi fuel lv => rcFront_levelS ⟨tm_ptr, tm_int⟩ hM hk hC hO
    (shaped_owned hb rfl hO) (callDecl_srcRC hk hr) hcost hheap.1 hheap.2 fi fuel lv

/-- **From the λpure program to VeIR**, borrowed parameters. -/
theorem veirNumMB0_of_pure (rt : RcRt) {l n : Nat} {ds : Array (Decl .impure)} {q : VBuilt}
    (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hk : rcCheckB0 ds = true) (hq : emitBuildRCB0 ds = some q)
    (hi : rcInlB eV LcnfProof.PassB.mainName (srcDs ds) true = true) (hl : FewFuncs q)
    (hcost : RunCost ds < 2 ^ 32) : VeirNumMB0 rt l ds q n := by
  obtain ⟨k, hk'⟩ := hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num hw hk'
  obtain ⟨hC, hb⟩ := emitBuildRCB0_ok hq
  have hO := rcOutBB_of_parts hk hC hi
  have hheap := ofModule_ok (q.M rt) l (heap_of_few hb hl rt l)
  have hM := handlers_of_decls hb (decls_borrowed hC) (M := q.M rt) rfl rt.alloc rt.free
  exact interp_of_levels fun fi fuel lv => rcFrontB_levelS ⟨tm_ptr, tm_int⟩ hM hk hC hO
    (shaped_borrowed hb rfl hk hC hO) (callDecl_srcRC (rcCheckB0_old hk) hr) hcost hheap.1 hheap.2
    (nla_ofModule (q.M rt) l) fi fuel lv

/-! ## From Lean to VeIR -/

section
open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK Middle.ComposeK.Iface9 Middle.ComposeK.Iface15

/-- **The compiler theorem for a module that frees its memory, about the built module.** From the four kernel
evaluations of `leanVeir_of_front` at a front source: for every compilation to a λpure program that passes `rcCheck0`,
every successful run of the counted emitter and of `buildModule`, and every linked side `rt`, VeIR's run of the built
module returns the value of the Lean program and frees every heap object that it allocated, or the model fails at every
fuel and level. -/
theorem leanVeirM_of_front {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VBuilt),
        compileK4E n₀ p = .ok ds → rcCheck0 ds = true → emitBuildRC0 ds = some q →
        FewFuncs q → RunCost ds < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNumM0 rt l ds q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH, H⟩ := leanPure_of_frontK hcfg h ho hf hc
  exact ⟨p, hP, hv, hcf, hl, he, hH, fun n₀ l ds q hcp hk hq hfew hcost n hev rt =>
    veirNumM0_of_pure rt (H n₀ ds hcp n hev).1 (H n₀ ds hcp n hev).2.wcheck hk hq hfew hcost⟩

/-- **The compiler theorem for a module that frees its memory and borrows parameters, about the built module.** The
check `rcInlB` of the emitted functions is still computed. -/
theorem leanVeirMB_of_front {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VBuilt),
        compileK4E n₀ p = .ok ds → rcCheckB0 ds = true → emitBuildRCB0 ds = some q →
        rcInlB eV LcnfProof.PassB.mainName (srcDs ds) true = true → FewFuncs q → RunCost ds < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNumMB0 rt l ds q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH, H⟩ := leanPure_of_frontK hcfg h ho hf hc
  exact ⟨p, hP, hv, hcf, hl, he, hH, fun n₀ l ds q hcp hk hq hi hfew hcost n hev rt =>
    veirNumMB0_of_pure rt (H n₀ ds hcp n hev).1 (H n₀ ds hcp n hev).2.wcheck hk hq hi hfew hcost⟩

end

end Middle.RouteRR.RcM
