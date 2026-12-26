import Middle.ComposeK.FinalL
import EraseProof.Machine.Iface3.PlusCex

/-!
# Lean to VeIR from the erasure statement with saturated operations

The premise on λ successor alternatives alone does not make the erasure statement true: at
`t6App (Nat.add 1) 3` the stored body applies `Nat.add` to one argument, so `WfLB.satL` fails.
This file composes the kernel front from an erasure statement with a second premise on the collected
declarations: every realised operation occurs applied to its arity in their values and compiled
pre-definitions and in the main term, and the successor alternatives of the pre-definitions are λs.

* `K1_frontM_ofLS`, `pipelineKCLS`, `lean_veir_correct_DCLS`, `lean_veir_correct_DCLS_of`: Lean to
  VeIR from that erasure statement;
* non-vacuity at `5` and `2 ^ 62 + 1` with both conditions (`five_k1_instanceLS`,
  `big_k1_instanceLS`); the check of `OpsSatF` holds at a `Nat.casesOn` program and a structural
  recursion and fails at `t6Plus 3`.

Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV

namespace Middle.ComposeK

/-! ## K1's front statement -/

/-- **K1's front statement with λ successor alternatives and saturated operations, from the
corrected erasure statement**: the premises `SuccLamOK` and saturation of the operations are passed
to the erasure statement.
Counterpart: `erase_correct` (`MR E/ErasureFunctionProperties.v:657`). -/
theorem K1_frontM_ofLS (hE : erasePureD_erasesMR_statementLS) : K1_frontM_statementLS := by
  intro p q hp hnat hS hH hC hL0 hO hq
  unfold frontM at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · cases hq
    obtain ⟨lenv', tb', hpq, her, hdeps, hlc, hwf, hL⟩ :=
      hE hp.henv hp.hwf hp.hview ⟨hp.hpre, hC⟩ hnat hL0 hp.he hp.hty hcd (hO decls hcd) hep
    cases hpq
    obtain ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, hS'⟩ :=
      collectMSpec'_of hp.henv hp.hview hp.hpre hp.he hH hS hcd
    refine ⟨hwf, fun n ⟨v, hev, hnum⟩ => ?_⟩
    obtain ⟨hev', -⟩ := SrcEvalMA.restrictA hsub hcl hpcl hscl
      (fun _ _ h => SimInd.ctor_listed hp.henv h) (res_in hsub
        (collectDepsMachine_spec hp.henv hp.hview hp.hpre hp.he hH hS hcd).2.2.2.2.2.2.2.2
        hS.boolDecl) hc hev
    have H := MachineEnv.of hS' hL
    have hET := etaTotal_restrict hp.henv hsub hcl hC
    have hnum' : v = .lit (.natVal n) := hnum
    subst hnum'
    obtain ⟨vb, hvb, hevb⟩ :=
      erases_correct_MR hp.henv hp.hwf hsub hinj hbinj harity hlc hS'.boolDecl H hET hp.he hp.hty
        her hdeps hev'
    have hvv := Middle.LBoxNat.evalS_idem H.rgood hevb
    have henc := EraseProof.MachineMR.erasesM_case_lit H.table H.natNE H.add H.shl n vb hvb
    have := AsmNat.LBEvalD.deterministic henc.toD hvv.toD
    rw [← this] at hevb
    exact hevb
  · cases hq

/-! ## The composition -/

theorem k1LS_m4_side (H : K1_frontM_statementLS) (n₀ : Nat) :
    ∀ q, (k1PassDLS H).post q → (Middle.LBoxWf.m4Pass n₀).pre q :=
  fun _ h => h

/-- **The kernel front's pipeline from the kernel front pass** (precondition with `CasesShapeOK` and
`SuccLamOK`). Counterpart: `correct_rel_compose` (`LambdaANF/toplevel_theorems.v:901`). -/
def pipelineKCLS (H : K1_frontM_statementLS) (n₀ : Nat) : PassI LeanMN PureN :=
  ((((((k1PassDLS H).comp (Middle.LBoxWf.m4Pass n₀) (k1LS_m4_side H n₀)).comp
    LcnfProof.PassB.N.WfB.guardPass (m4_guard_side n₀)).comp passBPass3S guard_passB_side).comp
    chainGuard passB_chainGuard_side).comp purePassC3 chainGuard_pure_side)

/-- The compiler of `pipelineKCLS` is the composed compiler. -/
theorem pipelineKCLS_compile (H : K1_frontM_statementLS) (n₀ : Nat) (p : FrontProg) :
    (pipelineKCLS H n₀).compile p = compileK4 n₀ p := rfl

/-- **Correctness of `pipelineKCLS`**. -/
theorem pipelineKCLS_correct (H : K1_frontM_statementLS) (n₀ : Nat)
    {p : FrontProg} {ds : Array (Decl .impure)} {n : Nat} (hp : (pipelineKCLS H n₀).pre p)
    (hc : (pipelineKCLS H n₀).compile p = .ok ds) (hv : LeanMN.Eval p n) :
    PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨m, hm, hR⟩ := (pipelineKCLS H n₀).correct hp hc hv
  have hwf : WfPure ds := (pipelineKCLS H n₀).wf hp hc
  have e : m = n := by
    obtain ⟨_, u₅, -, ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩, e₆⟩ := hR
    exact e₆.trans (e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁))))
  subst e
  exact ⟨hm, hwf⟩

/-! ## The end-to-end statement -/

/-- **The goal statement with λ successor alternatives and saturated operations**:
`lean_veir_correct_statementDC` with `SuccLamOK p.P p.e` and `OpsSatF p` added to the precondition. -/
def lean_veir_correct_statementDCLS : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → SuccLamOK p.P p.e →
    OpsSatF p → ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4 n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n

/-- The statement without `OpsSatF` implies the one with it. -/
theorem lean_veir_correct_statementDCLS_of_DCL (h : lean_veir_correct_statementDCL) :
    lean_veir_correct_statementDCLS :=
  fun p hF hnat hM hC hS hL _ => h p hF hnat hM hC hS hL

/-- **Lean to VeIR, kernel front, from the front statement of K1** (hypothesis `H`). Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLS (H : K1_frontM_statementLS) : lean_veir_correct_statementDCLS := by
  intro p hF hnat hM hC hS hL hO n₀ l ds q hc hq hl hpo n hv rt
  obtain ⟨hm, hwf⟩ := pipelineKCLS_correct H n₀ (p := p) ⟨hF, hnat, hM, hC, hS, hL, hO⟩ hc hv
  exact veirNum_of_pure l hm hwf (primsB_compileK4 hc hwf) hq hl hpo rt

/-- **Lean to VeIR, kernel front, from the corrected erasure statement**: the one open statement
is the corrected erasure statement `hE`; the simulation, `EtaTotal`, the passes after K1 and the
emitter are proved. Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLS_of (hE : erasePureD_erasesMR_statementLS) :
    lean_veir_correct_statementDCLS :=
  lean_veir_correct_DCLS (K1_frontM_ofLS hE)

/-! ## Non-vacuity -/

theorem casesOpsSatB : opsSatFB casesS.view cfgK eCases = true := by decide +kernel

theorem recOpsSatB : opsSatFB recS.view cfgK eRec = true := by decide +kernel

theorem fiveOpsSatB : opsSatFB allS.view cfgK eFive = true := by decide +kernel

theorem bigOpsSatB : opsSatFB allS.view cfgK eBig = true := by decide +kernel

/-- The counterexample with the unsaturated `Nat.add` fails `OpsSatF`'s check. -/
theorem t6OpsSatB :
    opsSatFB EraseProof.Machine.Iface3.t6S.view cfgK EraseProof.Machine.Iface3.eT6 = false := by
  decide +kernel


/-- **`instK_of` with `SuccLamOK` and `OpsSatF`**: the hypotheses at a program with K1's
precondition, its `casesOn` shape, its λ successor alternatives and its saturated operations. -/
theorem instKLS_of {Ps : List ConstantInfo} {view : EnvView} {e : Lean.Expr} {k : Nat}
    (hp : ∃ p : FrontProg, p.P = Ps ∧ p.view = view ∧ p.cfg = cfgK ∧ p.e = e ∧ K1Pre p)
    (hs : casesShapeB Ps = true) (hsl : succLamOKB Ps e = true) (hos : opsSatFB view cfgK e = true)
    (he : e = .lit (.natVal k)) (hw : wfRunB (frontMDOf view cfgK e) = true)
    (hr : runKB 3 view cfgK e = true) (hev : frontEvalS 1000 view cfgK e = some (enc k)) :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)),
      FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
      CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ SuccLamOK p.P p.e ∧ OpsSatF p ∧
      compileK4 3 p = .ok ds ∧ LeanMN.Eval p k ∧
      (frontM p = .ok L ∧ WfLB L ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval L n) ∧
      WfPure ds ∧ PureN.Eval ds k := by
  obtain ⟨p, hP, hv, hc, hpe, hpre⟩ := hp
  obtain ⟨q, hq, hwq⟩ := wfRun_of_B hw
  obtain ⟨L, ds, hL, hevL, hds⟩ := runKB_sound hr hev
  have hqL : q = L := by rw [hq] at hL; cases hL; rfl
  subst hqL
  have hF : frontM p = .ok q := by rw [frontM_eq, hv, hc, hpe, hq]
  have hcK : compileK4 3 p = .ok ds := (compileK4_eq 3 p ds).mpr ⟨q, hF, hds⟩
  obtain ⟨m, hm, hR⟩ := (tailK4 3).correct hwq hds hevL
  have e : m = k := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  subst e
  have hwf : WfPure ds := (tailK4 3).wf hwq hds
  obtain ⟨hFH, hnat, hMS, hCH⟩ := hpre
  have hSL : SuccLamOK p.P p.e := by rw [hP, hpe]; exact succLamOK_of_B hsl
  have hpk : p.e = .lit (.natVal m) := hpe.trans he
  have hOS : OpsSatF p := opsSatF_of_B (by rw [hv, hc, hpe]; exact hos)
  refine ⟨p, q, ds, hFH, hnat, hMS, hCH, hP ▸ casesShapeOK_of_B hs, hSL, hOS, hcK,
    (leanMN_eval_lit hpk m).mpr rfl, ⟨hF, hwq, fun n hn => ?_⟩, hwf, hm⟩
  rw [(leanMN_eval_lit hpk n).mp hn]
  exact hevL

/-- **`5`, end to end up to the emitter, with `SuccLamOK`.** -/
theorem five_k1_instanceLS :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)),
      FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
      CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ SuccLamOK p.P p.e ∧ OpsSatF p ∧
      compileK4 3 p = .ok ds ∧ LeanMN.Eval p (5 : Nat) ∧
      (frontM p = .ok L ∧ WfLB L ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval L n) ∧
      WfPure ds ∧ PureN.Eval ds (5 : Nat) :=
  instKLS_of (k1PreP_allLit 5) allShapeB fiveSuccLamB fiveOpsSatB rfl fiveWfDB fiveRunB fiveEvalS

/-- **`2 ^ 62 + 1`, end to end up to the emitter, with `SuccLamOK`.** -/
theorem big_k1_instanceLS :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)),
      FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
      CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ SuccLamOK p.P p.e ∧ OpsSatF p ∧
      compileK4 3 p = .ok ds ∧ LeanMN.Eval p (2 ^ 62 + 1 : Nat) ∧
      (frontM p = .ok L ∧ WfLB L ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval L n) ∧
      WfPure ds ∧ PureN.Eval ds (2 ^ 62 + 1 : Nat) :=
  instKLS_of (k1PreP_allLit (2 ^ 62 + 1)) allShapeB bigSuccLamB bigOpsSatB rfl bigWfDB bigRunB bigEvalS

/-- **`instK_of` with `SuccLamOK` and `OpsSatF`**, at a main term that need not be a literal: K1's
precondition, the two conditions, the front's output with `WfLB` and its λ□ value, and the λpure
program of the composed compiler at `3` with its value (the source evaluation is not stated). -/
theorem instKCLS_of {Ps : List ConstantInfo} {view : EnvView} {e : Lean.Expr} {fuel k : Nat}
    (hp : ∃ p : FrontProg, p.P = Ps ∧ p.view = view ∧ p.cfg = cfgK ∧ p.e = e ∧ K1Pre p)
    (hs : casesShapeB Ps = true) (hsl : succLamOKB Ps e = true) (hos : opsSatFB view cfgK e = true)
    (hw : wfRunB (frontMDOf view cfgK e) = true)
    (hr : runKB 3 view cfgK e = true) (hev : frontEvalS fuel view cfgK e = some (enc k)) :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)), K1Pre p ∧ CasesShapeOK p.P ∧
      SuccLamOK p.P p.e ∧ OpsSatF p ∧ p.e = e ∧ frontM p = .ok L ∧ WfLB L ∧ LBoxN.Eval L k ∧
      compileK4 3 p = .ok ds ∧ WfPure ds ∧ primsB ds = true ∧ PureN.Eval ds k := by
  obtain ⟨p, hP, hv, hc, hpe, hpre⟩ := hp
  obtain ⟨q, hq, hwq⟩ := wfRun_of_B hw
  obtain ⟨L, ds, hL, hevL, hds⟩ := runKB_sound hr hev
  have hqL : q = L := by rw [hq] at hL; cases hL; rfl
  subst hqL
  have hF : frontM p = .ok q := by rw [frontM_eq, hv, hc, hpe, hq]
  have hcK : compileK4 3 p = .ok ds := (compileK4_eq 3 p ds).mpr ⟨q, hF, hds⟩
  obtain ⟨m, hm, hR⟩ := (tailK4 3).correct hwq hds hevL
  have e : m = k := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  subst e
  have hwf : WfPure ds := (tailK4 3).wf hwq hds
  have hSL : SuccLamOK p.P p.e := by rw [hP, hpe]; exact succLamOK_of_B hsl
  have hOS : OpsSatF p := opsSatF_of_B (by rw [hv, hc, hpe]; exact hos)
  exact ⟨p, q, ds, hpre, hP ▸ casesShapeOK_of_B hs, hSL, hOS, hpe, hF, hwq, hevL, hcK, hwf,
    primsB_compileK4 hcK hwf, hm⟩

/-- **The program with one `Nat.casesOn`, from K1's precondition with both conditions to λpure.** -/
theorem cases_k1_instanceLS :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)), K1Pre p ∧ CasesShapeOK p.P ∧
      SuccLamOK p.P p.e ∧ OpsSatF p ∧ p.e = eCases ∧ frontM p = .ok L ∧ WfLB L ∧
      LBoxN.Eval L (2 : Nat) ∧ compileK4 3 p = .ok ds ∧ WfPure ds ∧ primsB ds = true ∧
      PureN.Eval ds (2 : Nat) :=
  instKCLS_of (k1PreP_of_checks casesEnvB casesCollectB rfl) casesShapeB' casesSuccLamB
    casesOpsSatB casesWfDB casesRunB casesEvalS

/-- **The structural recursion program, from K1's precondition with both conditions to
λpure.** -/
theorem rec_k1_instanceLS :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)), K1Pre p ∧ CasesShapeOK p.P ∧
      SuccLamOK p.P p.e ∧ OpsSatF p ∧ p.e = eRec ∧ frontM p = .ok L ∧ WfLB L ∧
      LBoxN.Eval L (4 : Nat) ∧ compileK4 3 p = .ok ds ∧ WfPure ds ∧ primsB ds = true ∧
      PureN.Eval ds (4 : Nat) :=
  instKCLS_of (k1PreP_of_checks recEnvB recCollectB rfl) recShapeB recSuccLamB recOpsSatB
    recWfDB recRunB recEvalS

end Middle.ComposeK
