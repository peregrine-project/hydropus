import Middle.ComposeK.NonVacuityD
import Pipeline.Spec.StatementsL
import EraseProof.Machine.Iface3.T9Cex

/-!
# Lean to VeIR from the erasure statement with λ successor alternatives

The kernel front is composed from an erasure statement that has the premise `SuccLamOK`: every
`Nat.casesOn` spine of the program has a λ successor alternative. Without that premise the
statement is false at a `Nat.casesOn` whose successor alternative is `Nat.succ`.

* `K1_frontM_ofL`: the front statement from the erasure statement;
* `pipelineKCL`, `lean_veir_correct_DCL`: the chain and the end-to-end theorem;
* `lean_veir_correct_DCL_of`: Lean to VeIR from the erasure statement;
* non-vacuity: at `5` and `2 ^ 62 + 1` every hypothesis before the emitter holds together with
  `SuccLamOK` (`five_k1_instanceL`, `big_k1_instanceL`); the check of `SuccLamOK` holds at a
  `Nat.casesOn` program and a structural recursion (`casesSuccLamB`, `recSuccLamB`) and fails at
  the counterexample (`t9SuccLamB`).

Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV

namespace Middle.ComposeK

/-! ## K1's front statement -/

/-- **K1's front statement with λ successor alternatives, from the corrected erasure
statement**: the premise `SuccLamOK` is passed to the erasure statement.
Counterpart: `erase_correct` (`MR E/ErasureFunctionProperties.v:657`). -/
theorem K1_frontM_ofL (hE : erasePureD_erasesMR_statementL) : K1_frontM_statementL := by
  intro p q hp hnat hS hH hC hL0 hq
  unfold frontM at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · cases hq
    obtain ⟨lenv', tb', hpq, her, hdeps, hlc, hwf, hL⟩ :=
      hE hp.henv hp.hwf hp.hview ⟨hp.hpre, hC⟩ hnat hL0 hp.he hp.hty hcd hep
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

theorem k1L_m4_side (H : K1_frontM_statementL) (n₀ : Nat) :
    ∀ q, (k1PassDL H).post q → (Middle.Unrec.boxPass n₀).pre q :=
  fun _ h => h

/-- **The kernel front's pipeline from the kernel front pass** (precondition with `CasesShapeOK` and
`SuccLamOK`). Counterpart: `correct_rel_compose` (`LambdaANF/toplevel_theorems.v:901`). -/
def pipelineKCL (H : K1_frontM_statementL) (n₀ : Nat) : PassI LeanMN PureN :=
  ((((((k1PassDL H).comp (Middle.Unrec.boxPass n₀) (k1L_m4_side H n₀)).comp
    LcnfProof.PassB.N.WfB.guardPass (m4_guard_side n₀)).comp passBPass3S guard_passB_side).comp
    chainGuard passB_chainGuard_side).comp purePassC3 chainGuard_pure_side)

/-- The compiler of `pipelineKCL` is the composed compiler. -/
theorem pipelineKCL_compile (H : K1_frontM_statementL) (n₀ : Nat) (p : FrontProg) :
    (pipelineKCL H n₀).compile p = compileK4 n₀ p := rfl

/-- **Correctness of `pipelineKCL`**. -/
theorem pipelineKCL_correct (H : K1_frontM_statementL) (n₀ : Nat)
    {p : FrontProg} {ds : Array (Decl .impure)} {n : Nat} (hp : (pipelineKCL H n₀).pre p)
    (hc : (pipelineKCL H n₀).compile p = .ok ds) (hv : LeanMN.Eval p n) :
    PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨m, hm, hR⟩ := (pipelineKCL H n₀).correct hp hc hv
  have hwf : WfPure ds := (pipelineKCL H n₀).wf hp hc
  have e : m = n := by
    obtain ⟨_, u₅, -, ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩, e₆⟩ := hR
    exact e₆.trans (e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁))))
  subst e
  exact ⟨hm, hwf⟩

/-! ## The end-to-end statement -/

/-- **The goal statement with λ successor alternatives**: `lean_veir_correct_statementDC` with
`SuccLamOK p.P p.e` added to the precondition. -/
def lean_veir_correct_statementDCL : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → SuccLamOK p.P p.e →
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4 n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n

/-- The statement without `SuccLamOK` implies the one with it. -/
theorem lean_veir_correct_statementDCL_of_DC (h : lean_veir_correct_statementDC) :
    lean_veir_correct_statementDCL :=
  fun p hF hnat hM hC hS _ => h p hF hnat hM hC hS

/-- **Lean to VeIR, kernel front, from the front statement with the premise `SuccLamOK`.** Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCL (H : K1_frontM_statementL) : lean_veir_correct_statementDCL := by
  intro p hF hnat hM hC hS hL n₀ l ds q hc hq hl hpo n hv rt
  obtain ⟨hm, hwf⟩ := pipelineKCL_correct H n₀ (p := p) ⟨hF, hnat, hM, hC, hS, hL⟩ hc hv
  exact veirNum_of_pure l hm hwf (primsB_compileK4 hc hwf) hq hl hpo rt

/-- **Lean to VeIR, kernel front, from the corrected erasure statement**: the one hypothesis
beyond those of the end-to-end statement is the erasure statement with the premise `SuccLamOK`.
Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCL_of (hE : erasePureD_erasesMR_statementL) :
    lean_veir_correct_statementDCL :=
  lean_veir_correct_DCL (K1_frontM_ofL hE)

/-! ## Non-vacuity -/

theorem casesSuccLamB : succLamOKB casesS.P eCases = true := by decide +kernel

theorem recSuccLamB : succLamOKB recS.P eRec = true := by decide +kernel

theorem fiveSuccLamB : succLamOKB allS.P eFive = true := by decide +kernel

theorem bigSuccLamB : succLamOKB allS.P eBig = true := by decide +kernel

/-- The counterexample of the pinned erasure statement fails `SuccLamOK`'s check. -/
theorem t9SuccLamB :
    succLamOKB EraseProof.Machine.Iface3.t9S.P EraseProof.Machine.Iface3.eT9 = false := by
  decide +kernel

/-- **`instK_of` with `SuccLamOK`**: the hypotheses at a program with K1's precondition, its
`casesOn` shape and its λ successor alternatives. -/
theorem instKL_of {Ps : List ConstantInfo} {view : EnvView} {e : Lean.Expr} {k : Nat}
    (hp : ∃ p : FrontProg, p.P = Ps ∧ p.view = view ∧ p.cfg = cfgK ∧ p.e = e ∧ K1Pre p)
    (hs : casesShapeB Ps = true) (hsl : succLamOKB Ps e = true)
    (he : e = .lit (.natVal k)) (hw : wfRunB (frontMDOf view cfgK e) = true)
    (hr : runKB 3 view cfgK e = true) (hev : frontEvalS 1000 view cfgK e = some (enc k)) :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)),
      FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
      CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ SuccLamOK p.P p.e ∧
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
  refine ⟨p, q, ds, hFH, hnat, hMS, hCH, hP ▸ casesShapeOK_of_B hs, hSL, hcK,
    (leanMN_eval_lit hpk m).mpr rfl, ⟨hF, hwq, fun n hn => ?_⟩, hwf, hm⟩
  rw [(leanMN_eval_lit hpk n).mp hn]
  exact hevL

/-- **`5`, end to end up to the emitter, with `SuccLamOK`.** -/
theorem five_k1_instanceL :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)),
      FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
      CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ SuccLamOK p.P p.e ∧
      compileK4 3 p = .ok ds ∧ LeanMN.Eval p (5 : Nat) ∧
      (frontM p = .ok L ∧ WfLB L ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval L n) ∧
      WfPure ds ∧ PureN.Eval ds (5 : Nat) :=
  instKL_of (k1PreP_allLit 5) allShapeB fiveSuccLamB rfl fiveWfDB fiveRunB fiveEvalS

/-- **`2 ^ 62 + 1`, end to end up to the emitter, with `SuccLamOK`.** -/
theorem big_k1_instanceL :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)),
      FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
      CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ SuccLamOK p.P p.e ∧
      compileK4 3 p = .ok ds ∧ LeanMN.Eval p (2 ^ 62 + 1 : Nat) ∧
      (frontM p = .ok L ∧ WfLB L ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval L n) ∧
      WfPure ds ∧ PureN.Eval ds (2 ^ 62 + 1 : Nat) :=
  instKL_of (k1PreP_allLit (2 ^ 62 + 1)) allShapeB bigSuccLamB rfl bigWfDB bigRunB bigEvalS

end Middle.ComposeK
