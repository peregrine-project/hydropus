import Middle.ComposeK.FinalLS
import Middle.ComposeK.EtaOps.Sim
import Middle.ComposeK.EtaOps.Id
import Middle.ComposeK.EtaOps.Decl

/-!
# The compiler from Lean to λpure with the pass `etaOps`

`compileK4E` composes the erasure `frontM`, the pass `etaOps` and the stages of `tailK4` (the λ□
passes, the guard, pass B, the chain guard and the λpure passes). The pass `etaOps` η-expands the
realised operations that are applied to fewer arguments than their arity; the precondition
`WfLB` of `tailK4` excludes such applications.

* `compileK4E_ok`: a successful run gives the output `L` of `frontM`, and a successful run of
  `tailK4` on `etaOps L`.
* `primsB_compileK4E`: if the output satisfies `WfPure`, it also satisfies `primsB`, a check
  on the names it calls and defines (`Middle/EmitWf/Prims.lean`). The emitter's statement
  `E_statement_p` has `primsB` as a hypothesis.

The position of the pass is that of Peregrine's `eta_expand`, after erasure (`EEtaExpand.v`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.EtaOps (etaOps EtaOKP OpsDeclP opsDeclPB etaOps_firstOrder etaOps_wfLB_decl
  etaOKP_of_opsDecl etaOpsPass)

namespace Middle.ComposeK

/-! ## The remaining premise: realised operations declared in the front's output -/

/-- **The front's output declares its realised operations**: every realised operation of the
main term and of the stored bodies is an axiom of the λ□ environment without body (`OpsDeclP`;
with `WfLBN` it gives `EtaOKP`, the condition of `etaOps_opsSat`). Reference: none. -/
def OpsDeclF (p : FrontProg) : Prop := ∀ q, frontM p = .ok q → OpsDeclP q

/-- The check of `OpsDeclF` on a view, a configuration and a main term (`true` when the front
fails). -/
def opsDeclFB (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Bool :=
  match frontMDOf view cfg e with
  | .ok q => opsDeclPB q
  | .error _ => true

theorem opsDeclF_of_B {p : FrontProg} (h : opsDeclFB p.view p.cfg p.e = true) : OpsDeclF p := by
  intro q hq
  rw [frontM_eq] at hq
  unfold opsDeclFB at h
  rw [hq] at h
  exact Middle.EtaOps.opsDeclP_of_B h

/-! ## K1's front statement -/

/-- **K1's front statement without saturated operations, from the erasure statement**: the proof
of `K1_frontM_ofLS` without `OpsSatOK`. Counterpart: `erase_correct`
(`MR E/ErasureFunctionProperties.v:657`). -/
theorem K1_frontM_ofLE (hE : erasePureD_erasesMR_statementLE) : K1_frontM_statementLE := by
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

/-- **K1 as a pass without saturated operations**: the postcondition is `WfLBN` and `OpsDeclP`
of the output (which give the precondition of `etaOpsPass`). -/
def k1PassDLE (H : K1_frontM_statementLE) : PassI LeanMN LBoxN where
  Err := EraseError
  compile := frontM
  pre p := FrontHyp p ∧ p.cfg.nat = .machine ∧ EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ ∧
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ SuccLamOK p.P p.e ∧
    OpsDeclF p
  post q := WfLBN q ∧ OpsDeclP q
  Rel _ n m := m = n
  wf := fun hp hq =>
    ⟨(H _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hq).1,
      hp.2.2.2.2.2.2 _ hq⟩
  correct := fun {p q n} hp hq hv =>
    ⟨n, (H p q hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hq).2 n hv, rfl⟩

/-! ## The composition -/

/-- **The kernel front's pipeline with `etaOps`**: K1, `etaOps`, then `tailK4`. Counterpart:
`correct_rel_compose` (`LambdaANF/toplevel_theorems.v:901`). -/
def pipelineKCLE (H : K1_frontM_statementLE) (n₀ : Nat) : PassI LeanMN PureN :=
  ((k1PassDLE H).comp etaOpsPass (fun _ h => ⟨h.1, etaOKP_of_opsDecl h.1 h.2⟩)).comp (tailK4 n₀)
    (fun _ h => h)

/-- **The compiler with `etaOps`**: the front, `etaOps`, then the stages of `tailK4`. `o` selects the optional λ□ passes;
without it there are none. -/
def compileK4E (n₀ : Nat) (p : FrontProg) (o : Middle.Red.BoxOpts := .off) :=
  compileComp (compileComp frontM etaOpsPass.compile) (tailK4 n₀ o).compile p

/-- The compiler of `pipelineKCLE` is `compileK4E`. -/
theorem pipelineKCLE_compile (H : K1_frontM_statementLE) (n₀ : Nat) (p : FrontProg) :
    (pipelineKCLE H n₀).compile p = compileK4E n₀ p := rfl

theorem compileK4E_ok {n₀ : Nat} {o : Middle.Red.BoxOpts} {p : FrontProg} {ds : Array (Decl .impure)}
    (hc : compileK4E n₀ p o = .ok ds) :
    ∃ L, frontM p = .ok L ∧ (tailK4 n₀ o).compile (etaOps L) = .ok ds := by
  obtain ⟨L', h1, h2⟩ := compileComp_ok.mp hc
  obtain ⟨L, h0, he⟩ := compileComp_ok.mp h1
  cases he
  exact ⟨L, h0, h2⟩

/-- **`primsB` of `tailK4`'s output**, from `WfPure` of it. -/
theorem primsB_tailK4 {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)}
    (hc : (tailK4 n₀ o).compile L = .ok ds) (hw : WfPure ds) : primsB ds = true := by
  obtain ⟨d4, h4, h5⟩ := PassI.comp_compile_ok.mp hc
  obtain ⟨d3, h3, hg⟩ := PassI.comp_compile_ok.mp h4
  obtain ⟨L', -, hb⟩ := PassI.comp_compile_ok.mp h3
  obtain ⟨-, rfl⟩ := chainGuardCompile_ok hg
  obtain ⟨out, ho, rfl⟩ := LcnfProof.PassB.N.WfB.passBCompile_ok hb
  cases h5
  exact LcnfProof.PassB.N.WfB.NT.primsB_m4Ds_passBOut ho hw

theorem primsB_compileK4E {n₀ : Nat} {o : Middle.Red.BoxOpts} {p : FrontProg} {ds : Array (Decl .impure)}
    (hc : compileK4E n₀ p o = .ok ds) (hw : WfPure ds) : primsB ds = true := by
  obtain ⟨L, -, h⟩ := compileK4E_ok hc
  exact primsB_tailK4 h hw

/-- **Correctness of `pipelineKCLE`**. -/
theorem pipelineKCLE_correct (H : K1_frontM_statementLE) (n₀ : Nat)
    {p : FrontProg} {ds : Array (Decl .impure)} {n : Nat} (hp : (pipelineKCLE H n₀).pre p)
    (hc : compileK4E n₀ p = .ok ds) (hv : LeanMN.Eval p n) :
    PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨L, hL, hds⟩ := compileK4E_ok hc
  obtain ⟨hwn, hev⟩ := H p L hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hL
  have hwq : WfLB (etaOps L) := etaOps_wfLB_decl hwn (hp.2.2.2.2.2.2 L hL)
  have hevL : LBoxN.Eval (etaOps L) n := etaOps_firstOrder hwn (hev n hv)
  obtain ⟨m, hm, hR⟩ := (tailK4 n₀).correct hwq hds hevL
  have e : m = n := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  subst e
  exact ⟨hm, (tailK4 n₀).wf hwq hds⟩

/-- **On expanded front output `compileK4E` is `compileK4`**: when the front's output satisfies
`satT` and `satLB` (as `WfLB` asks of the programs `lean_veir_correct_statementDCLS` admits),
`etaOps` is the identity (`etaOps_id`) and the two compilers succeed with the same program. -/
theorem compileK4E_iff_of_sat {n₀ : Nat} {p : FrontProg} {L : LProg} {ds : Array (Decl .impure)}
    (hL : frontM p = .ok L) (ht : LcnfProof.PassB.N.satT L.2 = true)
    (hl : LcnfProof.PassB.N.satLB L.1 = true) : compileK4E n₀ p = .ok ds ↔ compileK4 n₀ p = .ok ds := by
  rw [compileK4_eq]
  constructor
  · intro h
    obtain ⟨L', hL', ht'⟩ := compileK4E_ok h
    rw [hL] at hL'
    cases hL'
    rw [Middle.EtaOps.etaOps_id ht hl] at ht'
    exact ⟨L, hL, ht'⟩
  · rintro ⟨L', hL', ht'⟩
    rw [hL] at hL'
    cases hL'
    refine compileComp_ok.mpr ⟨etaOps L, compileComp_ok.mpr ⟨L, hL, rfl⟩, ?_⟩
    rw [Middle.EtaOps.etaOps_id ht hl]
    exact ht'

/-! ## The end-to-end statement -/

/-- **The goal statement without saturated operations**: `lean_veir_correct_statementDCLS` for
the compiler with `etaOps` (`compileK4E`), without `OpsSatF p`, with `OpsDeclF p` (a decidable
check on the front's output) in its place. -/
def lean_veir_correct_statementDCLE : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → SuccLamOK p.P p.e →
    OpsDeclF p → ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n

/-- **Lean to VeIR with `etaOps`, kernel front, from `K1_frontM_statementLE`.** Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLE (H : K1_frontM_statementLE) : lean_veir_correct_statementDCLE := by
  intro p hF hnat hM hC hS hL hE n₀ l ds q hc hq hl hpo n hv rt
  obtain ⟨hm, hwf⟩ := pipelineKCLE_correct H n₀ (p := p) ⟨hF, hnat, hM, hC, hS, hL, hE⟩ hc hv
  exact veirNum_of_pure l hm hwf (primsB_compileK4E hc hwf) hq hl hpo rt

/-- **Lean to VeIR with `etaOps`, kernel front, from the erasure statement without
`OpsSatOK`**: the open statement is `erasePureD_erasesMR_statementLE`; `etaOps` (its
saturation, its other `WfLB` fields, its simulation), the passes after K1 and the emitter are
proved. Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLE_of (hE : erasePureD_erasesMR_statementLE) :
    lean_veir_correct_statementDCLE :=
  lean_veir_correct_DCLE (K1_frontM_ofLE hE)

/-! ## Non-vacuity of the remaining premise -/

theorem casesOpsDeclB : opsDeclFB casesS.view cfgK eCases = true := by decide +kernel

theorem recOpsDeclB : opsDeclFB recS.view cfgK eRec = true := by decide +kernel

theorem fiveOpsDeclB : opsDeclFB allS.view cfgK eFive = true := by decide +kernel

theorem bigOpsDeclB : opsDeclFB allS.view cfgK eBig = true := by decide +kernel

end Middle.ComposeK
