import Middle.ComposeK.FinalLE
import Middle.ComposeK.Iface5.OpsDeclN
import Middle.InstSpec.Redirect
import EraseProof.Machine.Trav.M.NoLimbsT
import EraseProof.Machine.Iface3.SatSubst
import EraseProof.Machine.Iface4.SideWitness

/-!
# Lean to VeIR for one program, from the front statement

The compiler `compileK4E` is the front, `etaOps` and `tailK4`. The pass `etaOps` needs two properties of
the front's output: `WfLBN`, and `OpsDeclP`, which says that every realised operation is declared
without body.

* `k1_front_of`: the front statement of one program (a predicate `Q` of the output, and the output
  evaluates to the number the Lean program evaluates to) from the conclusion of the erasure statement
  at the program's closure. The predicate `Q` is a parameter.
* `veirNum_of_front`: Lean to VeIR for one program from `WfLBN`, `OpsDeclP` and the simulation of
  its front's output.

Counterpart: CertiRocq's `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.EtaOps (etaOps OpsDeclP etaOps_firstOrder etaOps_wfLB_decl)
open Middle.ComposeK (OpsDeclF compileK4E compileK4E_ok primsB_compileK4E
  lean_veir_correct_statementDCLE veirNum_of_pure tailK4)

namespace Middle.ComposeK.Iface5

open EraseProof.Machine.Iface4

/-! ## The front statement of one program -/

/-- **K1's front statement for one program from the erasure statement's conclusion at its
closure**, with a predicate `Q` of the output in place of `WfLBN`. Counterpart: MetaRocq's `erase_correct`
(`MR E/ErasureFunctionProperties.v:657`). -/
theorem k1_front_of {Q : LProg → Prop} {p : FrontProg} {q : LProg} (hp : FrontHyp p)
    (hS : EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ)
    (hH : EraseProof.Machine.CollectMHyp p.P p.view p.cfg) (hC : CasesShapeOK p.P)
    (hE : ∀ (decls : List ConstantInfo) (pr : Program) (inl : List Kername),
      collectDepsMachine p.view p.cfg p.e = .ok decls →
      erasePureD p.view p.cfg decls p.e = .ok (pr, inl) →
      ∃ lenv tb, pr = .untyped lenv (some tb) ∧
        EraseProof.Machine.ErasesMR p.E p.B p.lps (evalEnvOf p.view p.cfg decls) .nil List.nil
          p.e tb ∧
        EraseProof.Machine.ErasesDepsMR p.E p.B (evalEnvOf p.view p.cfg decls) lenv tb ∧
        LenvClosed lenv ∧ Q (lenv, tb) ∧
        EraseProof.Machine.MachineLenv p.E p.B (evalEnvOf p.view p.cfg decls) lenv)
    (hq : frontM p = .ok q) : Q q ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval q n := by
  unfold frontM at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · cases hq
    obtain ⟨lenv', tb', hpq, her, hdeps, hlc, hwf, hL⟩ := hE decls _ inl hcd hep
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

/-- **K1's front statement with the declared realised operations**: `K1_frontM_statementLE` with
`OpsDeclP` of the output in the conclusion. Reference: `erase_correct`
(`MR E/ErasureFunctionProperties.v:657`). -/
def K1_frontM_statementLED : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → SuccLamOK p.P p.e →
    frontM p = .ok q → WfLBN q ∧ OpsDeclP q ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval q n

theorem K1_frontM_ofLED (hE : erasePureD_erasesMR_statementLED) : K1_frontM_statementLED := by
  intro p q hp hnat hS hH hC hL0 hq
  obtain ⟨⟨hw, hod⟩, hev⟩ := k1_front_of (Q := fun q => WfLBN q ∧ OpsDeclP q) hp hS hH hC
    (fun decls pr inl hcd hep => by
      obtain ⟨lenv, tb, h1, h2, h3, h4, h5, h6, h7⟩ :=
        hE hp.henv hp.hwf hp.hview ⟨hp.hpre, hC⟩ hnat hL0 hp.he hp.hty hcd hep
      exact ⟨lenv, tb, h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩) hq
  exact ⟨hw, hod, hev⟩

/-! ## Lean to VeIR -/

/-- **Lean to VeIR for one program** from `WfLBN`, `OpsDeclP` and the simulation of its front's
output: `etaOps` establishes `WfLB` (`etaOps_wfLB_decl`) and keeps the value
(`etaOps_firstOrder`), then `tailK4` and the emitter. Counterpart: CertiRocq's `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem veirNum_of_front {p : FrontProg} {n₀ l : Nat} {ds : Array (Decl .impure)} {q : VProgN}
    {n : Nat}
    (hF : ∀ L, frontM p = .ok L → WfLBN L ∧ OpsDeclP L ∧ (LeanMN.Eval p n → LBoxN.Eval L n))
    (hc : compileK4E n₀ p = .ok ds) (hq : emitCompileN ds = .ok q) (hl : EmitRes l q)
    (hpo : ParsedOK q) (hv : LeanMN.Eval p n) (rt : LeanRt) : VeirNum rt l ds q n := by
  obtain ⟨L, hL, hds⟩ := compileK4E_ok hc
  obtain ⟨hwn, hod, hev⟩ := hF L hL
  have hwq : WfLB (etaOps L) := etaOps_wfLB_decl hwn hod
  have hevL : LBoxN.Eval (etaOps L) n := etaOps_firstOrder hwn (hev hv)
  obtain ⟨m, hm, hR⟩ := (tailK4 n₀).correct hwq hds hevL
  have e : m = n := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  subst e
  have hwf : WfPure ds := (tailK4 n₀).wf hwq hds
  exact veirNum_of_pure l hm hwf (primsB_compileK4E hc hwf) hq hl hpo rt

/-- **The goal statement without `OpsDeclF`**: `lean_veir_correct_statementDCLE` without the
premise `OpsDeclF p`. -/
def lean_veir_correct_statementDCLED : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → SuccLamOK p.P p.e →
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n

/-- **Lean to VeIR from `K1_frontM_statementLED`.** Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLED (H : K1_frontM_statementLED) : lean_veir_correct_statementDCLED := by
  intro p hF hnat hM hC hS hL n₀ l ds q hc hq hl hpo n hv rt
  exact veirNum_of_front (fun L hL' => (H p L hF hnat hM hC hS hL hL').imp id
    (fun h => h.imp id (fun h' => h' n))) hc hq hl hpo hv rt

/-- **Lean to VeIR without `OpsSatF` and `OpsDeclF`, from the erasure statement `…LED`**.
Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLED_of (hE : erasePureD_erasesMR_statementLED) :
    lean_veir_correct_statementDCLED :=
  lean_veir_correct_DCLED (K1_frontM_ofLED hE)

/-- The statement without `OpsDeclF` implies the statement (a premise added). -/
theorem lean_veir_correct_statementDCLE_of_DCLED (h : lean_veir_correct_statementDCLED) :
    lean_veir_correct_statementDCLE :=
  fun p hF hnat hM hC hS hL _ => h p hF hnat hM hC hS hL

/-! ## Non-vacuity of the side condition -/

end Middle.ComposeK.Iface5
