import Middle.ComposeK.Iface12.ChainTI
import Middle.ComposeK.Iface11.ChainWV

/-!
# The chain with the wider recursor heads as checks, and a satisfied instance

The bundle at the fragment `QW` as checks, over the chain `NRPremisesTI` (`ChainTI.lean`):
`NRPremisesTIV` has the check `hookTB` (every recursor of the closure passes `recSimpleB`, so the
hook `HookT` holds, `hookT_of_B`).

* `travMRStatementFNAt_of_premisesTIV`, `travMRStatementFNAt_of_checksTI`,
  `leanVeirAt_of_checksTI`: the end-to-end statement at every program whose closures pass
  the checks `checksWUB` and `hookTB`, under the oracle member at `QW`.
* `hookT_and` (kernel evaluation): the closure of the program `andS` (recursors `OfNat.rec`,
  `Bool.rec`) passes `hookTB`; `lean_veir_andTI`: **the chain `NRPremisesTI` has a satisfied
  instance**, the end-to-end statement at that program with every premise discharged.

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`); `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface12

open Middle.ComposeK.Iface9 (TravMRStatementFNAt LeanVeirAt leanVeirAt_of_travAt frontEndB)
open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 Middle.ComposeK.Iface7 Middle.ComposeK.Iface8
  EraseProof.Machine.Iface6 EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface3 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  EraseProof.Machine.Iface7 EraseProof.Machine.Iface8 EraseProof.Machine.Iface9
  EraseProof.Machine.Iface10 EraseProof.Machine.Iface11 Middle.ComposeK.Iface11

/-- **The bundle with the wider recursor heads as checks at `QW`**: the checks at `QW` and
the check `hookTB` of the hook. Counterpart: the hypotheses of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
structure NRPremisesTIV {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Prop where
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hO : CasesNatOracleMW E B cfg decls (QW view cfg decls)
  hchkW : checksWB P decls view cfg e = true
  hH : EraseProof.Machine.Iface12.hookTB view cfg decls = true

/-- **The front statement at a program from `NRPremisesTIV`**, over `NRPremisesTI`. Counterpart: `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesTIV (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        NRPremisesTIV p.E p.B p.P decls p.view p.cfg p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTI p fun hF hnat hext hMs hC hS decls hcd hrb hsub hinj hbn har hin => by
    have h := H hF hnat hext hMs hC hS decls hcd hrb hsub hinj hbn har hin
    have hk := h.hchkW
    simp only [checksWB, Bool.and_eq_true] at hk
    obtain ⟨⟨⟨⟨⟨hkM, hkq⟩, hkS⟩, hkP⟩, hk1⟩, hkD⟩ := hk
    obtain ⟨-, hdeps, -⟩ := collectDepsMachine_spec hF.henv hF.hview hF.hpre hF.he hC hMs hcd
    have hbd : BoolDecl (evalEnvOf p.view p.cfg decls) :=
      boolDecl_of_sub hsub (fun n hn => hin n (by simp only [List.mem_cons, List.not_mem_nil] at hn ⊢; tauto))
        hMs.boolDecl
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (hin ``Bool (by simp))
    obtain ⟨iv, rfl⟩ := boolInd_of_boolDecl hbd ci hci
    have hirr := irr_of_collect hcd (findDecl_eq_some hci).1
    have hD := declsOK_of_B hkD
    have hG : CoreEnvM p.E p.B p.P decls p.view p.cfg :=
      ⟨hF.henv, hF.hwf, hsub, hdeps, hbn, phaseB_sound hkP, fun _ _ => hirr, har, hD.idx⟩
    refine ⟨QW p.view p.cfg decls, ?_⟩
    exact {
      hM := mutEnvMRA_of_WB hinj hF.hpre hkM
      hQm := hQm_QW
      hQl := hQl_QW
      hQv := hQv_QW
      hQb := hQb_QW
      hQp := hQp_QW
      hsplit := hsplit_QW
      hQfv := hQfv_QW
      hQapp := hQapp_QW
      hQfvapp := hQfvapp_QW.toC
      hhead := hhead_QW hG
      hsucc := hsuccQ_QW
      hrecQ := EraseProof.Machine.Iface12.hRecQTI_of_hRecQR hRecQR_QW
      htm := EraseProof.Machine.Iface12.hookT_of_B h.hH
      htypR := hTypRN_QW hG
      hF := fragLAM_QW
      hC := fragCasesNV_QW
      hO := .of_W hQfvapp_QW h.hO
      hdd := h.hdd
      hq := hkq
      hchkS := hkS
      hphase := phaseB_sound hkP
      hchk := hk1
      hchkD := hkD
    }

/-- **The open step at every program whose closures pass the checks and `hookTB`**, under
the oracle member at `QW`. Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_checksTI (p : FrontProg)
    (hO : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      CasesNatOracleMW p.E p.B p.cfg decls (QW p.view p.cfg decls))
    (h : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      checksWUB p.P decls p.view p.cfg p.e = true)
    (hH : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      EraseProof.Machine.Iface12.hookTB p.view p.cfg decls = true) : TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIV p fun _ _ _ _ _ _ decls hcd _ _ _ _ _ _ => by
    have hk := h decls hcd
    simp only [checksWUB, Bool.and_eq_true] at hk
    exact ⟨EraseProof.Machine.Iface7.hdd_of_B hk.2, hO decls hcd, hk.1,
      hH decls hcd⟩

/-- **Lean to VeIR at every program whose closures pass `checksWUB` and `hookTB`**, under
the oracle member at `QW`, through the chain with the wider recursor heads. Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeirAt_of_checksTI (p : FrontProg)
    (hO : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      CasesNatOracleMW p.E p.B p.cfg decls (QW p.view p.cfg decls))
    (h : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      checksWUB p.P decls p.view p.cfg p.e = true)
    (hH : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      EraseProof.Machine.Iface12.hookTB p.view p.cfg decls = true) : LeanVeirAt p :=
  leanVeirAt_of_travAt p (travMRStatementFNAt_of_checksTI p hO h hH)

/-- **The closure of the program `andS` passes `hookTB`**: its recursors `OfNat.rec` and `Bool.rec` are
in `RecSimple` (kernel evaluation). Counterpart: none. -/
theorem hookT_and :
    (match collectDepsMachine Middle.ComposeK.Iface10.andS.view Middle.ComposeK.Iface10.andS.cfg
        Middle.ComposeK.Iface10.andS.e with
      | .ok D => EraseProof.Machine.Iface12.hookTB Middle.ComposeK.Iface10.andS.view
          Middle.ComposeK.Iface10.andS.cfg D
      | .error _ => false) = true := by
  decide +kernel

/-- **Lean to VeIR at the program `andS` through the chain with the wider recursor
heads**, every premise discharged (through `leanVeirAt_of_checksTI`;
the hook by `hookT_and`): the chain `NRPremisesTI` has a satisfied instance. Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one program. -/
theorem lean_veir_andTI :
    ∃ p : FrontProg, p.P = Middle.ComposeK.Iface10.andS.P ∧
      p.view = Middle.ComposeK.Iface10.andS.view ∧ p.cfg = Middle.ComposeK.Iface10.andS.cfg ∧
      p.lps = [] ∧ p.e = Middle.ComposeK.Iface10.andS.e ∧ FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
        compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n := by
  obtain ⟨p, hP, hv, hc, hl, he, hF, hM⟩ := Middle.ComposeK.Iface10.frontHyp_machineSrc_and
  have hk := Middle.ComposeK.Iface10.frontEnd_and
  simp only [frontEndB, Bool.and_eq_true] at hk
  obtain ⟨⟨h1, h2⟩, h4⟩ := hk
  refine ⟨p, hP, hv, hc, hl, he, hF, ?_⟩
  have hD : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      collectDepsMachine Middle.ComposeK.Iface10.andS.view Middle.ComposeK.Iface10.andS.cfg
        Middle.ComposeK.Iface10.andS.e = .ok decls := fun decls hcd => by
    rw [← hv, ← hc, ← he]; exact hcd
  have hat := leanVeirAt_of_checksTI p
    (fun decls hcd => by
      have h := noCasesOn_and
      rw [hD decls hcd] at h
      simp only [Option.isNone_iff_eq_none] at h
      exact casesNatOracleMW_QW_of_none h)
    (fun decls hcd => by
      have h := frontChecksW_and
      unfold frontChecksWB at h
      rw [hD decls hcd] at h
      rw [hP, hv, hc, he]
      exact h)
    (fun decls hcd => by
      have h := hookT_and
      rw [hD decls hcd] at h
      rw [hv, hc]
      exact h)
  exact hat hF (by rw [hc]; rfl) (by rw [hc]; rfl) hM
    (by rw [hP, hv, hc]; exact collectMHyp_iff.1 h1) (by rw [hP]; exact casesShapeOK_of_B h2)
    (satSideFR_of_B (by rw [hv, hc, he]; exact h4))

end Middle.ComposeK.Iface12
