import Middle.ComposeK.Iface9.ChainS
import EraseProof.Machine.Iface9.MutEnvQ
import EraseProof.Machine.Iface9.PhaseCheck

/-!
# The premise bundle as checks

`NRPremisesT`: the premise bundle at the fragment `QF decls` (`EraseProof/Machine/Iface9/FragQ.lean`),
where every field but `hdd` is derived or a decidable check:

* `hM` (`MutEnvMRA`) from `KernameInj`, `FrontHyp`'s `PreDefsOK` and a decidable check on mutual blocks;
* the closure conditions of the fragment (`hQm` … `hO`) hold at `QF` on every closure
  (`hQm_QF` … `casesNatOracleM_QF`), `hhead` from `CoreEnvM` (`hhead_QF`);
* `hq` is the check `fragQB decls e`;
* `hphase` is the check `phaseB` (`phaseB_sound`);
* `hchkS`, `hchk`, `hchkD` are decidable checks of the closure.

The checks are one field `hchkT` (`checksTB`). `travMRStatementFN_of_premisesT`: the front statement
from `NRPremisesT` at every program; `lean_veir_correct_DCLEAN_of_premisesT`: the end-to-end
statement from it.

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`); `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface9

open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 Middle.ComposeK.Iface7 Middle.ComposeK.Iface8
  EraseProof.Machine.Iface6 EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface3 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  EraseProof.Machine.Iface7 EraseProof.Machine.Iface8 EraseProof.Machine.Iface9

/-- The checks of `NRPremisesT`: `MutEnvMRA` at `QF`, the main term in the fragment, the closure
facts against shadowing, `PhaseIDecl`, the program slots and `FrameM.DeclsOK`. -/
def checksTB (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Bool :=
  mutEnvAB view cfg decls && fragQB decls e && shadowFactsB decls && phaseB view cfg decls &&
    slotsB P decls view cfg && declsOKB decls view cfg

/-- **The premise bundle as checks** at the fragment `QF decls`, with every field
but `hdd` derived or checked (`checksTB`): 2 fields, 1 proposition and 1 check. Counterpart: the
hypotheses of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
structure NRPremisesT (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig)
    (e : Lean.Expr) : Prop where
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hchkT : checksTB P decls view cfg e = true

/-- **The traversal statement at a program from `NRPremisesT`** (every field of the bundle over a
fragment is derived at `QF decls`).
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesT (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        NRPremisesT p.P decls p.view p.cfg p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesS p fun hF hnat hext hMs hC hS decls hcd hrb hsub hinj hbn har hin => by
    have h := H hF hnat hext hMs hC hS decls hcd hrb hsub hinj hbn har hin
    have hk := h.hchkT
    simp only [checksTB, Bool.and_eq_true] at hk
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
    refine ⟨QF decls, ?_⟩
    exact {
      hM := mutEnvMRA_of_B hinj hF.hpre hkM
      hQm := hQm_QF
      hQl := hQl_QF
      hQv := hQv_QF
      hQb := hQb_QF
      hQp := hQp_QF
      hsplit := hsplit_QF
      hQfv := hQfv_QF
      hQapp := hQapp_QF
      hQfvapp := hQfvapp_QF
      hhead := hhead_QF hG
      hsucc := hsucc_QF
      hrecQ := hrecQ_QF
      htypR := htypR_QF
      hF := fragLAM_QF
      hC := fragCasesNM_QF
      hO := casesNatOracleM_QF
      hdd := h.hdd
      hq := hkq
      hchkS := hkS
      hphase := phaseB_sound hkP
      hchk := hk1
      hchkD := hkD
    }

/-- **The traversal statement from `NRPremisesT` at every program** (`travMRStatementFNAt_of_premisesT`).
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFN_of_premisesT
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        NRPremisesT p.P decls p.view p.cfg p.e) :
    TravMRStatementFN :=
  travMRStatementFN_of_at fun p => travMRStatementFNAt_of_premisesT p (H p)

/-- **Lean to VeIR from `NRPremisesT`** (the end-to-end statement from the open step, with
`travMRStatementFN_of_premisesT`). Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_of_premisesT
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        NRPremisesT p.P decls p.view p.cfg p.e) :
    lean_veir_correct_statementDCLEAN :=
  lean_veir_correct_DCLEAN_of_travFN (travMRStatementFN_of_premisesT H)

end Middle.ComposeK.Iface9
