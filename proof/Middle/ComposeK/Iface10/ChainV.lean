import Middle.ComposeK.Iface10.ChainU
import Middle.ComposeK.Iface9.EndBle
import EraseProof.Machine.Iface10.FragR

/-!
# The premise bundle as checks at the fragment `QR`

The bundle `NRPremisesU` (`Iface10/ChainU.lean`) at the fragment `QR`
(`EraseProof/Machine/Iface10/FragR.lean`: the fragment with the recursors in the simple shape):

* `hM` (`MutEnvMRA`) from `KernameInj`, `FrontHyp`'s `PreDefsOK` and a Boolean check on the mutual environment;
* the closure conditions of the fragment hold at `QR` on every closure (the condition on recursor
  heads by `recSimpleB_sound`), and `hhead` follows from `CoreEnvM`;
* `hq` is the check `fragQRB view cfg decls e`; `checksVB` collects it with the other checks.

`NRPremisesV` (2 fields: `hdd` and the check `checksVB`), `travMRStatementFNAt_of_premisesV`;
`checksVUB` (with `decOpsB` for `hdd`), `travMRStatementFNAt_of_checksV`,
`leanVeirAt_of_checksV`: the end-to-end statement at every program whose closures pass
`checksVUB`. `checksTB` implies `checksVB` on every closure (`checksVB_of_checksTB`).

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`); `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface10

open Middle.ComposeK.Iface9 (TravMRStatementFNAt LeanVeirAt leanVeirAt_of_travAt)

open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 Middle.ComposeK.Iface7 Middle.ComposeK.Iface8
  EraseProof.Machine.Iface6 EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface3 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  EraseProof.Machine.Iface7 EraseProof.Machine.Iface8 EraseProof.Machine.Iface9
  EraseProof.Machine.Iface10

/-- The checks of `NRPremisesV`: `MutEnvMRA` at `QR`, the main term in the fragment, the closure
facts against shadowing, `PhaseIDecl`, the program slots and `FrameM.DeclsOK`. -/
def checksVB (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Bool :=
  mutEnvRB view cfg decls && fragQRB view cfg decls e && shadowFactsB decls && phaseB view cfg decls &&
    slotsB P decls view cfg && declsOKB decls view cfg

/-- **The premise bundle as checks at `QR`**: `NRPremisesU` at the fragment `QR view cfg decls`,
with every field but `hdd` derived or checked (`checksVB`): 2 fields, 1 proposition and 1 check. Counterpart: the
hypotheses of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
structure NRPremisesV (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig)
    (e : Lean.Expr) : Prop where
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hchkV : checksVB P decls view cfg e = true

/-- **The front statement at a program from `NRPremisesV`** (`travMRStatementFNAt_of_premisesU` at
`QR view cfg decls`).
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesV (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        NRPremisesV p.P decls p.view p.cfg p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesU p fun hF hnat hext hMs hC hS decls hcd hrb hsub hinj hbn har hin => by
    have h := H hF hnat hext hMs hC hS decls hcd hrb hsub hinj hbn har hin
    have hk := h.hchkV
    simp only [checksVB, Bool.and_eq_true] at hk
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
    refine ⟨QR p.view p.cfg decls, ?_⟩
    exact {
      hM := mutEnvMRA_of_RB hinj hF.hpre hkM
      hQm := hQm_QR
      hQl := hQl_QR
      hQv := hQv_QR
      hQb := hQb_QR
      hQp := hQp_QR
      hsplit := hsplit_QR
      hQfv := hQfv_QR
      hQapp := hQapp_QR
      hQfvapp := hQfvapp_QR
      hhead := hhead_QR hG
      hsucc := hsucc_QR
      hrecQ := hRecQR_QR
      htypR := hTypRN_QR
      hF := fragLAM_QR
      hC := fragCasesNM_QR
      hO := casesNatOracleM_QR
      hdd := h.hdd
      hq := hkq
      hchkS := hkS
      hphase := phaseB_sound hkP
      hchk := hk1
      hchkD := hkD
    }

/-- The checks of the bundle `NRPremisesV` and of `hdd` (`decOpsB`) at a closure. -/
def checksVUB (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Bool :=
  checksVB P decls view cfg e && !EraseProof.Machine.Iface7.decOpsB decls

/-- **The open step at every program whose closures pass the check at `QR`** (`NRPremisesV` from
`checksVUB`). Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_checksV (p : FrontProg)
    (h : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      checksVUB p.P decls p.view p.cfg p.e = true) : TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesV p fun _ _ _ _ _ _ decls hcd _ _ _ _ _ _ => by
    have hk := h decls hcd
    simp only [checksVUB, Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact ⟨fun hd => absurd hd (EraseProof.Machine.Iface7.not_decOpIn_of_B hk.2), hk.1⟩

/-- **Lean to VeIR at every program whose closures pass the check at `QR`**. Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeirAt_of_checksV (p : FrontProg)
    (h : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      checksVUB p.P decls p.view p.cfg p.e = true) : LeanVeirAt p :=
  leanVeirAt_of_travAt p (travMRStatementFNAt_of_checksV p h)

/-- The checks at `QF` imply those at `QR` (`QF` is contained in `QR`). Counterpart: none. -/
theorem checksVB_of_checksTB {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    {e : Lean.Expr} (h : Middle.ComposeK.Iface9.checksTB P decls view cfg e = true) :
    checksVB P decls view cfg e = true := by
  simp only [Middle.ComposeK.Iface9.checksTB, checksVB, mutEnvAB, mutEnvRB, readQAB, readQRB,
    preReadAB, preReadRB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨h1, fun ci hci => ?_⟩, fun ci hci => ?_⟩, fragQRB_of_fragQB h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  · rcases h2 ci hci with h | h
    · exact .inl h
    · right
      split at h
      · rename_i p hp
        rw [hp]
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
        rcases h with h | ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
        · exact .inl h
        · exact .inr ⟨⟨⟨ha, hb⟩, fragQRB_of_fragQB hc⟩, hd⟩
      · rename_i hp
        rw [hp]
  · rcases h3 ci hci with h | ⟨ha, hb⟩
    · exact .inl h
    · exact .inr ⟨fragQRB_of_fragQB ha, fun x hx => fragQRB_of_fragQB (hb x hx)⟩

end Middle.ComposeK.Iface10
