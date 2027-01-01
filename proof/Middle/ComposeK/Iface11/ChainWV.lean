import Middle.ComposeK.Iface11.ChainW
import Middle.ComposeK.Iface10.EndAnd
import Middle.ComposeK.Iface10.FrontAnd
import EraseProof.Machine.Iface11.FragWEnv
import EraseProof.Machine.NV.EnvCases

/-!
# The checks of a closure at the fragment `QW`

The fragment `QW` (`EraseProof/Machine/Iface11/FragW.lean`) is `QR` with `Nat.succ` and
`Nat.casesOn`. Two Boolean checks of a program's closure at `QW` are defined here:

* `checksWB`: `mutEnvWB` (from which `mutEnvMRA_of_WB` gives `MutEnvMRA`), the main term in the
  fragment, and the checks on shadowed names, on phases, on three facts of the closure (`slotsB`) and on
  the declarations;
* `checksWUB`: `checksWB` and the check `decTestB` on operations with `Decidable` results.

They do not cover the premise on `Nat.casesOn` that the front statement also needs
(`Iface15/ChainC.lean`).

Counterpart: MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`); CertiRocq's
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface11

open Middle.ComposeK.Iface9 (TravMRStatementFNAt LeanVeirAt leanVeirAt_of_travAt frontEndB)
open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 Middle.ComposeK.Iface7 Middle.ComposeK.Iface8
  EraseProof.Machine.Iface6 EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface3 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  EraseProof.Machine.Iface7 EraseProof.Machine.Iface8 EraseProof.Machine.Iface9
  EraseProof.Machine.Iface10 EraseProof.Machine.Iface11

-- `RecFlag` has a default instance and the checks are for every instance.
set_option linter.concreteInstances false

/-- The checks of a closure at `QW`: `MutEnvMRA` at `QW`, the main term in the fragment, the facts on
shadowed names (`shadowFactsB`), `PhaseIDecl`, the three facts of `slotsB` and
`FrameM.DeclsOK`. -/
def checksWB [RecFlag] (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig)
    (e : Lean.Expr) : Bool :=
  mutEnvWB view cfg decls && fragQWB view cfg decls e && shadowFactsB decls && phaseB view cfg decls &&
    slotsB P decls view cfg && declsOKB decls view cfg

/-- **The restated bundle as checks at `QW`**: `NRPremisesW` at the fragment `QW view cfg decls`
with every field but `hdd` and the oracle member derived or checked (`checksWB`). Counterpart: the
hypotheses of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
structure NRPremisesWV {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Prop where
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hO : CasesNatOracleMW E B cfg decls (QW view cfg decls)
  hchkW : checksWB P decls view cfg e = true

/-- **`TravMRStatementFN` at a program from `NRPremisesWV`** (`travMRStatementFNAt_of_premisesW`
at `QW view cfg decls`; `travMRStatementFNAt_of_premisesV`). Counterpart:
`erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesWV (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        NRPremisesWV p.E p.B p.P decls p.view p.cfg p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesW p fun hF hnat hext hMs hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      hQfvapp := hQfvapp_QW
      hhead := hhead_QW hG
      hsucc := hsuccQ_QW
      hrecQ := hRecQR_QW
      htypR := hTypRN_QW hG
      hF := fragLAM_QW
      hC := fragCasesNV_QW
      hO := h.hO
      hdd := h.hdd
      hq := hkq
      hchkS := hkS
      hphase := phaseB_sound hkP
      hchk := hk1
      hchkD := hkD
    }

/-- The checks `checksWB` and `decTestB` (no operation with `Decidable` results, or `Decidable` declared
as in Lean) at a closure. -/
def checksWUB [RecFlag] (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig)
    (e : Lean.Expr) : Bool :=
  checksWB P decls view cfg e && EraseProof.Machine.Iface7.decTestB view cfg decls

/-- **The open step at every program whose closures pass the check at `QW`**, under the oracle
member at `QW`. Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_checksW (p : FrontProg)
    (hO : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      CasesNatOracleMW p.E p.B p.cfg decls (QW p.view p.cfg decls))
    (h : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      checksWUB p.P decls p.view p.cfg p.e = true) : TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWV p fun _ _ _ _ _ _ decls hcd _ _ _ _ _ _ => by
    have hk := h decls hcd
    simp only [checksWUB, Bool.and_eq_true] at hk
    exact ⟨EraseProof.Machine.Iface7.hdd_of_B hk.2, hO decls hcd, hk.1⟩

/-- **Lean to VeIR at every program whose closures pass the check at `QW`**, under the oracle
member at `QW`. Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeirAt_of_checksW (p : FrontProg)
    (hO : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      CasesNatOracleMW p.E p.B p.cfg decls (QW p.view p.cfg decls))
    (h : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      checksWUB p.P decls p.view p.cfg p.e = true) : LeanVeirAt p :=
  leanVeirAt_of_travAt p (travMRStatementFNAt_of_checksW p hO h)

/-! ## The oracle member without `Nat.casesOn`; the checks -/

/-- **The oracle member at `QW` on a closure without `Nat.casesOn`**: no spine of the fragment
has that head (`constQWB_of_getAppFn`). Counterpart: none. -/
theorem casesNatOracleMW_QW_of_none {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (h : findDecl decls ``Nat.casesOn = none) : CasesNatOracleMW E B cfg decls (QW view cfg decls) := by
  refine ⟨fun _ x _ us as hq => ?_⟩
  have hc := constQWB_of_getAppFn hq (Pipeline.Spec.getAppFn_mkAppN_const' _ us as)
  simp [constQWB, h] at hc

/-- A term of `QR` is not the constant `Nat.rec`. -/
theorem natRecConstB_of_fragQRB {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {e : Lean.Expr} (h : fragQRB view cfg decls e = true) : natRecConstB decls e = false := by
  cases e with
  | const c us =>
    by_cases hc : c = ``Nat.rec
    · subst hc
      simp only [fragQRB, constQRB] at h
      simp only [natRecConstB]
      split at h
      · rw [recSimpleB_natRec] at h; cases h
      · cases h
      · rename_i hr _ heq
        split
        · rename_i rv hrv; exact (hr rv (Option.some.inj (heq.symm.trans hrv))).elim
        · simp
      · cases h
    · simp [natRecConstB, hc]
  | _ => rfl

/-- A term of `QR` is not λs over the constant `Nat.rec`. -/
theorem natRecTailB_of_fragQRB {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {e : Lean.Expr} (h : fragQRB view cfg decls e = true) : natRecTailB decls e = false := by
  induction e with
  | lam _ t b _ _ ih =>
    simp only [fragQRB, Bool.and_eq_true] at h
    exact ih h.2
  | const c us => exact natRecConstB_of_fragQRB h
  | _ => rfl

/-- `QR` is contained in `QW`. -/
theorem fragQWB_of_fragQRB {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} :
    ∀ {e : Lean.Expr}, fragQRB view cfg decls e = true → fragQWB view cfg decls e = true
  | .bvar _, h => h
  | .fvar _, h => h
  | .mvar _, h => h
  | .sort _, h => h
  | .const c _, h => by
    unfold fragQRB constQRB at h
    unfold fragQWB constQWB
    split at h <;> rename_i hc <;> simp only [hc] <;>
      first | exact h | exact Bool.or_eq_true_iff.2 (.inl h) | cases h |
      (simp only [Bool.and_eq_true, decide_eq_true_eq] at h; simpa using Or.inr h.2)
  | .app f a, h => by
    simp only [fragQRB, Bool.and_eq_true] at h
    have hf := h.1
    simp only [fragQWB, Bool.and_eq_true, fragQWB_of_fragQRB h.1, fragQWB_of_fragQRB h.2,
      true_and, Bool.or_eq_true, Bool.not_eq_true', natRecConstB_of_fragQRB h.1,
      natRecTailB_of_fragQRB h.2, true_or, and_true]
    left
    unfold natCases3B
    split
    · rename_i c _ _ _ _
      rename_i us _ _ _
      have hc := constQRB_of_getAppFn (c := c) (us := us) hf (by simp [Lean.Expr.getAppFn])
      cases hcn : (c == ``Nat.casesOn)
      · rfl
      · exact (constQRB_ne hc (.inr (.inl (beq_iff_eq.1 hcn)))).elim
    · rfl
  | .lam _ t b _, h => by
    simp only [fragQRB, Bool.and_eq_true] at h
    simp only [fragQWB, Bool.and_eq_true]
    exact ⟨fragQWB_of_fragQRB h.1, fragQWB_of_fragQRB h.2⟩
  | .forallE _ t b _, h => by
    simp only [fragQRB, Bool.and_eq_true] at h
    simp only [fragQWB, Bool.and_eq_true]
    exact ⟨fragQWB_of_fragQRB h.1, fragQWB_of_fragQRB h.2⟩
  | .letE .., h => by simp [fragQRB] at h
  | .lit (.natVal _), h => h
  | .lit (.strVal _), h => h
  | .mdata _ e, h => fragQWB_of_fragQRB (e := e) h
  | .proj _ _ b, h => fragQWB_of_fragQRB (e := b) h

/-! ## K1-NV's program of `k1nvCases 3` -/

/-- The check `checksWUB` at a front source. -/
def frontChecksWB (s : FrontSrc) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => checksWUB s.P D s.view s.cfg s.e
  | .error _ => false

set_option maxHeartbeats 0 in
/-- **The checks at `QW` hold on the closure of `k1nvCases 3`** (kernel evaluation), where
`not_nrPremisesU_cases` shows that no fragment satisfies the old bundle. Counterpart:
none. -/
theorem frontChecksW_cases : frontChecksWB casesS = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- **`CollectMHyp`, `CasesShapeOK` and `SatSideFR` on `casesS`** (kernel
evaluation). Counterpart: none. -/
theorem frontEnd_cases : frontEndB casesS = true := by decide +kernel

/-- **Lean to VeIR at K1-NV's program of `k1nvCases 3` under the oracle member only**: a front
program with `FrontHyp` (K1-NV's environment run `casesEnvB`) at which every compilation to VeIR
computes the number the Lean program evaluates to, given the oracle member at `QW` on its
closures; every other premise is discharged (`frontChecksW_cases`, `frontEnd_cases`).
Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one
program. -/
theorem lean_veir_cases_of_oracle :
    ∃ p : FrontProg, p.P = casesS.P ∧ p.view = casesS.view ∧ p.cfg = casesS.cfg ∧ p.lps = [] ∧
      p.e = casesS.e ∧ FrontHyp p ∧
      ((∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
          CasesNatOracleMW p.E p.B p.cfg decls (QW p.view p.cfg decls)) →
        ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
          compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
          ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n) := by
  obtain ⟨p, hP, hv, hc, hl, he, hF, hM⟩ := frontHyp_machineSrc_of_check casesEnvB
  have hk := frontEnd_cases
  simp only [frontEndB, Bool.and_eq_true] at hk
  obtain ⟨⟨h1, h2⟩, h4⟩ := hk
  refine ⟨p, hP, hv, hc, hl, he, hF, fun hO => ?_⟩
  have hat := leanVeirAt_of_checksW p hO fun decls hcd => by
    have hD : collectDepsMachine casesS.view casesS.cfg casesS.e = .ok decls := by
      rw [← hv, ← hc, ← he]; exact hcd
    have h := frontChecksW_cases
    unfold frontChecksWB at h
    rw [hD] at h
    rw [hP, hv, hc, he]
    exact h
  exact hat hF (by rw [hc]; rfl) (by rw [hc]; rfl) hM
    (by rw [hP, hv, hc]; exact collectMHyp_iff.1 h1) (by rw [hP]; exact casesShapeOK_of_B h2)
    (satSideFR_of_B (by rw [hv, hc, he]; exact h4))

/-! ## A satisfied instance of the restated chain -/

set_option maxHeartbeats 0 in
/-- **The checks at `QW` hold on the closure of `k1nvBRoot 2`** (`andS`; kernel evaluation).
Counterpart: none. -/
theorem frontChecksW_and : frontChecksWB Middle.ComposeK.Iface10.andS = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- **The closure of `k1nvBRoot 2` has no `Nat.casesOn`** (kernel evaluation). Counterpart:
none. -/
theorem noCasesOn_and :
    (match collectDepsMachine Middle.ComposeK.Iface10.andS.view Middle.ComposeK.Iface10.andS.cfg
        Middle.ComposeK.Iface10.andS.e with
      | .ok D => (findDecl D ``Nat.casesOn).isNone
      | .error _ => false) = true := by
  decide +kernel

/-- **Lean to VeIR at the program of `k1nvBRoot 2` through the restated chain**, every premise
discharged (`lean_veir_andN` through `leanVeirAt_of_checksW`; the oracle member by
`casesNatOracleMW_QW_of_none`): the restated chain `NRPremisesW` has a satisfied instance.
Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one
program. -/
theorem lean_veir_andW :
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
  have hat := leanVeirAt_of_checksW p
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
  exact hat hF (by rw [hc]; rfl) (by rw [hc]; rfl) hM
    (by rw [hP, hv, hc]; exact collectMHyp_iff.1 h1) (by rw [hP]; exact casesShapeOK_of_B h2)
    (satSideFR_of_B (by rw [hv, hc, he]; exact h4))

end Middle.ComposeK.Iface11
