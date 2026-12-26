import Middle.ComposeK.Iface12.ChainTIV
import EraseProof.Machine.Iface15.FragC
import EraseProof.Machine.Iface2.OpTypes
import EraseProof.Machine.Iface17.HookS

/-!
# The chain at the fragment `QC`: no oracle premise

The premise bundle `NRPremisesTI` (`Iface12/ChainTI.lean`) at the fragment `QC`
(`EraseProof/Machine/Iface15/FragC.lean`: `QW` with the check on `Nat.casesOn` spines). The condition on
`Nat.casesOn` follows from the types of `Nat.beq` and `Nat.sub` (`OpTypes`, a kernel run) and from the
declared type of `Nat.casesOn` (`casesOnTyB`, a check).

* `checksCB`: the checks `checksWUB` at the wider test of recursors and of motives of `Nat.rec`
  (`recFlagAny`), the hook `hookSB` (`EraseProof/Machine/Iface17/HookS.lean`), the check `casesReadB` on the terms of the closure, `casesB`
  on the main term, `casesOnTyB` on the program; `frontChecksCB` at a front source. A constructor
  may have a recursive field before an ordinary one if the block passes `route6SB`, which asks that
  the types of the ordinary fields are in a class of inhabited types. The motive of `Nat.rec` may have any
  Π-type as its body, as in `WellFounded.Nat.fix`. `checksCB_of_flag`, `checksCB_of_simple`: a closure that
  passes the checks at a narrower fragment test passes `checksCB`;
* `travMRStatementFNAt_of_checksC`: the front statement at every program with `OpTypes` whose closures
  pass `checksCB`; `leanVeir_at`: the end-to-end statement at a program of a source with the checks;
* `frontHyp_machineSrc_op_of_check`: `FrontHyp`, `MachineSrc` and `OpTypes` from two kernel runs;
* `leanVeir_of_gen`: the compiler theorem at any generated front program with the checks;
* `leanVeir_of_frontK`: **the compiler theorem at a front source from four kernel evaluations**, the three
  fuels as parameters; `leanVeir_of_front`: the instance at `300`.

Counterpart: MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`); CertiRocq's
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface15

open Middle.ComposeK.Iface9 (TravMRStatementFNAt LeanVeirAt leanVeirAt_of_travAt frontEndB)
open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 Middle.ComposeK.Iface7 Middle.ComposeK.Iface8
  EraseProof.Machine.Iface6 EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface3 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  EraseProof.Machine.Iface7 EraseProof.Machine.Iface8 EraseProof.Machine.Iface9
  EraseProof.Machine.Iface10 EraseProof.Machine.Iface11 Middle.ComposeK.Iface11
  Middle.ComposeK.Iface12 EraseProof.Machine.Iface15

-- `RecFlag` has a default instance and the checks are for every instance.
set_option linter.concreteInstances false

/-- **The checks of a closure without the hook at the recursors**, at any instance of the
parameter `RecFlag` of the fragment: `checksCB` is this at `recFlagAny` with `hookSB`. -/
def checksGB [RecFlag] (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig)
    (e : Lean.Expr) : Bool :=
  checksWUB P decls view cfg e && casesReadB view cfg decls && casesB decls e && casesOnTyB P

/-- **The checks of a closure**: the checks `checksWUB` at the wider test of recursors and of motives
of `Nat.rec` (`recFlagAny`), the hook (`hookSB`), the check of every `Nat.casesOn` spine of
the closure and of the main term, and the declared type of `Nat.casesOn`. -/
def checksCB (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Bool :=
  @checksWUB recFlagAny P decls view cfg e && EraseProof.Machine.Iface17.hookSB view cfg decls &&
    casesReadB view cfg decls && casesB decls e && casesOnTyB P

theorem checksGB_of_CB {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    {e : Lean.Expr} (h : checksCB P decls view cfg e = true) :
    @checksGB recFlagAny P decls view cfg e = true ∧
      EraseProof.Machine.Iface17.hookSB view cfg decls = true := by
  simp only [checksCB, checksGB, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩, h.1.1.1.2⟩

section
variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}

/-- A constant that passes the test at any parameter passes it at `recFlagAny`. -/
theorem constQWB_any {fl : RecFlag} {c : Name} (h : @constQWB fl view cfg decls c = true) :
    @constQWB recFlagAny view cfg decls c = true := by
  unfold constQWB at h ⊢
  split at h
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp_right (.imp_right fun h => ⟨rfl, h.2⟩)
  · exact h
  · exact h
  · exact h

theorem motRecB_any {fl : RecFlag} {m : Lean.Expr} (h : @motRecB fl decls m = true) :
    @motRecB recFlagAny decls m = true := by
  simp only [motRecB, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  exact h.imp_right fun h => ⟨rfl, h.2⟩

/-- **A term that passes the fragment test at any parameter passes the wider test.** -/
theorem fragQWB_any {fl : RecFlag} {e : Lean.Expr} (h : @fragQWB fl view cfg decls e = true) :
    @fragQWB recFlagAny view cfg decls e = true := by
  induction e with
  | bvar | fvar | mvar | sort => exact h
  | const c us => exact constQWB_any h
  | app f a ihf iha =>
    simp only [fragQWB, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨⟨ihf h.1.1, iha h.1.2⟩, h.2.1, h.2.2.1.imp_right motRecB_any, h.2.2.2⟩
  | lam _ t b _ iht ihb =>
    simp only [fragQWB, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE _ t b _ iht ihb =>
    simp only [fragQWB, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE _ t v b _ iht ihv ihb =>
    simp only [fragQWB, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | lit l => cases l <;> exact h
  | mdata _ e ih => exact ih h
  | proj _ _ b ih => exact ih h

theorem mutEnvWB_any {fl : RecFlag} (h : @mutEnvWB fl view cfg decls = true) :
    @mutEnvWB recFlagAny view cfg decls = true := by
  simp only [mutEnvWB, Bool.and_eq_true] at h ⊢
  refine ⟨⟨h.1.1, List.all_eq_true.2 fun ci hci => ?_⟩, List.all_eq_true.2 fun ci hci => ?_⟩
  · have h1 := List.all_eq_true.1 h.1.2 ci hci
    simp only [Bool.or_eq_true] at h1 ⊢
    refine h1.imp id fun h2 => ?_
    split at h2
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h2 ⊢
      exact h2.imp id fun h3 => ⟨⟨h3.1.1, fragQWB_any h3.1.2⟩, h3.2⟩
    · rfl
  · have h1 := List.all_eq_true.1 h.2 ci hci
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
    exact h1.imp id fun h2 =>
      ⟨fragQWB_any h2.1, List.all_eq_true.2 fun x hx => fragQWB_any (List.all_eq_true.1 h2.2 x hx)⟩

/-- **`checksCB` holds of every closure that passes the checks at some parameter of the fragment test**, with
the hook. At `recFlagOrder` these are the checks without the motives over any Π-type
(`Iface14.motForallB`): a program that they accept is still accepted. -/
theorem checksCB_of_flag {fl : RecFlag} {P : List ConstantInfo} {e : Lean.Expr}
    (h : @checksGB fl P decls view cfg e = true)
    (hS : EraseProof.Machine.Iface17.hookSB view cfg decls = true) :
    checksCB P decls view cfg e = true := by
  simp only [checksCB, checksGB, checksWUB, checksWB, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mutEnvWB_any h1, fragQWB_any h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hS⟩, h8⟩, h9⟩, h10⟩

/-- **`checksCB` holds of every closure that passes the checks with the condition `thmOrderedB`**, by which every
theorem of the program follows the declarations that its value mentions. The left side is `checksCB` with that
condition written into `slotsB`: a program that it accepts is still accepted. -/
theorem checksCB_of_ordered {P : List ConstantInfo} {e : Lean.Expr}
    (h : ((@mutEnvWB recFlagAny view cfg decls && @fragQWB recFlagAny view cfg decls e && shadowFactsB decls &&
        phaseB view cfg decls &&
        (axBranchB decls view cfg ``Int.neg && thmOrderedB P && dummyNoneB decls && kdB decls) &&
        declsOKB decls view cfg && EraseProof.Machine.Iface7.decTestB view cfg decls) &&
      EraseProof.Machine.Iface17.hookSB view cfg decls && casesReadB view cfg decls && casesB decls e &&
      casesOnTyB P) = true) : checksCB P decls view cfg e = true := by
  simp only [checksCB, checksWUB, checksWB, slotsB, Bool.and_eq_true] at h ⊢
  tauto

/-- **`checksCB` holds of every closure that passes the checks for recursors in the simple shape only**: the
fragment test at `recFlagSimple` with the hook `hookTB`. -/
theorem checksCB_of_simple {P : List ConstantInfo} {e : Lean.Expr}
    (h : @checksGB recFlagSimple P decls view cfg e = true)
    (hT : EraseProof.Machine.Iface12.hookTB view cfg decls = true) :
    checksCB P decls view cfg e = true :=
  checksCB_of_flag h (EraseProof.Machine.Iface17.hookSB_of_hookTB hT)

end

/-- If `Bool` is not a propositional inductive (`MachineSrc.boolNP`), the level of its block is not zero. -/
theorem boolLevel_of_np {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    (h : ¬ PropInductive E B ``Bool) :
    ∀ ηB : Metalean.Head ζ (.inductive Metalean.Bool.sig), B ``Bool = some (.ind ηB 0) →
      (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level 0)} ≠ .zero := by
  intro ηB hB h0
  refine h ⟨_, ηB, 0, hB, Metalean.Level.ext fun ν => ?_⟩
  have h1 := congrArg (Metalean.Level.eval fun i => i.elim0) h0
  rw [Metalean.Level.eval_inst] at h1
  rw [Metalean.Level.eval_zero] at h1 ⊢
  rw [← h1]
  congr 1
  funext i
  exact i.elim0

/-- **The open step at every program with `OpTypes` whose closures pass `checksGB`**, at any instance of
the fragment's parameter; the hook `HookT` is a premise, which may use the environment of the program.
Counterpart: MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_checksG [RecFlag] (p : FrontProg) (hOp : OpTypes p.E p.B)
    (hT : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      CoreEnvM p.E p.B p.P decls p.view p.cfg →
      EraseProof.Machine.Iface12.HookT p.view p.cfg p.E p.B decls)
    (h : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      checksGB p.P decls p.view p.cfg p.e = true) : TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTI p fun hF hnat hext hMs hC hS decls hcd hrb hsub hinj hbn har hin => by
    have hk := h decls hcd
    simp only [checksGB, checksWUB, checksWB, Bool.and_eq_true] at hk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hkM, hkq⟩, hkS⟩, hkP⟩, hk1⟩, hkD⟩, hkd⟩, hkR⟩, hke⟩, hkT⟩ := hk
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
    refine ⟨QC p.view p.cfg decls, ?_⟩
    exact {
      hM := mutEnvMRA_of_CB (mutEnvMRA_of_WB hinj hF.hpre hkM) hkR
      hQm := hQm_QC
      hQl := hQl_QC
      hQv := hQv_QC
      hQb := hQb_QC
      hQp := hQp_QC
      hsplit := hsplit_QC
      hQfv := hQfv_QC
      hQapp := hQapp_QC
      hQfvapp := fvClC_QC
      hhead := fun e c us ls hq => hhead_QW hG e c us ls hq.1
      hsucc := hsuccQ_QC
      hrecQ := hRecQTI_QC
      htm := hT decls hcd hG
      htypR := hTypRN_QC hG
      hF := fragLAM_QC
      hC := fragCasesNV_QC
      hO := casesOnOK_QC hG hD (natEnvM_of_src hMs) hOp (boolLevel_of_np hMs.boolNP) hkT
      hdd := EraseProof.Machine.Iface7.hdd_of_B hkd
      hq := ⟨hkq, hke⟩
      hchkS := hkS
      hphase := phaseB_sound hkP
      hchk := hk1
      hchkD := hkD
    }

/-- **The open step at every program with `OpTypes` whose closures pass `checksCB`**: no premise on the
oracle. Counterpart: MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_checksC (p : FrontProg) (hOp : OpTypes p.E p.B)
    (h : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      checksCB p.P decls p.view p.cfg p.e = true) : TravMRStatementFNAt p :=
  fun hF => @travMRStatementFNAt_of_checksG recFlagAny p hOp
    (fun decls hcd hG =>
      EraseProof.Machine.Iface17.hookT_of_SB hG hF.hview (checksGB_of_CB (h decls hcd)).2)
    (fun decls hcd => (checksGB_of_CB (h decls hcd)).1) hF

/-- **Lean to VeIR at every program with `OpTypes` whose closures pass `checksCB`**. Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeirAt_of_checksC (p : FrontProg) (hOp : OpTypes p.E p.B)
    (h : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      checksCB p.P decls p.view p.cfg p.e = true) : LeanVeirAt p :=
  leanVeirAt_of_travAt p (travMRStatementFNAt_of_checksC p hOp h)

/-- The checks `checksCB` at a front source. -/
def frontChecksCB (s : FrontSrc) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => checksCB s.P D s.view s.cfg s.e
  | .error _ => false

/-- The checks `checksGB` at a front source. -/
def frontChecksGB [RecFlag] (s : FrontSrc) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => checksGB s.P D s.view s.cfg s.e
  | .error _ => false

/-- **`FrontHyp`, `MachineSrc` and `OpTypes`** at one front program, from two kernel runs over the
environment that `frontGen` generates. Counterpart: none. -/
theorem frontHyp_machineSrc_op_of_check {s : FrontSrc} (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧ EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ ∧ OpTypes p.E p.B := by
  unfold k1EnvCheck at h
  unfold k1EnvRun at ho
  split at h
  · rename_i r hr
    rw [hr] at ho
    obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
    exact ⟨p, hP, hv, hcf, hl, he, hH, machineSrc_of_checks ⟨p, hP, hv, hcf, hl, he, hH⟩ h,
      EraseProof.Machine.Iface2.opTypes_of_B ho⟩
  · cases h

/-- **The compiler theorem at a front program of a source that passes the checks `checksGB`**, the hook a
premise over the environment of the program. Counterpart: CertiRocq's `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeir_atG [RecFlag] {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P)
    (hv : p.view = s.view) (hcf : p.cfg = s.cfg) (he : p.e = s.e) (hF : FrontHyp p)
    (hM : EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B)
    (hT : ∀ D, collectDepsMachine s.view s.cfg s.e = .ok D →
      CoreEnvM p.E p.B p.P D p.view p.cfg →
      EraseProof.Machine.Iface12.HookT p.view p.cfg p.E p.B D)
    (hf : frontEndB s = true) (hc : frontChecksGB s = true) :
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n := by
  simp only [frontEndB, Bool.and_eq_true] at hf
  obtain ⟨⟨g1, g2⟩, g4⟩ := hf
  refine leanVeirAt_of_travAt p (travMRStatementFNAt_of_checksG p hOp
      (fun D hD => hT D (by rw [← hv, ← hcf, ← he]; exact hD)) (fun D hD => ?_)) hF
    (by rw [hcf, hcfg]; rfl)
    (by rw [hcf, hcfg]; rfl) hM (by rw [hP, hv, hcf]; exact collectMHyp_iff.1 g1)
    (by rw [hP]; exact casesShapeOK_of_B g2)
    (satSideFR_of_B (by rw [hv, hcf, he]; exact g4))
  rw [hv, hcf, he] at hD
  unfold frontChecksGB at hc
  rw [hD] at hc
  rw [hP, hv, hcf, he]
  exact hc

/-- **The compiler theorem at a front program of a source that passes the checks**: `leanVeir_of_front`
at a given program. Counterpart: CertiRocq's `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeir_at {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P)
    (hv : p.view = s.view) (hcf : p.cfg = s.cfg) (he : p.e = s.e) (hF : FrontHyp p)
    (hM : EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n := by
  refine @leanVeir_atG recFlagAny s p hcfg hP hv hcf he hF hM hOp (fun D hD hG => ?_) hf ?_
  · unfold frontChecksCB at hc
    rw [hD] at hc
    refine EraseProof.Machine.Iface17.hookT_of_SB hG hF.hview ?_
    rw [hv, hcf]
    exact (checksGB_of_CB hc).2
  · unfold frontChecksCB at hc
    unfold frontChecksGB
    split at hc
    · exact (checksGB_of_CB hc).1
    · cases hc

/-- **The compiler theorem at a generated front program**: `r` is any front program of the source `s` with
`FrontHyp`, whatever generator and fuel gave it; `k'` and `k''` are the fuels of the checks of its
environment. Counterpart: CertiRocq's `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeir_of_gen {s : FrontSrc} (r : FrontOK s) {k' k'' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvB k' r = true) (ho : EraseProof.Machine.Iface2.opTypesR k'' r = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
        compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
  exact ⟨p, hP, hv, hcf, hl, he, hH, leanVeir_at hcfg hP hv hcf he hH
    (machineSrc_of_checks ⟨p, hP, hv, hcf, hl, he, hH⟩ h)
    (EraseProof.Machine.Iface2.opTypes_of_B ho) hf hc⟩

/-- **From Lean to VeIR for a front source that passes four checks**, with the fuels of the checks as
parameters: `k` for the typing of the environment, `tk` for the translation of projections, `k'` for the
checks of the kernel operations.

A front source `s` is a list of declarations with a view, a configuration and a main term. Hypotheses, all
decided by evaluation in the kernel:
* `hcfg`: the configuration is `cfgK` (numbers by machine arithmetic);
* `h`: the declarations translate to an environment of the model of Lean's type theory that type checks, the
  main term has a type in it, and `Nat`, `Bool` and the operations on `Nat` that the kernel computes are
  declared there as in Lean;
* `ho`: `Nat.beq` and `Nat.sub` have their usual types in this environment;
* `hf`: the declarations that machine arithmetic needs are present, every `casesOn` has a type with enough
  arguments, and the operations on `Nat` that the runtime provides are left without a body;
* `hc`: the declarations that the main term uses pass the checks of the correctness proof of erasure.

Conclusion: there is a typed program `p` with the declarations, view, configuration and main term of `s`,
such that the following holds. Suppose the compiler gives the λpure program `ds` and the emitter the VeIR
module `q`, the start memory with heap limit `l` lies below `2 ^ 64`, and the parsed module passes its
validation. If Lean evaluates `p` to the number `n`, then for every runtime `rt` the run of `q` returns a
representation of `n`, or the model of the run fails at every fuel. That `p` has a value is a premise
here, not a conclusion. Counterpart: CertiRocq's `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeir_of_frontK {s : FrontSrc} {k tk k' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck k tk k' s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR k' r) k tk s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
        compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n := by
  unfold k1EnvCheck at h
  unfold k1EnvRun at ho
  split at h
  · rename_i r hr
    rw [hr] at ho
    exact leanVeir_of_gen r hcfg h ho hf hc
  · cases h

/-- **From Lean to VeIR for a front source that passes four checks**: `leanVeir_of_frontK` with all fuels
`300`. Hypotheses: the configuration of `s` is `cfgK`; the environment of `s` type checks and declares `Nat`,
`Bool` and the kernel's operations on `Nat` as in Lean (`k1EnvCheck`); `Nat.beq` and `Nat.sub` have their usual
types (`opTypesR`); the conditions on the declarations hold (`frontEndB`); the declarations that the main
term uses pass the checks of the correctness proof of erasure (`frontChecksCB`).

Conclusion: a typed program `p` with the data of `s` exists, and whenever compiler and emitter succeed on
it, the start memory lies below `2 ^ 64` and the parsed module is validated, then for every number `n` to
which Lean evaluates `p` and every runtime, the VeIR run returns a representation of `n`, or the model of
the run fails at every fuel. Counterpart: CertiRocq's `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeir_of_front {s : FrontSrc} (hcfg : s.cfg = cfgK) (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
        compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n :=
  leanVeir_of_frontK hcfg h ho hf hc

end Middle.ComposeK.Iface15
