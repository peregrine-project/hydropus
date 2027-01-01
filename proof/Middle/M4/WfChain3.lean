import Middle.M4.WfCompose
import Middle.M4.WfCexSpec
import Middle.Uncurry.WfSpecP3b
import Middle.Known.WfSelf3
import Middle.Uncurry.WfSelf3
import Middle.Glob.WfNoInc

/-!
# The λpure passes P1–P5 keep `WfPure`

* `p3CondB ds`: the decidable condition of P3 (fixpoint specialization) on its input: fresh
  specialized names, no refused call in the source and specialized declarations, the self calls of
  the second declaration `g₂` of each table entry bound at its result representation. The
  specialization table may be nonempty.
* `PureChainConds3 ds`: the decidable conditions of the five passes on `ds` and on the intermediate
  programs `d1 ds`, …, `d4 ds`. P5's condition `noIncDs` is not among them, since it follows from
  `WfPure` of P4's output (`Glob.Wf.noIncDs_of_wfPure`). `PureChainPre3` adds `WfPure ds`.
* `pureM4_wf3`: under `PureChainPre3 ds` the output `m4Ds ds` satisfies `WfPure`.
* `purePassC3 : PassI PureN PureN`: the composite pass with this precondition.

Counterpart: CertiRocq composes its passes by its theorem `correct_rel_compose`
(`LambdaANF/toplevel_theorems.v:901`).
-/

open Lean Lean.Compiler.LCNF
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E

namespace Middle.M4

open Middle.Known.Wf Middle.Uncurry.Wf Middle.Dead.Wf Middle.Glob.Wf

/-- **P3's condition** (decidable): the conditions of `Uncurry.WfC.P3_corrected2` besides
`WfPure` and `noStoreDs`. -/
def p3CondB (ds : Array (Decl .impure)) : Bool :=
  Uncurry.WfS.specNamesB ds &&
    ds.toList.all (Uncurry.WfC.selfOKS (PU ds) (Uncurry.stabOfP PB true ds)) &&
    (Uncurry.specDecls (PU ds) (Uncurry.stabOfP PB true ds)).all
      (Uncurry.WfC.selfOKS2 (PU ds) (Uncurry.stabOfP PB true ds)) &&
    Uncurry.WfC.specLoopB ds

theorem P3_of_cond (ds : Array (Decl .impure)) (h : WfPure ds) (hc : p3CondB ds = true)
    (hs : noStoreDs ds = true) : WfPure (Uncurry.uncurryDsP PB true ds) := by
  simp only [p3CondB, Bool.and_eq_true] at hc
  exact Uncurry.WfC.P3_corrected2 ds h hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 hs

/-- The chain conditions with the general P3. -/
def PureChainConds3 (ds : Array (Decl .impure)) : Prop :=
  noSelfCallDs3 ds = true ∧ noStoreDs ds = true ∧
  noBadCallDs3 (d1 ds) = true ∧ noStoreDs (d1 ds) = true ∧
  p3CondB (d2 ds) = true ∧ noStoreDs (d2 ds) = true ∧
  deadOKDs (d3 ds) = true ∧ noStoreDs (d3 ds) = true ∧
  constObjDs (d4 ds) = true ∧ arityGDs (d4 ds) = true ∧ noStoreDs (d4 ds) = true

/-- **The precondition of the composite with the general P3.** -/
def PureChainPre3 (ds : Array (Decl .impure)) : Prop := WfPure ds ∧ PureChainConds3 ds

/-- **P1–P5 keep `WfPure`** under the chain precondition with the general P3. -/
theorem pureM4_wf3 {ds : Array (Decl .impure)} (h : PureChainPre3 ds) :
    WfPure (m4Ds ds) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h13⟩ := h
  have w1 := P1_corrected3 ds h0 h1 h2
  have w2 := P2_corrected3 _ w1 h3 h4
  have w3 := P3_of_cond _ w2 h5 h7
  have w4 := P4_corrected _ w3 h8 h9
  exact P5_corrected _ w4 h10 h11 (noIncDs_of_wfPure w4) h13

/-- **P1–P5 on `PureN`** with the general P3: the precondition is `PureChainPre3`, the
postcondition `WfPure`, and the result is the same number. -/
def purePassC3 : PassI Pipeline.Spec.PureN Pipeline.Spec.PureN where
  Err := Empty
  compile := Pipeline.Spec.pureCompile
  pre := PureChainPre3
  post := Pipeline.Spec.WfPure
  Rel _ n m := m = n
  wf := by
    intro ds ds' hp hq
    cases hq
    exact pureM4_wf3 hp
  correct := by
    intro ds ds' n _ hq hv
    cases hq
    obtain ⟨w, hw, hR⟩ := pureM4.correct (pureM4_check ds) (pureM4_compile ds)
      (show PureNL.Eval ds (.num n) from hv)
    have e := (pureM4_rel hR).num
    subst e
    exact ⟨n, hw, rfl⟩

/-- **The kernel front's pipeline up to λpure with the corrected P1–P5 and the general P3.** -/
def pipelineKC3 (hK : K1_statement) (hM : M_statement) (hB : B_statement) (n₀ : Nat) :
    PassI LeanMN PureN :=
  passCompOn (pipelineKB hK hM hB n₀) purePassC3 PureChainConds3 fun _ h hc => ⟨h, hc⟩

theorem pipelineKC3_compile (hK : K1_statement) (hM : M_statement) (hB : B_statement)
    (n₀ : Nat) (p : FrontProg) : (pipelineKC3 hK hM hB n₀).compile p = compileKD n₀ p := rfl

/-- **Lean to VeIR, kernel front, with the corrected P1–P5 and the general P3**:
`lean_veir_correct_ofC` with the chain conditions `PureChainConds3`. -/
theorem lean_veir_correct_ofC3 (hK : K1_statement) (hM : M_statement) (hB : B_statement)
    (hE : E_statement) (p : FrontProg) (hF : FrontHyp p) (hnat : p.cfg.nat = .machine)
    (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN)
    (hcond : ∀ ds', compileKB n₀ p = .ok ds' → PureChainConds3 ds')
    (hc : compileKD n₀ p = .ok ds) (hq : emitCompileN ds = .ok q) (hl : EmitRes l q)
    (n : Nat) (hv : LeanMN.Eval p n) (rt : LeanRt) :
    VeirNum rt l ds q n := by
  have hpre : (pipelineKC3 hK hM hB n₀).pre p := ⟨⟨hF, hnat⟩, hcond⟩
  obtain ⟨m, hm, hR⟩ := (pipelineKC3 hK hM hB n₀).correct hpre hc hv
  have hwf : WfPure ds := (pipelineKC3 hK hM hB n₀).wf hpre hc
  have e : m = n := by
    obtain ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩ := hR
    exact e₄.trans (e₃.trans (e₂.trans e₁))
  subst e
  have hchk : emitCheckN l ds = true := hE l ds q hwf hq hl
  rcases (emitNR rt l).correct (p := ds) (q := q) (v := .num m) hchk hq hm with
    ⟨r, hr, hER⟩ | hF'
  · obtain ⟨d, rty, hs, rv, h1, h2⟩ := hER
    exact .inl ⟨r, hr, d, rty, hs, rv, h1, by simpa [tv] using h2⟩
  · exact .inr hF'

/-! ## Non-vacuity -/

/-- A program with a nonempty table (`(g₂, 0, h)`) satisfies P3's conditions. -/
theorem p3_dsS : WfPure WfCexSpec.dsS ∧ p3CondB WfCexSpec.dsS = true ∧
    noStoreDs WfCexSpec.dsS = true :=
  ⟨WfCexSpec.dsS_wf, by
    simp only [p3CondB, Uncurry.WfS.specNamesB, NamesSplit.namesP2_eq_D, NamesSplit.namesP2D_eq_E]
    decide +kernel, by decide +kernel⟩

open LcnfProof.PassB (mkDecl letV) in
/-- `g₂ p y := let r := fap g₂ [p, y]; return r`: a self tail call. -/
def g2L : Decl .impure :=
  mkDecl WfCexSpec.g2Name (WfCex.v 40 :: WfCex.v 41 :: List.nil)
    (letV (WfCex.v 42) (.fap WfCexSpec.g2Name #[.fvar (WfCex.v 40), .fvar (WfCex.v 41)])
      (.return (WfCex.v 42)))

/-- `dsS` with a `g₂` that has a self tail call. -/
def dsL : Array (Decl .impure) := #[WfCex.mainG, WfCexSpec.hD, g2L, WfCexSpec.wD]

theorem stabOfP_dsL :
    Uncurry.stabOfP PB true dsL = List.cons (WfCexSpec.g2Name, 0, WfCexSpec.hName) List.nil := by
  decide +kernel

/-- A program with a nonempty table whose `g₂` has a self tail call satisfies P3's conditions;
`P3_of_cond` then gives `WfPure` of its output. -/
theorem p3_dsL : WfPure dsL ∧ p3CondB dsL = true ∧ noStoreDs dsL = true :=
  ⟨(NamesSplit.wfPure_iff_E _).mpr (by decide +kernel), by
    simp only [p3CondB, Uncurry.WfS.specNamesB, NamesSplit.namesP2_eq_D, NamesSplit.namesP2D_eq_E]
    decide +kernel, by decide +kernel⟩

theorem dsL_out_wf : WfPure (Uncurry.uncurryDsP PB true dsL) :=
  P3_of_cond dsL p3_dsL.1 p3_dsL.2.1 p3_dsL.2.2

end Middle.M4
