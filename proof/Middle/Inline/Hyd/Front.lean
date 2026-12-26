import Middle.Inline.Hyd.Route
import Middle.Typed.Full
import Middle.HeadlineL.LcnfTotalE

/-!
# From Lean to VeIR with the checked inliner and with jumps

For every choice of the options `r : Route`, so also for the default `{}`:

* **`leanVeirHyd_of_front`**: the kernel front, in the form of `leanVeirMR_of_front`; `leanVeirHyd_text`: for the text that
  the driver writes with its default options.
* **`typedVeirHyd_of_front`**: the kernel front with typing as the premise (`typed_front_full`): no premise of evaluation.
* **`lcnfVeirHyd_of_checks`**, `lcnfVeirHyd_text`: the LCNF front, with the static checks of `lean_veir_lcnf_totalX`; the
  number is `n % 2 ^ 63`, or the LCNF program overflows.
-/

open Lean Lean.Compiler.LCNF EraseProof
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.Inline.Hyd

open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.RouteRR.RcB (leanPure_of_frontK leanPure_of_gen gen_of_front leanPure_at)
open Middle.RouteRR.RcR (BudgetR)

/-! ## The kernel front -/

section
open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK Middle.ComposeK.Iface9 Middle.ComposeK.Iface15

/-- **The compiler theorem of the route with options, at a generated environment**: `r₀` is any front program of the source
`s` with `FrontHyp`, whatever generator and fuel gave it; `k'` and `k''` are the fuels of the two checks of its environment. -/
theorem leanVeirHyd_of_gen {s : FrontSrc} (r₀ : FrontOK s) {k' k'' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvB k' r₀ = true) (ho : EraseProof.Machine.Iface2.opTypesR k'' r₀ = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (r : Route) (n₀ : Nat) (ds : Array (Decl .impure)) (q : VBuilt),
        compileK4E n₀ p = .ok ds → r.gate ds = true → r.emit ds = some q → FewFuncs q → BudgetR (r.ds ds) →
        ∀ n, LeanMN.Eval p n → r.Correct ds q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH, H⟩ := leanPure_of_gen r₀ hcfg h ho hf hc
  exact ⟨p, hP, hv, hcf, hl, he, hH, fun r n₀ ds q hcp hk hq hfew hcost n hev =>
    r.correct (H n₀ ds hcp n hev).1 (H n₀ ds hcp n hev).2.wcheck hk hq hfew hcost⟩

/-- **The compiler theorem of the route with options**: from the four kernel evaluations of `leanVeir_of_front` at a
front source, for all options `r`, every compilation to a λpure program whose optimised form passes the gate, every
successful run of the emitter and of `buildModule`, and every linked side, VeIR's run of the built module returns the
value of the Lean program and frees every heap object that it allocated, or the model fails at every fuel and level. -/
theorem leanVeirHyd_of_front {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (r : Route) (n₀ : Nat) (ds : Array (Decl .impure)) (q : VBuilt),
        compileK4E n₀ p = .ok ds → r.gate ds = true → r.emit ds = some q → FewFuncs q → BudgetR (r.ds ds) →
        ∀ n, LeanMN.Eval p n → r.Correct ds q n :=
  have ⟨r, _, h, ho⟩ := gen_of_front h ho
  leanVeirHyd_of_gen r hcfg h ho hf hc

/-- **The theorem of the driver at its default options, at a generated environment.** -/
theorem leanVeirHyd_text_of_gen {s : FrontSrc} (r : FrontOK s) {k' k'' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvB k' r = true) (ho : EraseProof.Machine.Iface2.opTypesR k'' r = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ : Nat) (ds : Array (Decl .impure)) (txt : String),
        compileK4E n₀ p = .ok ds → Route.text {} ds = .ok txt → BudgetR (Route.ds {} ds) →
        ∀ n, LeanMN.Eval p n → ∃ q : VBuilt, txt = q.C.module.print ∧ Route.Correct {} ds q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH, H⟩ := leanPure_of_gen r hcfg h ho hf hc
  exact ⟨p, hP, hv, hcf, hl, he, hH, fun n₀ ds txt hcp ht hcost n hev =>
    Route.text_correct (H n₀ ds hcp n hev).1 (H n₀ ds hcp n hev).2.wcheck ht hcost⟩

/-- **The theorem of the driver at its default options**: a text that `Route.text {}` writes is the text of a built
module whose run returns the value of the Lean program and frees its memory, or the model fails. The gate and the
success of the emitter are not premises; the bound on the counts of the run is. -/
theorem leanVeirHyd_text {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ : Nat) (ds : Array (Decl .impure)) (txt : String),
        compileK4E n₀ p = .ok ds → Route.text {} ds = .ok txt → BudgetR (Route.ds {} ds) →
        ∀ n, LeanMN.Eval p n → ∃ q : VBuilt, txt = q.C.module.print ∧ Route.Correct {} ds q n :=
  have ⟨r, _, h, ho⟩ := gen_of_front h ho
  leanVeirHyd_text_of_gen r hcfg h ho hf hc

end

/-! ## The kernel front, with typing as the premise -/

section
open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Middle.ComposeK.Iface15 Middle.ComposeK.Iface9 Middle.ComposeK.Iface5
open EraseProof.Machine.Iface15 (natM)
open Metalean (Defeq)
open Middle.Typed

universe w

/-- **The λ□ program of the front is well formed** at a program that passes the checks: the first half of
`frontEval_at`. -/
theorem frontWf_at {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P)
    (hv : p.view = s.view) (hcf : p.cfg = s.cfg) (he : p.e = s.e) (hF : FrontHyp p)
    (hM : MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B) (hf : frontEndB s = true)
    (hc : frontChecksCB s = true) {q : LProg} (hq : frontM p = .ok q) : WfLBN q ∧ Middle.EtaOps.OpsDeclP q := by
  simp only [frontEndB, Bool.and_eq_true] at hf
  obtain ⟨⟨g1, g2⟩, g4⟩ := hf
  have hS : SatSideFR p := satSideFR_of_B (by rw [hv, hcf, he]; exact g4)
  have hC : CasesShapeOK p.P := by rw [hP]; exact casesShapeOK_of_B g2
  have hH : CollectMHyp p.P p.view p.cfg := by rw [hP, hv, hcf]; exact collectMHyp_iff.1 g1
  have H : TravMRStatementFNAt p := travMRStatementFNAt_of_checksC p hOp fun D hD => by
    rw [hv, hcf, he] at hD
    unfold frontChecksCB at hc
    rw [hD] at hc
    rw [hP, hv, hcf, he]
    exact hc
  refine (k1_front_of (Q := fun q => WfLBN q ∧ Middle.EtaOps.OpsDeclP q) hF hM hH hC
    (fun decls pr inl hcd hep => ?_) hq).1
  obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres, hnl⟩ :=
    H hF (by rw [hcf, hcfg]; rfl) (by rw [hcf, hcfg]; rfl) hM hH hC
      decls pr inl hcd (hS decls hcd) hep
  have hw := wfLBN_of_entriesMR_noLimbs (realisedAxV_of_B (hS decls hcd)) hF.he her hcl
    hen hres hml.rgood hnl
  exact ⟨lenv, tb, rfl, her, hdeps, hcl, ⟨hw, opsDeclP_of_entriesMR hw.axNoBody hdeps hen⟩, hml⟩

/-- **`typed_front_full_of_gen` for the route with options**: `typedVeirHyd_of_front` at a generated environment `r₀` that
passes the checks, whatever generator and fuel gave it. -/
theorem typedVeirHyd_of_gen (fb : Bool) {s : FrontSrc} (r₀ : FrontOK s) {k' k'' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvB k' r₀ = true) (ho : EraseProof.Machine.Iface2.opTypesR k'' r₀ = true) (hr : bindsB r₀.1.B = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) (ht : fragFrontB fb s = true) :
    ∃ (p : FrontProg) (hl : p.lps = List.nil) (ηs : Heads p.ζ),
      p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ FrontHyp p ∧
      (Defeq p.E .nil p.t p.t (natM ηs.N) → ∃ n, Outcome.{w} fb p hl ηs n ∧
        ∀ (r : Route) (n₀ : Nat) (ds : Array (Decl .impure)) (q : VBuilt),
          compileK4E n₀ p = .ok ds → r.gate ds = true → r.emit ds = some q → FewFuncs q → BudgetR (r.ds ds) →
          r.Correct ds q n) := by
  obtain ⟨p, hl, ηs, hP, hv, hcf, he, hF, -, -, -, H⟩ := typed_front_full_of_gen.{w} fb r₀ hcfg h ho hr hf hc ht
  refine ⟨p, hl, ηs, hP, hv, hcf, he, hF, fun hT => ?_⟩
  obtain ⟨n, hn⟩ := H hT
  refine ⟨n, hn, fun r n₀ ds q hcp hk hq hfew hcost => ?_⟩
  obtain ⟨p', hP', hv', hcf', he', hF', hM', hOp'⟩ : ∃ p' : FrontProg, p'.P = s.P ∧ p'.view = s.view ∧
      p'.cfg = s.cfg ∧ p'.e = s.e ∧ FrontHyp p' ∧ MachineSrc p'.E p'.B p'.lps p'.σ ∧ OpTypes p'.E p'.B :=
    ⟨r₀.1, r₀.2.1, r₀.2.2.1, r₀.2.2.2.1, r₀.2.2.2.2.2.1, r₀.2.2.2.2.2.2, machineSrc_of_checks r₀ h,
      EraseProof.Machine.Iface2.opTypes_of_B ho⟩
  obtain ⟨hm, hw⟩ := Middle.RouteRR.Rc0.pure_of_front (fun L hL => by
    obtain ⟨h1, h2⟩ := frontWf_at hcfg hP' hv' hcf' he' hF' hM' hOp' hf hc (q := L)
      (by rw [frontM_eq] at hL ⊢; rw [hv', hcf', he', ← hv, ← hcf, ← he]; exact hL)
    exact ⟨h1, h2, fun _ => (hn.front L hL n).2 rfl⟩) hcp ((hn.source n).2 rfl)
  exact r.correct hm hw.wcheck hk hq hfew hcost

/-- **`typed_front_full` for the route with options**: a front source that passes the checks, in the fragment `CTyped`. If
its Metalean term has the type `Nat`, there is a number `n` that is the only value of the Lean program (`Outcome`), and
the built module returns it, for all options. -/
theorem typedVeirHyd_of_front (fb : Bool) {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hr : k1EnvRun (fun r => bindsB r.1.B) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) (ht : fragFrontB fb s = true) :
    ∃ (p : FrontProg) (hl : p.lps = List.nil) (ηs : Heads p.ζ),
      p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ FrontHyp p ∧
      (Defeq p.E .nil p.t p.t (natM ηs.N) → ∃ n, Outcome.{w} fb p hl ηs n ∧
        ∀ (r : Route) (n₀ : Nat) (ds : Array (Decl .impure)) (q : VBuilt),
          compileK4E n₀ p = .ok ds → r.gate ds = true → r.emit ds = some q → FewFuncs q → BudgetR (r.ds ds) →
          r.Correct ds q n) := by
  obtain ⟨r, hg, h, ho⟩ := gen_of_front h ho
  unfold k1EnvRun at hr
  rw [hg] at hr
  exact typedVeirHyd_of_gen.{w} fb r hcfg h ho hr hf hc ht

end

/-! ## The LCNF front -/

section
open Erasure AsmNat Metalean
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open LcnfProof.PassB.N (LBEvalS RNatS)
open Middle.AllProg Middle.LcnfSim Middle.HeadlineL
open Middle.FrontProg.Closed
open NaturalModel.AdeqUni.Eval (IsNatVal natDeclB)

/-- **Pass B and the λpure passes on a λ□ program with the number `v`**: `M4.tail_m4` without the emitter. -/
theorem pure_of_lbox {lenv : GlobalDeclarations} {tb : LBTerm} {out : LcnfProof.PassB.PassBOut} {v : Nat}
    (hk : LcnfProof.PassB.N.natChecks lenv tb = true) (hout : LcnfProof.PassB.N.passBOut lenv tb = .ok out)
    (hv : LBEvalS RNatS defaultFlags lenv tb (enc v)) : PureN.Eval (m4Ds out.decls) v := by
  have hds : passBN.compile (lenv, tb) = .ok out.decls := by
    show (LcnfProof.PassB.N.passBOut lenv tb).map (·.decls) = _
    rw [hout]; rfl
  have hc1 : passBM4.compile (lenv, tb) = .ok (m4Ds out.decls) :=
    Pass.comp_compile_ok.mpr ⟨out.decls, hds, pureM4_compile _⟩
  have hk1 : passBM4.check (lenv, tb) = true := Pass.comp_check_of hds hk (pureM4_check _)
  obtain ⟨w, hw, q₁, u, hq₁, ⟨-, hnum⟩, hU⟩ := passBM4.correct hk1 hc1 hv
  have e₁ : q₁ = out.decls := by rw [hds] at hq₁; cases hq₁; rfl
  subst e₁
  have hu := hnum v rfl
  subst hu
  have hw' := (pureM4_rel hU).num
  subst hw'
  exact hw

/-- **The runs and the checks of the LCNF route up to pass B**: those of `routeAllLXT`, without the emitter. -/
structure LcnfRun (chk : GlobalDeclarations → LBTerm → LcnfProg → Bool) (x : AllInL) where
  a : AdeqOK x.s
  lenvE : GlobalDeclarations
  tb : LBTerm
  F : Name → Option ConstantInfo
  lenv : GlobalDeclarations
  main : LBTerm
  pq' : GlobalDeclarations × LBTerm
  out : LcnfProof.PassB.PassBOut
  erased : Pipeline.frontCompile a.1.front = .ok (lenvE, tb)
  checked : lcnfCheckT x.p.toProg = true
  compiled : lcnfCompile x.p.toProg = .ok (F, lenv, main)
  bridge : bridgeChk (F, lenv, main) = true
  passes : M4.m4Prog x.kM (lenv, main) = some pq'
  frontOK : LBoxNat.frontCheckS (lenv, main) = true
  natOK : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true
  passB : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out
  related : chk lenvE tb x.p.toProg = true

/-- A successful run of the present LCNF route gives the runs and checks up to pass B. -/
def LcnfRun.ofRoute {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool} {lbl : String} {x : AllInL}
    {o : AllOutL x} (h : routeAllLXT chk lbl x = .ok o) : LcnfRun chk x :=
  have F := routeAllLXT_facts h
  { o with
    erased := F.2.2.1, checked := F.2.2.2.1, compiled := F.2.2.2.2.1, bridge := F.2.2.2.2.2.1,
    passes := F.2.2.2.2.2.2.1, frontOK := F.2.2.2.2.2.2.2.1, natOK := F.2.2.2.2.2.2.2.2.1,
    passB := F.2.2.2.2.2.2.2.2.2.1, related := F.2.2.2.2.2.2.2.2.2.2.2.2 }

/-- The λpure program of the LCNF route. -/
def LcnfRun.ds {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool} {x : AllInL} (o : LcnfRun chk x) :
    Array (Decl .impure) := m4Ds o.out.decls

/-- **From the LCNF front to λpure**: `lean_veir_lcnf_totalX` without the emitter. -/
theorem LcnfRun.pure {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool} (hs : RunSound chk) {x : AllInL}
    (o : LcnfRun chk x) (hN : natDeclB x.s.P = true) :
    ∀ v n, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv o.a.1.E o.a.1.B List.nil) x.s.e v → IsNatVal v n →
      PureN.Eval o.ds (n % 2 ^ 63) ∨ Overflow63N x.p.toProg := by
  intro v n hev hv
  obtain ⟨hP, hvw, hcf, hee, H⟩ := o.a.2
  obtain ⟨-, inl, -, hrun⟩ := Pipeline.eraseEntry_of_frontCompile o.erased
  have hFE : FragE o.a.1 := ⟨Pipeline.frontCheck_of_frontCompile o.erased, by rw [hP]; exact hN⟩
  have hev' : SrcEval (evalEnvOf o.a.1.view o.a.1.cfg o.a.1.P) (SrcConv o.a.1.E o.a.1.B List.nil)
      o.a.1.e v := by
    rw [hP, hvw, hcf, hee]
    exact hev
  obtain ⟨hlb, -⟩ := erasedAdequacyE_fragE.{0} o.a.1 hFE H.henv H.hwf H.hview H.hpre H.he H.hB
    H.hty _ _ inl hrun v n hev' hv
  rcases soundT_of_runSound hs o.checked o.related hlb with ⟨k, hk', hr⟩ | hov
  · obtain ⟨_, hdp⟩ := LBoxNat.m4Prog_dp o.passes
    exact .inl (pure_of_lbox o.natOK o.passB (LBoxNat.m4Prog_evalS o.passes (LBoxNat.m5Check_of_front o.frontOK hdp)
      (LcnfProof.AllProg.lcnf_front_typedS (p := fuelAt x.p.toProg k) hk' o.compiled o.bridge hr)))
  · exact .inr hov

/-- **The LCNF front to counted code, with options**: for a run `o` of the LCNF route up to pass B, for every source
value `v` of the main term that is the number `n`, and for all options `r`: if the λpure program passes `wcheck` and its
optimised form the gate, then the built module returns `n % 2 ^ 63` and frees every heap object that it allocated, or the
model fails; or the LCNF program overflows the 63-bit representation. -/
theorem lcnfVeirHyd_of_checks {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool} (hs : RunSound chk) {x : AllInL}
    (o : LcnfRun chk x) (hN : natDeclB x.s.P = true) (hw : wcheck o.ds = true) :
    ∀ v n, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv o.a.1.E o.a.1.B List.nil) x.s.e v → IsNatVal v n →
      (∀ (r : Route) (q : VBuilt), r.gate o.ds = true → r.emit o.ds = some q → FewFuncs q → BudgetR (r.ds o.ds) →
        r.Correct o.ds q (n % 2 ^ 63)) ∨ Overflow63N x.p.toProg := by
  intro v n hev hv
  rcases o.pure hs hN v n hev hv with hm | hov
  · exact .inl fun r q hk hq hl hcost => r.correct hm hw hk hq hl hcost
  · exact .inr hov

/-- **The LCNF front and the text of the driver at its default options.** -/
theorem lcnfVeirHyd_text {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool} (hs : RunSound chk) {x : AllInL}
    (o : LcnfRun chk x) (hN : natDeclB x.s.P = true) (hw : wcheck o.ds = true) {txt : String}
    (ht : Route.text {} o.ds = .ok txt) (hcost : BudgetR (Route.ds {} o.ds)) :
    ∀ v n, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv o.a.1.E o.a.1.B List.nil) x.s.e v → IsNatVal v n →
      (∃ q : VBuilt, txt = q.C.module.print ∧ Route.Correct {} o.ds q (n % 2 ^ 63)) ∨ Overflow63N x.p.toProg := by
  intro v n hev hv
  rcases o.pure hs hN v n hev hv with hm | hov
  · exact .inl (Route.text_correct hm hw ht hcost)
  · exact .inr hov

end

end Middle.Inline.Hyd
