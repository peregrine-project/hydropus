import Middle.ComposeK.NestFront.SimCases
import Middle.ComposeK.NestFront.Takes
import Middle.ComposeK.NestFront.Targets
import Middle.ComposeK.NestFront.Test
import Middle.ComposeK.NestErase.Check
import Middle.RouteRR.RcB.Pure

/-!
# From a run of a program with nested types to λpure

* `front_at`: the front at the translated program. The environment of the declarations that the front reads (`depsEnv`) satisfies `Tgt`, and a run
  over it gives a run of the λ□ program. This is `k1_front_of` before its step from the environment of the whole program to `depsEnv`.
* `corrDepsB`: the check `corrSrcB` over `depsEnv`.
* `run_of_run`: a run of the source to a number gives the same run of the translated program, by the simulation (`srcEval_corr`).
* `pure_of_box`: `etaOps` and `tailK4` at a λ□ program that passes `boxWfB`.
* `nestPure_of_src`, `nestPure_of_gen`: **a run of the source to a number gives the same number of its λpure program**, by `run_of_run`, the front at the translated
  program (`front_at`), the check of the two λ□ programs (`nestB`) and `pure_of_box`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.LBoxNat (frontCheckS)
open Middle.EtaOps
open Middle.ComposeK Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface15
open Middle.NestErase (NData nestB nest_of_check)

namespace Middle.NestFront

/-! ## The front at the translated program -/

/-- The evaluation environment of the declarations that the front reads. -/
def depsEnv (s : FrontSrc) : EvalEnv := match collectDepsMachine s.view s.cfg s.e with
  | .ok decls => evalEnvOf s.view s.cfg decls
  | .error _ => envOf s

/-- **The front at a program of a source that passes the checks**, over the declarations that it reads. -/
theorem front_at {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P) (hv : p.view = s.view) (hcf : p.cfg = s.cfg) (he : p.e = s.e)
    (hF : FrontHyp p) (hM : MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B) (hf : frontEndB s = true) (hc : frontChecksCB s = true)
    {q : LProg} (hq : frontMDOf s.view s.cfg s.e = .ok q) :
    Tgt false p.E p.B p.P p.lps (depsEnv s) ∧
      ∀ n, SrcEvalMA (depsEnv s) (SrcConv p.E p.B p.lps) s.e (.lit (.natVal n)) → LBoxN.Eval q n := by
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
  have hnat : p.cfg.nat = .machine := by rw [hcf, hcfg]; rfl
  have hext : p.cfg.extern = .preferAxiom := by rw [hcf, hcfg]; rfl
  unfold depsEnv
  rw [← hv, ← hcf, ← he] at hq ⊢
  unfold frontMDOf at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · cases hq
    simp only [hcd]
    obtain ⟨lenv', tb', hpq, her, hdeps, hlc, hL, -, -, -⟩ := H hF hnat hext hM hH hC decls _ inl hcd (hS decls hcd) hep
    cases hpq
    obtain ⟨hsub, hcl, hpcl, hscl, hc', hinj, hbinj, harity, hS'⟩ := collectMSpec'_of hF.henv hF.hview hF.hpre hF.he hH hM hcd
    have H' := MachineEnv.of hS' hL
    have hET := etaTotal_restrict hF.henv hsub hcl hC
    refine ⟨.machine hF.henv hF.hwf hsub H' hS'.boolDecl, fun n hev' => ?_⟩
    obtain ⟨vb, hvb, hevb⟩ := erases_correct_MR hF.henv hF.hwf hsub hinj hbinj harity hlc hS'.boolDecl H' hET hF.he hF.hty her hdeps hev'
    have hvv := Middle.LBoxNat.evalS_idem H'.rgood hevb
    have henc := EraseProof.MachineMR.erasesM_case_lit H'.table H'.natNE H'.add H'.shl n vb hvb
    have := AsmNat.LBEvalD.deterministic henc.toD hvv.toD
    rw [← this] at hevb
    exact hevb
  · cases hq

/-! ## The check of the two programs -/

/-- `corrSrcB` over the declarations that the front reads of the translated program. -/
def corrDepsB (D : CorrData) (k : Nat) (s s' : FrontSrc) : Bool :=
  let T := D.tab (envOf s)
  let σ' := depsEnv s'
  corrB T k s.e s'.e && tabOkB false D (envOf s) σ' && D.heads.all (headOkB false T (envOf s) σ' k)

/-- **A run of the source to a number gives the same number of the translated program.** `SrcEvalMA` replaces a call `f vs` of a recursive function
by the body of `f` at the values `vs`, if an oracle accepts it. For a program without nested types this is `SrcConv`, conversion in the typed
environment. The typed environment has no nested types, so here the oracle is `Takes`: the arguments that the recursion takes apart are
constructors. The conversion holds for the translated program by the check `recsB`. -/
theorem run_of_run {D : CorrData} {k k' : Nat} {s s' : FrontSrc} {p : FrontProg} {ts : Trees} {fs : List Nat}
    (hF : FrontHyp p) (he : p.e = s'.e) (S : Tgt false p.E p.B p.P p.lps (depsEnv s')) (h : corrDepsB D k s s' = true)
    (hR : recsB false S.env S.wf fs k' (D.tab (envOf s)) (depsEnv s') ts = true) {n : Nat}
    (hev : SrcEvalMA (envOf s) (Takes (envOf s).decls ts) s.e (.lit (.natVal n))) :
    SrcEvalMA (depsEnv s') (SrcConv p.E p.B p.lps) s'.e (.lit (.natVal n)) := by
  simp only [corrDepsB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨A, hA⟩ := hF.hty
  have H := tabOK_of h2 h3
  obtain ⟨w, hw, hr⟩ := srcEval_corr H S (fun _ _ h => convAt_of_takes H S hR h) (.ofMA hev) s'.e (.inl ⟨_, A, he ▸ hF.he, hA⟩) (corrB_sound h1)
  rw [hr.lit_inv] at hw
  exact hw.toMA

/-! ## The λ□ program of the source -/

/-- The checks of `WfLBN` and `OpsDeclP`. -/
def boxWfB (q : LProg) : Bool :=
  frontCheckS q && closedn 0 q.2 && G0.wfix q.2 && NaturalModel.LBEvalFuel.bodiesClosedB q.1 && G0.lenvWfixB q.1 && axNoBodyB q.1 && axResOKB q.1 &&
    LcnfProof.PassB.N.inputCheck q.1 q.2 && opsDeclPB q

theorem boxWf_of_B {q : LProg} (h : boxWfB q = true) : WfLBN q ∧ OpsDeclP q := by
  simp only [boxWfB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hf, hc⟩, hw⟩, hb⟩, hwl⟩, hax⟩, hres⟩, hin⟩, ho⟩ := h
  simp only [frontCheckS, Bool.and_eq_true] at hf
  obtain ⟨hi, hr⟩ := hf
  obtain ⟨-, hn⟩ := Middle.LBoxNat.inv0_spec hi
  exact ⟨⟨hc, NaturalModel.LBEvalFuel.bodiesClosed_of_B hb, hw, G0.lenvWfix_of_B hwl, axNoBody_of_B hax, axResOK_of_B hres,
    Middle.LBoxNat.rgoodS_of_B hr, hn, hin⟩, opsDeclP_of_B ho⟩

/-- **From λ□ to λpure**, for a program that passes `boxWfB`, at every choice `b` of the optional λ□ passes. -/
theorem pure_of_box {q : LProg} (h : boxWfB q = true) {n₀ n : Nat} {b : Middle.Red.BoxOpts} {ds : Array (Decl .impure)}
    (hds : (tailK4 n₀ b).compile (etaOps q) = .ok ds) (hv : LBoxN.Eval q n) : PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨hwn, hod⟩ := boxWf_of_B h
  have hwq : WfLB (etaOps q) := etaOps_wfLB_decl hwn hod
  obtain ⟨m, hm, hR⟩ := (tailK4 n₀ b).correct hwq hds (etaOps_firstOrder hwn hv)
  have e : m = n := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  exact ⟨e ▸ hm, (tailK4 n₀ b).wf hwq hds⟩

/-- The check of the λ□ programs of the two sources. -/
def boxesB (N : NData) (k : Nat) (s s' : FrontSrc) : Bool := match boxN s, frontMDOf s'.view s'.cfg s'.e with
  | .ok q, .ok q' => nestB { N with una := false } k q q' && boxWfB q
  | _, _ => false

/-- **From a program with nested types to λpure.** `r` is a typed environment of the translated program `s'` that meets the premises on the kernel's
operations (`MachineSrc`), whatever check gave them; the λ□ program is that of `s`. -/
theorem nestPure_of_src {s s' : FrontSrc} (r : FrontOK s') {k'' k k₁ : Nat} {fs : List Nat} {D : CorrData} {N : NData} {ts : Trees} (hcfg : s'.cfg = cfgK)
    (hM : MachineSrc r.1.E r.1.B r.1.lps r.1.σ) (ho : EraseProof.Machine.Iface2.opTypesR k'' r = true) (hf : frontEndB s' = true)
    (hc : frontChecksCB s' = true) (hD : corrDepsB D k s s' = true) (hN : boxesB N k s s' = true)
    (hR : recsB false r.2.2.2.2.2.2.henv r.2.2.2.2.2.2.hwf fs k₁ (D.tab (envOf s)) (depsEnv s') ts = true)
    {q : LProg} {n₀ : Nat} {b : Middle.Red.BoxOpts} {ds : Array (Decl .impure)} (hq : boxN s = .ok q)
    (hds : (tailK4 n₀ b).compile (etaOps q) = .ok ds) {n : Nat}
    (hev : SrcEvalMA (envOf s) (Takes (envOf s).decls ts) s.e (.lit (.natVal n))) : PureN.Eval ds n ∧ WfPure ds := by
  have hOp := EraseProof.Machine.Iface2.opTypes_of_B ho
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
  unfold boxesB at hN
  rw [hq] at hN
  split at hN
  · rename_i q₀ q' h1 h2
    cases h1
    rw [Bool.and_eq_true] at hN
    obtain ⟨S, hrun⟩ := front_at hcfg hP hv hcf he hH hM hOp hf hc h2
    exact pure_of_box hN.2 hds (nest_of_check hN.1 (hrun n (run_of_run hH he S hD hR hev)))
  · cases hN

/-- `nestPure_of_src` with the check `k1EnvB` of the operations. -/
theorem nestPure_of_gen {s s' : FrontSrc} (r : FrontOK s') {k' k'' k k₁ : Nat} {fs : List Nat} {D : CorrData} {N : NData} {ts : Trees} (hcfg : s'.cfg = cfgK)
    (h : k1EnvB k' r = true) (ho : EraseProof.Machine.Iface2.opTypesR k'' r = true) (hf : frontEndB s' = true) (hc : frontChecksCB s' = true)
    (hD : corrDepsB D k s s' = true) (hN : boxesB N k s s' = true)
    (hR : recsB false r.2.2.2.2.2.2.henv r.2.2.2.2.2.2.hwf fs k₁ (D.tab (envOf s)) (depsEnv s') ts = true)
    {q : LProg} {n₀ : Nat} {b : Middle.Red.BoxOpts} {ds : Array (Decl .impure)} (hq : boxN s = .ok q)
    (hds : (tailK4 n₀ b).compile (etaOps q) = .ok ds) {n : Nat}
    (hev : SrcEvalMA (envOf s) (Takes (envOf s).decls ts) s.e (.lit (.natVal n))) : PureN.Eval ds n ∧ WfPure ds :=
  nestPure_of_src r hcfg (machineSrc_of_checks r h) ho hf hc hD hN hR hq hds hev

end Middle.NestFront
