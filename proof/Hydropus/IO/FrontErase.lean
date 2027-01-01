import Hydropus.IO.FrontOpt
import Hydropus.IO.Check
import Middle.Inline.Hyd.PrepText

/-!
# From Lean to λpure, for observations: erasure

The erasure of `main x` is the erasure of `main` applied to that of `x` (`ErasesMR.app`), and a number erases to its value (`ErasesMR.litVal`). So the
theorem on erasure, `erases_correct_MR`, holds for an observation over the λ□ environment of `main` alone: `front_box`.

**The rule for application needs that `main` is no special spine** (`SpecialSpine`): a constructor, a `casesOn`, a recursor or a quotient function with
some of its arguments. The eraser expands such a term, so `main x` erases to something else than the erasure of `main` at that of `x`. `plainB`
(`Check.lean`) is the check: `Nat.succ` does not pass it, `def f := Nat.succ` does.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.MachineEnv
open Middle.ComposeK Middle.ComposeK.Iface5
open Middle.EtaOps (etaOps OpsDeclP etaOps_wfLB_decl)

namespace Hydropus.IO

/-! ## The check of the head -/

theorem plainAt_ok {σ : EvalEnv} {e : Lean.Expr} (h : plainAt σ e = true) : ¬ SpecialSpine σ e := by
  rintro ⟨c, us, hc, hs⟩
  unfold plainAt at h
  rw [hc] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rcases hs with ⟨cv, hcv⟩ | hs | ⟨qv, hqv, hq⟩ | ⟨rv, hrv⟩
  · rw [hcv] at h2; cases h2
  · rw [Option.isNone_iff_eq_none.1 h1] at hs; cases hs
  · rw [hqv] at h2; cases h2
  · rw [hrv] at h2; cases h2

/-- The translation to the typed environment has no special case at such a head. -/
theorem plainAt_head {σ : EvalEnv} {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} (henv : ProgEnv σ.decls ζ E B) {e : Lean.Expr}
    (h : plainAt σ e = true) : ¬ SpecialHead B e := by
  rintro ⟨c, us, b, hc, hb, hs⟩
  unfold plainAt at h
  rw [hc] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hd : findDecl σ.decls c with
  | none => rw [hd] at h; cases h
  | some ci =>
    rw [hd] at h
    rcases SrcDefeq.special_kind henv hb hs hd with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases h

/-- The declarations that `e` uses say the same about its head. -/
theorem plain_restrict {P D : List ConstantInfo} {ax a : ConstantInfo → Bool} {rp : ConstantInfo → Option Lean.Expr} (hsub : SubEnv D P)
    (hcl : DepClosedA D ax) {f : Lean.Expr} (hf : ConstsIn (fun c => (findDecl D c).isSome) f) (h : ¬ SpecialSpine ⟨P, a, rp⟩ f) :
    ¬ SpecialSpine ⟨D, a, rp⟩ f := by
  rintro ⟨c, us, hfn, hs⟩
  have hc : (findDecl D c).isSome := by
    have := EraseProof.Extend.ConstsIn_getAppFn hf
    rw [hfn] at this
    exact this
  refine h ⟨c, us, hfn, ?_⟩
  dsimp only at hs ⊢
  rw [← EraseProof.Extend.findDecl_agree hsub hc, ← ExtA.casesOn?_agreeA hsub hcl hc a a]
  exact hs

/-! ## Erasure -/

section Relation
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {lps : List Name}

/-- An observation of a main term that is no special spine is none. -/
theorem special_expr {e : Lean.Expr} (h : ¬ SpecialSpine σ e) : ∀ a : Obs, ¬ SpecialSpine σ (a.expr e)
  | .main => h
  | .num _ => by rintro ⟨_, _, hc, -⟩; cases hc
  | .app f _ => fun ⟨c, us, hc, hs⟩ => special_expr h f ⟨c, us, hc, hs⟩

theorem erases_obs {e : Lean.Expr} {t : LBTerm} (hns : ¬ SpecialSpine σ e) (h : ErasesMR E B lps σ .nil List.nil e t) :
    ∀ a : Obs, ErasesMR E B lps σ .nil List.nil (a.expr e) (a.box t)
  | .main => h
  | .num _ => .litVal
  | .app f x => .app (special_expr hns f) (erases_obs hns h f) (erases_obs hns h x)

theorem deps_obs {L : GlobalDeclarations} {t : LBTerm} (h : ErasesDepsMR E B σ L t) : ∀ a : Obs, ErasesDepsMR E B σ L (a.box t)
  | .main => h
  | .num n => MachineMR.deps_enc n
  | .app f x => .app (deps_obs h f) (deps_obs h x)

theorem consts_obs {p : Name → Prop} {e : Lean.Expr} (h : ConstsIn p e) : ∀ a : Obs, ConstsIn p (a.expr e)
  | .main => h
  | .num _ => trivial
  | .app f x => ⟨consts_obs h f, consts_obs h x⟩

end Relation

/-- **From Lean to λ□ for observations** (`k1_front_of` is the case `main`). -/
theorem front_box {Q : LProg → Prop} {p : FrontProg} {q : LProg} (hp : FrontHyp p) (hS : MachineSrc p.E p.B p.lps p.σ)
    (hH : CollectMHyp p.P p.view p.cfg) (hC : CasesShapeOK p.P)
    (hE : ∀ (decls : List ConstantInfo) (pr : Program) (inl : List Kername),
      collectDepsMachine p.view p.cfg p.e = .ok decls → erasePureD p.view p.cfg decls p.e = .ok (pr, inl) →
      ∃ lenv tb, pr = .untyped lenv (some tb) ∧
        ErasesMR p.E p.B p.lps (evalEnvOf p.view p.cfg decls) .nil List.nil p.e tb ∧
        ErasesDepsMR p.E p.B (evalEnvOf p.view p.cfg decls) lenv tb ∧ LenvClosed lenv ∧ Q (lenv, tb) ∧
        MachineLenv p.E p.B (evalEnvOf p.view p.cfg decls) lenv)
    (hns : ¬ SpecialSpine p.σ p.e) (hq : frontM p = .ok q) : Q q ∧ ∀ a n, SrcNum p a n → BoxNum q a n := by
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
    obtain ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, hS'⟩ := collectMSpec'_of hp.henv hp.hview hp.hpre hp.he hH hS hcd
    have hns' := plain_restrict hsub hcl (Restrict.SibIn_isSome hc) hns
    refine ⟨hwf, fun a n ⟨t, hF, v, hev, hnum⟩ => ?_⟩
    obtain ⟨hev', -⟩ := SrcEvalMA.restrictA hsub hcl hpcl hscl (fun _ _ h => SimInd.ctor_listed hp.henv h)
      (res_in hsub (collectDepsMachine_spec hp.henv hp.hview hp.hpre hp.he hH hS hcd).2.2.2.2.2.2.2.2 hS.boolDecl) (consts_obs hc a) hev
    have H := MachineEnv.of hS' hL
    have hET := etaTotal_restrict hp.henv hsub hcl hC
    have hnum' : v = .lit (.natVal n) := hnum
    subst hnum'
    obtain ⟨vb, hvb, hevb⟩ := erases_correct_MR hp.henv hp.hwf hsub hinj hbinj harity hlc hS'.boolDecl H hET hF.he hF.hty
      (erases_obs hns' her a) (deps_obs hdeps a) hev'
    have hvv := Middle.LBoxNat.evalS_idem H.rgood hevb
    have henc := EraseProof.MachineMR.erasesM_case_lit H.table H.natNE H.add H.shl n vb hvb
    have := AsmNat.LBEvalD.deterministic henc.toD hvv.toD
    rw [← this] at hevb
    exact hevb
  · cases hq

/-! ## The stage for machine words -/

section words
open Middle.Word

/-- The programs before and after the representation of structures by their field. -/
theorem unb_rel {p : LProg} (hp : WfLB p) : unbProg p = p ∨ TysOK p.1 (setOf (tyList p)) ∧ EnvUB (setOf (tyList p)) p.1 (unbProg p).1 ∧
    UB (setOf (tyList p)) p.2 (unbProg p).2 := by
  unfold unbProg
  dsimp only
  split
  · rename_i ht
    have hT := tysOK_of_B ht
    cases hu : unbAll (setOf (tyList p)) p with
    | none => exact .inl rfl
    | some q =>
      simp only [unbAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hu
      obtain ⟨L', hL, t', ht', rfl⟩ := hu
      have hn := hp.noLimbs
      simp only [Middle.LBoxNat.noLimbsProg, Bool.and_eq_true] at hn
      exact .inr ⟨hT, unbAll_env hT.pos (Middle.LBoxNat.envNoLimbs_of_B hn.2) hL, unb_ub hT.pos hn.1 ht'⟩
  · exact .inl rfl

/-- **The representation of structures by their field keeps the numbers of observations** (`unb_sim` is the case `main`). -/
theorem unb_num {p : LProg} (hp : WfLB p) {a : Obs} {n : Nat} (h : BoxNum p a n) : BoxNum (unbProg p) a n := by
  rcases unb_rel hp with e | ⟨hT, hE, hr⟩
  · rwa [e]
  · unfold BoxNum at h
    rw [← toD_box (npOf p.1)] at h
    obtain ⟨w', hw, sw⟩ := ub_eval hp.bodies hT hE h (closed_box hp.closed a.toD)
      (box_rel (np' := npOf p.1) (fun _ _ _ _ => .app) hr a.toD (a.all_num ub_enc))
    rw [UB.decS_eq hT.pos sw (LcnfProof.PassB.N.decS_enc n), toD_box] at hw
    exact hw

/-- No type of data is represented by its field. -/
def NoUnb (p : LProg) : Prop := ∀ x ∈ arity, setOf (tyList p) (dataId x.1) = none

/-- **It keeps the elements, if it leaves the types of data as they are.** -/
theorem unb_kp {z : Prop} {p : LProg} (hp : WfLB p) (hu : NoUnb p) : Kp z z p (unbProg p) := by
  rcases unb_rel hp with e | ⟨hT, hE, hr⟩
  · rw [e]; exact .refl _
  · refine .of_rel (Q := UB (setOf (tyList p))) hE.ind (fun _ _ _ _ => .app) hr (fun np d => ?_)
      (fun a _ h r => ub_eval hp.bodies hT hE h (closed_box hp.closed a) r) (fun n _ h => UB.decS_eq hT.pos h (LcnfProof.PassB.N.decS_enc n))
      fun T c as w ⟨_, hk⟩ h => ?_
    · refine Ty.rep_rel (G := boxA np) (G' := boxA np) ub_enc (fun T c xs ys hx h => UB.mkApps ?_ (.construct (hu _ hx) .nil)) d.ty d.el
      have : ∀ {as as' : List LBTerm}, List.Forall₂ (UB (setOf (tyList p))) as as' → UBL (setOf (tyList p)) as as' := fun h => by
        induction h with
        | nil => exact .nil
        | cons h _ ih => exact .cons h ih
      exact this (List.rel_append (List.forall₂_same.2 fun x hx => List.eq_of_mem_replicate hx ▸ .box) h)
    · obtain ⟨as', e, hl⟩ := ub_ctorApps_inv hT.pos (hu _ hk) h
      exact ⟨as', e, (rel_list hl.length hl.get).imp fun _ _ h => h.2.2⟩

/-- **The stage of a source keeps the numbers of observations**, and the elements under the same condition, which only a program with copies of word operations needs. -/
theorem stageFor_kp (s : FrontSrc) {p : LProg} (hp : WfLB p) : (∀ a n, BoxNum p a n → BoxNum ((stageFor s).f p) a n) ∧
    ((hasCopies p = true → NoUnb p) → Kp False False p ((stageFor s).f p)) := by
  show (∀ a n, BoxNum p a n → BoxNum (if hasCopies p then unbStage.f p else p) a n) ∧
    (_ → Kp False False p (if hasCopies p then unbStage.f p else p))
  split
  · rename_i hs
    show (∀ a n, BoxNum p a n → BoxNum (checkedStage unbProg p) a n) ∧ (_ → Kp False False p (checkedStage unbProg p))
    unfold checkedStage
    dsimp only
    split
    · exact ⟨fun _ _ => unb_num hp, fun hu => unb_kp hp (hu hs)⟩
    · exact ⟨fun _ _ h => h, fun _ => .refl _⟩
  · exact ⟨fun _ _ h => h, fun _ => .refl _⟩

end words

/-! ## From the front to λpure -/

/-- **The part after the front keeps the numbers and the elements of observations**: the stage `f` of the source, the passes on λ□ with the optional ones,
pass B and the λpure passes. For the elements, the types of data must be declared as in Lean, and in a program with copies of word operations none is represented by its
field. -/
theorem tail_dat {k : Nat} {b : Middle.Red.BoxOpts} {s : FrontSrc} {L : LProg} {ds : Array (Decl .impure)} (hw : WfLBN L) (hod : OpsDeclP L)
    (hc : (tailK4 k b).compile ((Middle.Word.stageFor s).f (etaOps L)) = .ok ds) : (∀ a n, BoxNum L a n → PureNum ds a n) ∧
      (DEnv False L.1 → (Middle.Word.hasCopies (etaOps L) = true → NoUnb (etaOps L)) → ∀ a d, BoxDat L a d → PureDat ds a d) := by
  obtain ⟨d4, h4, h5⟩ := PassI.comp_compile_ok.mp hc
  obtain ⟨d3, h3, hg⟩ := PassI.comp_compile_ok.mp h4
  obtain ⟨L₂, h2, hb⟩ := PassI.comp_compile_ok.mp h3
  obtain ⟨L₁, h1, hg'⟩ := PassI.comp_compile_ok.mp h2
  have hw₀ := etaOps_wfLB_decl hw hod
  have hw₁ := (Middle.Word.stageFor s).sound.1 _ _ hw₀ rfl
  obtain ⟨L₀, h0, rfl⟩ := Middle.Red.boxCompile_ok h1
  have e₀ := Middle.Unrec.boxCompile_ok h0
  have w₂ := Middle.Red.optBox_wf (o := b) (n := k) ((Middle.Unrec.boxProg_stage k).1 _ _ hw₁ e₀)
  have n₁ := (stageO_box (z := False) k _ _ hw₁ e₀).trans (optBox_kp (o := b) (k := k))
  have n₀ := stageFor_kp s hw₀
  obtain ⟨-, rfl⟩ := chainGuardCompile_ok hg
  obtain ⟨-, rfl⟩ := LcnfProof.PassB.N.WfB.guardCompile_ok hg'
  obtain ⟨out, ho, rfl⟩ := LcnfProof.PassB.N.WfB.passBCompile_ok hb
  cases h5
  refine ⟨fun a n h => (keeps_m4 _).num a n (passB_num w₂ ho (n₁.num (n₀.1 a n ((etaOps_kp (z := False) hw).num h)))), fun hE hu a d h => ?_⟩
  have K := ((etaOps_kp hw).trans (n₀.2 hu)).trans n₁
  exact keeps_m4 _ a d (passB_dat w₂ ho (K.env hE) (K.dat a d h))

theorem tail_num {k : Nat} {b : Middle.Red.BoxOpts} {s : FrontSrc} {L : LProg} {ds : Array (Decl .impure)} (hw : WfLBN L) (hod : OpsDeclP L)
    (hc : (tailK4 k b).compile ((Middle.Word.stageFor s).f (etaOps L)) = .ok ds) {a : Obs} {n : Nat} (h : BoxNum L a n) : PureNum ds a n :=
  (tail_dat hw hod hc).1 a n h

/-- **From Lean to λpure for observations, at a front program of a source that passes the checks** (`leanPure_at` is the case `main`). -/
theorem leanPure_obs {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P) (hv : p.view = s.view) (hcf : p.cfg = s.cfg)
    (he : p.e = s.e) (hF : FrontHyp p) (hM : MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B) (hf : Iface9.frontEndB s = true)
    (hc : Iface15.frontChecksCB s = true) (hpl : plainB s = true) {k : Nat} {b : Middle.Red.BoxOpts} {ds : Array (Decl .impure)}
    (hcp : Middle.Word.compileKS (Middle.Word.stageFor s) k p b = .ok ds) : E2E.NatW.wcheck ds = true ∧ ∀ a n, SrcNum p a n → PureNum ds a n := by
  simp only [Iface9.frontEndB, Bool.and_eq_true] at hf
  obtain ⟨⟨g1, g2⟩, g4⟩ := hf
  have T := Iface15.travMRStatementFNAt_of_checksC p hOp fun D hD => (by
    rw [hv, hcf, he] at hD
    unfold Iface15.frontChecksCB at hc
    rw [hD] at hc
    rw [hP, hv, hcf, he]
    exact hc)
  have hSS := satSideFR_of_B (p := p) (by rw [hv, hcf, he]; exact g4)
  have hC := collectMHyp_iff.1 g1
  rw [← hP, ← hv, ← hcf] at hC
  have hS := casesShapeOK_of_B g2
  rw [← hP] at hS
  have hns : ¬ SpecialSpine p.σ p.e := by
    refine plainAt_ok (σ := p.σ) ?_
    unfold plainB at hpl
    rw [← hP, ← hv, ← hcf, ← he] at hpl
    exact hpl
  obtain ⟨L, hL, hds⟩ := Middle.Word.compileKS_ok hcp
  obtain ⟨⟨hw, hod⟩, hev⟩ := front_box (Q := fun q => WfLBN q ∧ OpsDeclP q) hF hM hC hS
    (fun decls pr inl hcd hep => by
      obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres, hnl⟩ :=
        T hF (by rw [hcf, hcfg]; rfl) (by rw [hcf, hcfg]; rfl) hM hC hS decls pr inl hcd (hSS decls hcd) hep
      have hw := wfLBN_of_entriesMR_noLimbs (realisedAxV_of_B (hSS decls hcd)) hF.he her hcl hen hres hml.rgood hnl
      exact ⟨lenv, tb, rfl, her, hdeps, hcl, ⟨hw, opsDeclP_of_entriesMR hw.axNoBody hdeps hen⟩, hml⟩) hns hL
  exact ⟨((tailK4 k b).wf ((Middle.Word.stageFor s).sound.1 _ _ (etaOps_wfLB_decl hw hod) rfl) hds).wcheck, fun a n h => tail_num hw hod hds (hev a n h)⟩

end Hydropus.IO
