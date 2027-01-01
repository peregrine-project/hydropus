import Middle.Shrink.Div.UnfixFun
import Middle.LBoxNat.PSPasses

/-!
# Unfolding a fixpoint that does not call itself preserves values

`uf_eval`: a closed term related by `UF` (`UnfixFun.lean`) to `t'` evaluates to a value only if `t'`
evaluates to a related value. The only new case is the application of a fixpoint that is unfolded: the
target already has the λ, so it takes one β step where the source unfolds first (`beta_of_app`).
`ufProg_stageV`: `ufProg` preserves the strict evaluation to an argument value.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS encLit?)
open AsmNat (isRAxApp)
open NaturalModel.EraseSim2 (cl_mkApps cl_cunfoldFix cl_getB cl_replicate_box)

namespace Middle.Div

open Middle (BodiesClosed shrinkCheck)
open Middle.LBoxNat (HSameS RArg RealizerWF StageV encLit_none_of evalS_closed evalS_fixed evalS_lambda
  noLimbsProg envNoLimbs_of_B)

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

/-- The same head shape, or a fixpoint and its unfolding. -/
def HU (R : Realizer) (lenv lenv' : GlobalDeclarations) (v v' : LBTerm) : Prop :=
  HSameS R lenv lenv' v v' ∨ isFixApp v = true

/-- If `f` evaluates to a λ and `a` to `a'`, and the application of the λ to `a'` evaluates to `r`, then
so does `f a`. -/
theorem beta_of_app {L : GlobalDeclarations} [RealizerWF R] {f a a' b r : LBTerm} {na : BinderName}
    (hf : LBEvalS R defaultFlags L f (.lambda na b)) (ha : LBEvalS R defaultFlags L a a')
    (h : LBEvalS R defaultFlags L (.app (.lambda na b) a') r) : LBEvalS R defaultFlags L (.app f a) r := by
  have hh : ∀ {g : LBTerm}, LBEvalS R defaultFlags L (.lambda na b) g → g = .lambda na b := evalS_lambda
  cases h with
  | box h₁ => cases hh h₁
  | beta h₁ h₂ h₃ h₄ =>
    cases hh h₁
    rw [evalS_fixed RealizerWF.fixed ha _ h₃] at h₄
    exact .beta hf h₂ ha h₄
  | fix _ h₁ =>
    have := congrArg EraseProof.headOf (hh h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | fixValue _ h₁ =>
    have := congrArg EraseProof.headOf (hh h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | fix' h => cases h
  | construct _ _ h₁ =>
    have := congrArg EraseProof.headOf (hh h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | appCong h₁ h₂ => rw [hh h₁] at h₂; simp [isLambdaT] at h₂
  | axPartial h₁ =>
    have := congrArg EraseProof.headOf (hh h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | axFull h₁ =>
    have := congrArg EraseProof.headOf (hh h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | atom h => simp [lbAtom] at h

/-- **Forward simulation of `UF` for the strict semantics of a well-formed realizer.** -/
theorem uf_eval [W : RealizerWF R] (hcl : BodiesClosed lenv) (hE : EnvUF lenv lenv') {t v : LBTerm}
    (h : LBEvalS R defaultFlags lenv t v) : closedn 0 t = true → ∀ {t' : LBTerm}, UF t t' →
      ∃ v', LBEvalS R defaultFlags lenv' t' v' ∧ UF v v' ∧ HU R lenv lenv' v v' := by
  have hRc := RealizerWF.closed (R := R)
  have hP := hE.ctorParams
  have hI := hE.indParams
  induction h with
  | box h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf ha =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, -, -⟩ := ih₂ hc.2 ha
      rw [uf_box_inv sf] at ef
      exact ⟨.box, .box ef ea, .box, .inl (.refl hE.ax _)⟩
  | beta h₁ hnl h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := evalS_closed hcl hRc h₂ hc.2
    have hfc := evalS_closed hcl hRc h₁ hc.1
    simp only [closedn] at hfc
    cases hs with
    | app hf ha =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha
      cases sf with
      | lambda sb hl =>
        obtain ⟨r, er, sr, hr⟩ := ih₃ (closedn_csubst hac _ 0 0 hfc (Nat.le_refl _))
          (UF.csubst hac (sa.closedn 0 hac) sa sb 0)
        exact ⟨r, .beta ef (encLit_none_of hl) ea er, sr, hr⟩
      | enc he _ => exact absurd hnl he
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := evalS_closed hcl hRc h₁ hc.1
    cases hs with
    | letIn hb hc' =>
      obtain ⟨b'', eb, sb, -⟩ := ih₁ hc.1 hb
      obtain ⟨r, er, sr, hr⟩ := ih₂ (closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _))
        (UF.csubst hbc (sb.closedn 0 hbc) sb hc' 0)
      exact ⟨r, .zeta eb er, sr, hr⟩
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hd := cl_mkApps.mp (evalS_closed hcl hRc h₂ hc.1)
    have hcl2 : ∀ t ∈ (args.drop pars).reverse, closedn 0 t = true := fun t ht =>
      hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl _ _ _ hcl2
      rw [List.length_reverse, h₆, Nat.zero_add]
      simpa using cl_getB hc.2 h₄
    cases hs with
    | case hd' hbs =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      obtain ⟨as', rfl, sas⟩ := uf_ctorApps_inv sv
      obtain ⟨b', hb', sb'⟩ := hbs.get h₄
      obtain ⟨r, er, sr, hr⟩ := ih₂ hic
        (t' := iotaRed pars as' (br.1, b')) (UF.substl (sas.drop _).reverse hcl2 sb')
      exact ⟨r, .iota h₁ ev (by rw [hP]; exact h₃) hb' (by rw [← sas.length]; exact h₅)
        (by rw [← (sas.drop _).length]; exact h₆) er, sr, hr⟩
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    cases hs with
    | case hd' hbs =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      rw [uf_box_inv sv] at ev
      cases hbs with
      | cons hb hnil =>
        cases hnil
        obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (UF.substl (UFL.refl_of fun x hx => by
          rw [List.eq_of_mem_replicate hx]; exact .box) (cl_replicate_box _) hb)
        exact ⟨r, .iotaSing h₁ ev (by rw [hI]; exact h₃) rfl er, sr, hr⟩
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := cl_mkApps.mp (evalS_closed hcl hRc h₂ hc.1)
    have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cl_mkApps.mpr ⟨cl_cunfoldFix hf.1 h₄, hf.2⟩, evalS_closed hcl hRc h₃ hc.2⟩
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      obtain ⟨h', as', rfl, sh, sas⟩ := uf_mkApps_inv argsv sf
      rcases uf_fix_inv sh with ⟨mfix', rfl, sd⟩ | ⟨nm, na, b, b', rfl, rfl, rfl, hl, hn, sb⟩
      · obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_uf sd (by simpa only [closedn] using hf.1) h₄
        obtain ⟨r, er, sr, hr⟩ := ih₃ h5c (.app (UF.mkApps sas sfn) sa)
        rw [sas.length] at hfn'
        exact ⟨r, .fix h₁ ef ea hfn' er, sr, hr⟩
      · rw [cunfoldFix_noOcc hn] at h₄
        simp only [Option.some.injEq, Prod.mk.injEq] at h₄
        obtain ⟨h0, rfl⟩ := h₄
        obtain rfl := List.length_eq_zero_iff.mp h0.symm
        cases sas
        obtain ⟨r, er, sr, hr⟩ := ih₃ h5c (.app (.lambda (UF.csubst rfl rfl .box sb 1) hl) sa)
        exact ⟨r, beta_of_app ef ea er, sr, hr⟩
  | @fixValue f mfix idx argsv a av narg fn h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := cl_mkApps.mp (evalS_closed hcl hRc h₂ hc.1)
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      obtain ⟨h', as', rfl, sh, sas⟩ := uf_mkApps_inv argsv sf
      rcases uf_fix_inv sh with ⟨mfix', rfl, sd⟩ | ⟨nm, na, b, b', rfl, rfl, rfl, hl, hn, sb⟩
      · obtain ⟨fn', hfn', -⟩ := cunfoldFix_uf sd (by simpa only [closedn] using hf.1) h₄
        exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← sas.length]; exact h₅),
          .app (UF.mkApps sas (.fix sd)) sa, .inl HSameS.mkApps_fix⟩
      · rw [cunfoldFix_noOcc hn] at h₄
        simp only [Option.some.injEq, Prod.mk.injEq] at h₄
        omega
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    intro hc t' hs
    cases hs with
    | const =>
      obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ h₁ h₂
      obtain ⟨r, er, sr, hr⟩ := ih (hcl _ _ _ h₁ h₂) sb
      exact ⟨r, .delta hl' hb' er, sr, hr⟩
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn] at hc
    have hac := (cl_mkApps.mp (evalS_closed hcl hRc h₂ hc)).2 _ (List.mem_of_getElem? h₅)
    cases hs with
    | proj hd' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      obtain ⟨as', rfl, sas⟩ := uf_ctorApps_inv sv
      obtain ⟨a', ha', sa⟩ := sas.get h₅
      obtain ⟨r, er, sr, hr⟩ := ih₂ hac sa
      exact ⟨r, .proj h₁ ev (by rw [hP]; exact h₃) (by rw [← sas.length]; exact h₄) ha' er, sr, hr⟩
  | projProp h₁ h₂ h₃ ih₁ =>
    intro hc t' hs
    simp only [closedn] at hc
    cases hs with
    | proj hd' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      rw [uf_box_inv sv] at ev
      exact ⟨.box, .projProp h₁ ev (by rw [hI]; exact h₃), .box, .inl (.refl hE.ax _)⟩
  | construct h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨as', rfl, sas⟩ := uf_ctorApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← sas.length]; exact h₄) ea,
        .app (UF.mkApps sas (.construct .nil)) sa, .inl HSameS.mkApps_ctor⟩
  | appCong h₁ h₂ h₃ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, hsf⟩ := ih₁ hc.1 hf'
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      rcases hsf with ⟨⟨e1, e2, e3, e4, e5, e6⟩, e7⟩ | hx
      · rw [e1, e2, e3, e4, e5, e6, ← e7] at h₂
        exact ⟨_, .appCong ef h₂ ea, .app sf sa, .inl (HSameS.app ⟨⟨e1, e2, e3, e4, e5, e6⟩, e7⟩)⟩
      · simp [hx, defaultFlags] at h₂
  | prim =>
    intro _ t' hs
    rw [uf_prim_inv hs]
    exact ⟨_, .prim, .prim _, .inl (.refl hE.ax _)⟩
  | @atom t ha =>
    intro _ t' hs
    cases hs with
    | box => exact ⟨_, .atom rfl, .box, .inl (.refl hE.ax _)⟩
    | lambda sb hl => exact ⟨_, .atom rfl, .lambda sb hl,
        .inl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [isRAxApp, EraseProof.headOf]⟩⟩
    | enc he hc => exact ⟨_, .atom rfl, .enc he hc, .inl (.refl hE.ax _)⟩
    | fix sd => exact ⟨_, .atom rfl, .fix sd,
        .inl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [isRAxApp, EraseProof.headOf]⟩⟩
    | unfix hl hn sb => exact ⟨_, .atom rfl, .unfix hl hn sb, .inr rfl⟩
    | construct hl =>
      cases hl with
      | nil => exact ⟨_, .atom (by simp only [lbAtom, hE.ctor] at ha ⊢; exact ha), .construct .nil,
          .inl (.refl hE.ax _)⟩
      | cons => simp [lbAtom] at ha
    | prim p => simp [lbAtom] at ha
    | const => simp [lbAtom] at ha
    | bvar => simp [lbAtom] at ha
    | fvar => simp [lbAtom] at ha
    | app => simp [lbAtom] at ha
    | case => simp [lbAtom] at ha
    | proj => simp [lbAtom] at ha
    | letIn => simp [lbAtom] at ha
  | axConst h₁ h₂ h₃ =>
    intro _ t' hs
    cases hs with
    | const => exact ⟨_, .axConst (hE.ax.none h₁) h₂ h₃, .const _, .inl (.refl hE.ax _)⟩
  | axPartial h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨vs', rfl, svs⟩ := uf_constApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      refine ⟨_, .axPartial ef (hE.ax.none h₂) h₃ (by rw [← svs.length]; exact h₄) ea, ?_,
        .inl (HSameS.constApps hE.ax _ _)⟩
      exact UF.mkApps (svs.append (.cons sa .nil)) (.const _)
  | axFull h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨vs', rfl, svs⟩ := uf_constApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have e := (svs.append (.cons sa .nil)).eq_of fun x hx _ hx' => rarg_uf_eq (W.args h₃ h₆ x hx) hx'
      exact ⟨_, .axFull ef (hE.ax.none h₂) h₃ (by rw [← svs.length]; exact h₄) ea (by rw [e]; exact h₆),
        rval_uf (W.res h₃ h₆), .inl (.refl hE.ax _)⟩

/-- **Unfolding the fixpoints that do not call themselves preserves the strict evaluation to an argument
value.** -/
theorem ufProg_stageV [RealizerWF R] {I : InductiveId → Bool} {q : GlobalDeclarations × LBTerm}
    (h1 : shrinkCheck q = true) (h2 : noLimbsProg q = true) : StageV R I ufProg q := by
  intro w hw hv
  simp only [shrinkCheck, Bool.and_eq_true] at h1
  simp only [noLimbsProg, Bool.and_eq_true] at h2
  obtain ⟨v', ev, sv, -⟩ := uf_eval (NaturalModel.LBEvalFuel.bodiesClosed_of_B h1.2)
    (ufProg_env (envNoLimbs_of_B h2.2)) hv h1.1 (ufT_uf q.2 h2.1)
  rw [rarg_uf_eq hw sv] at ev
  exact ev

end Middle.Div
