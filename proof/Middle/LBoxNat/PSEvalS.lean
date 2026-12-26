import Middle.LBoxNat.PSInv

/-!
# The simulation of the `PS` passes over the strict binary semantics

`ps_evalR`: the forward simulation of `PSS` for `LBEvalS R`, for every well-formed realizer `R`
(`RealizerWF`; `ps_evalS` is the case `RNatS`). In environments of closed
bodies, related by `PEnvR R`, with the realizer's results values in the target (`RGood R`, for
the rule `cseArg`), a closed term related by `PSS` to a closed `t'` evaluates to `v` only if `t'`
evaluates to a value related to `v` with the same head shape and `isRAxApp` (`HSameS`). The
cases specific to `LBEvalS`: the realised axioms (`ps_constApps_inv`, `real_pss`: the
realizer's arguments are `RArg` values, which `PSS` relates only to themselves when
the target is a strict value, `RArg.pss_eq`), `beta`'s condition (`PSS` keeps
whether a λ encodes a number: the λ rule and `lamCase` only for binders other than
`limbs`, the λ of `caseFun` is over a `case`, `encLit_case`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS)
open AsmNat (isRAxApp isRAxApp_mkApps mkApps_const_inj)

namespace Middle.LBoxNat

open Middle (HSame HSame.refl BodiesClosed mkApps_snoc' mkApps_fix_ne_lambda mkApps_ctor_ne_lambda
  csubst_noOcc)
open Middle.PG (CT IdBrs pushB IdBrs.get iotaRed_idBody appLet_closed appCase_closed)

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

theorem encLit_case (na : BinderName) (ip : InductiveId × Nat) (d : LBTerm)
    (brs : List (List BinderName × LBTerm)) : encLit? (.lambda na (.case ip d brs)) = none := by
  cases na with
  | anon => rfl
  | named s => simp [encLit?, AsmNat.spine]

theorem pssL_replicate_box : ∀ n : Nat,
    PSSL R lenv lenv' (List.replicate n LBTerm.box) (List.replicate n LBTerm.box)
  | 0 => .nil
  | n + 1 => .cons .box (pssL_replicate_box n)

theorem HSameS.lam {R : Realizer} {na na' : BinderName} {b b' : LBTerm} :
    HSameS R lenv lenv' (.lambda na b) (.lambda na' b') :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [isRAxApp, EraseProof.headOf]⟩

theorem mapM_decS_pss : ∀ {ws ws' : List LBTerm} {xs : List Nat}, ws.mapM decS = some xs →
    PSSL R lenv lenv' ws ws' → ws' = ws
  | [], [], _, _, .nil => rfl
  | w :: ws, w' :: ws', xs, h, .cons hw hws => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, xs', hxs, -⟩ := h
    rw [PSS.decS_eq hw hx, mapM_decS_pss hxs hws]

theorem natRes_pss (r : AsmNat.NatRes) : PSS R lenv lenv' r.toLB r.toLB := by
  cases r with
  | nat n =>
    simp only [AsmNat.NatRes.toLB, AsmNat.enc]
    split
    · exact .prim _
    · rename_i hn
      refine .enc ?_ (AsmNat.enc_closed n 0 |> fun h => by simpa [AsmNat.enc, hn, AsmNat.limbVal] using h)
      have := LcnfProof.PassB.N.decS_enc n
      simp only [AsmNat.enc, hn, ↓reduceIte] at this
      simp only [AsmNat.limbVal] at this ⊢
      intro e; simp [decS, e] at this
  | bool b => exact .construct .nil
  | dec b =>
    show PSS R lenv lenv' (.app (.app (.app (.construct _ _ []) .box) (AsmNat.boolT b)) .box)
      (.app (.app (.app (.construct _ _ []) .box) (AsmNat.boolT b)) .box)
    exact .app (.app (.app (.construct .nil) .box) (.construct .nil)) .box

theorem PSSL.eq_of : ∀ {xs xs' : List LBTerm}, PSSL R lenv lenv' xs xs' →
    (∀ x' ∈ xs', NcsDeep lenv' x') →
    (∀ x ∈ xs, ∀ x', NcsDeep lenv' x' → PSS R lenv lenv' x x' → x' = x) → xs' = xs
  | [], [], .nil, _, _ => rfl
  | _ :: _, _ :: _, .cons ha h, hd, hx => by
    rw [hx _ (by simp) _ (hd _ (by simp)) ha,
      PSSL.eq_of h (fun y hy => hd y (by simp [hy])) fun y hy => hx y (by simp [hy])]

/-- **`PSS` relates an argument only to itself**, when the target is a spine whose arguments are
spines without `let`, `case` or a constant with a body (`NcsDeep`; strict values are,
`evalS_ncsDeep`). -/
theorem RArg.pss_eq {I : InductiveId → Bool} {w : LBTerm} (h : RArg I w) :
    ∀ {w' : LBTerm}, NcsDeep lenv' w' → PSS R lenv lenv' w w' → w' = w := by
  induction h with
  | dec hx => exact fun _ hw => PSS.decS_eq hw hx
  | box => exact fun _ hw => ps_box_inv hw
  | prim p => exact fun _ hw => ps_prim_inv hw
  | @ctor i c xs hi hx ih =>
    intro w' hd hw
    obtain ⟨as', rfl, hl⟩ := ps_ctorApps_inv hd.ncsS (RArg.ctor hi hx).spineFixed hw
    rw [PSSL.eq_of hl (NcsDeep.mkApps_args hd) fun x hx' _ hd' hp => ih x hx' hd' hp]

theorem rargs_pss {I : InductiveId → Bool} {ws ws' : List LBTerm} (hw : ∀ w ∈ ws, RArg I w)
    (hd : ∀ w' ∈ ws', NcsDeep lenv' w') (h : PSSL R lenv lenv' ws ws') : ws' = ws :=
  PSSL.eq_of h hd fun x hx _ hd' hp => (hw x hx).pss_eq hd' hp

/-- **A well-formed realizer gives the same result on `PSS`-related arguments.** -/
theorem real_pss [W : RealizerWF R] (hA : AxSame lenv lenv') {c : Kername} {ar : Nat}
    {g : List LBTerm → Option LBTerm} {ws ws' : List LBTerm} {r : LBTerm}
    (hc : R c = some (ar, g)) (hg : g ws = some r) (hws : PSSL R lenv lenv' ws ws')
    (hd : ∀ w' ∈ ws', NcsDeep lenv' w') :
    ∃ r', g ws' = some r' ∧ PSS R lenv lenv' r r' ∧ HSameS R lenv lenv' r r' := by
  rw [rargs_pss (W.args hc hg) hd hws]
  exact ⟨r, hg, (W.res hc hg).pss, HSameS.refl hA _⟩

/-- **`RNatS` gives the same result on `PSS`-related arguments.** -/
theorem rNatS_pss (hA : AxSame lenv lenv') {c : Kername} {ar : Nat}
    {g : List LBTerm → Option LBTerm} {ws ws' : List LBTerm} {r : LBTerm}
    (hc : RNatS c = some (ar, g)) (hg : g ws = some r) (hws : PSSL RNatS lenv lenv' ws ws') :
    ∃ r', g ws' = some r' ∧ PSS RNatS lenv lenv' r r' ∧ HSameS RNatS lenv lenv' r r' := by
  obtain ⟨op, xs, hxs, rfl⟩ := rNatS_res hc hg
  rw [mapM_decS_pss hxs hws]
  exact ⟨_, hg, natRes_pss _, HSameS.refl hA _⟩

/-- **Forward simulation of `PSS` for the strict semantics of a well-formed realizer.** -/
theorem ps_evalR [RealizerWF R] (hcl : BodiesClosed lenv) (hcl' : BodiesClosed lenv')
    (hE : PEnvR R lenv lenv') (hRg : RGood R lenv') {t v : LBTerm} (h : LBEvalS R defaultFlags lenv t v) : closedn 0 t = true →
      ∀ {t' : LBTerm}, PSS R lenv lenv' t t' → closedn 0 t' = true →
      ∃ v', LBEvalS R defaultFlags lenv' t' v' ∧ PSS R lenv lenv' v v' ∧ HSameS R lenv lenv' v v' := by
  induction h with
  | @box f a a₁ h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hC : ∀ {f₀ a₀ : LBTerm}, PSS R lenv lenv' f f₀ → PSS R lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEvalS R defaultFlags lenv' (.app f₀ a₀) v' ∧ PSS R lenv lenv' .box v' ∧ HSameS R lenv lenv' .box v' := by
      intro f₀ a₀ hf ha hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf hf₀
      obtain ⟨a'', ea, -, -⟩ := ih₂ hc.2 ha ha₀
      rw [ps_box_inv sf] at ef
      exact ⟨.box, .box ef ea, .box, HSameS.refl hE.ax _⟩
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_evalS ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_evalS ev, sv, hv⟩
    | lift hct hl hb => exact lift_caseS hE hct hl hb (.box h₁ h₂)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := evalS_closed hcl' RealizerWF.closed ew hc'.1
      have hsw := PSS.cseVal hc.2 hw'c h₂ sw hw (evalS_idem hRg ew)
      have hf₀ : PSS R lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PSS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.box h₁ h₂) hv hp hh hww
    | deargC hl hb => cases const_lam_evalS hl hb h₁
  | @beta f na b a a₁ res h₁ hnl h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := evalS_closed hcl RealizerWF.closed h₂ hc.2
    have hfc := evalS_closed hcl RealizerWF.closed h₁ hc.1
    simp only [closedn] at hfc
    have hbc := closedn_csubst hac _ 0 0 hfc (Nat.le_refl _)
    have hC : ∀ {f₀ a₀ : LBTerm}, PSS R lenv lenv' f f₀ → PSS R lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEvalS R defaultFlags lenv' (.app f₀ a₀) v' ∧ PSS R lenv lenv' res v' ∧ HSameS R lenv lenv' res v' := by
      intro f₀ a₀ hf ha hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf hf₀
      have hf''c := evalS_closed hcl' RealizerWF.closed ef hf₀
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha ha₀
      have ha''c := evalS_closed hcl' RealizerWF.closed ea ha₀
      rcases ps_lambda_inv' sf with ⟨b'', rfl, sb, hl⟩ |
          ⟨na', ind, c, cdecl, e', d'', brs', rfl, -, hcd, hn, hbr, se, hdc, hdev⟩ | ⟨-, he, -⟩
      · simp only [closedn] at hf''c
        obtain ⟨r, er, sr, hr⟩ := ih₃ hbc (PSS.csubst hac ha''c sa sb 0)
          (closedn_csubst ha''c _ 0 0 hf''c (Nat.le_refl _))
        exact ⟨r, .beta ef (encLit_none_of hl) ea er, sr, hr⟩
      · simp only [closedn, Bool.and_eq_true] at hf''c
        have he'c : closedn 1 e' = true := by simpa using cl_getB hf''c.2 hbr
        obtain ⟨r, er, sr, hr⟩ := ih₃ hbc (PSS.csubst hac ha''c sa se 0)
          (closedn_csubst ha''c _ 0 0 he'c (Nat.le_refl _))
        have hb2 := Middle.csubstB_get (u := a'') (k := 0) hbr
        simp only [List.length_nil, Nat.add_zero] at hb2
        refine ⟨r, .beta ef (encLit_case _ _ _ _) ea ?_, sr, hr⟩
        simp only [EraseProof.csubst]
        rw [csubst_closedn a'' _ 0 0 hdc (Nat.le_refl _)]
        exact .iota rfl (xargs := []) hdev (by rw [hE.ctorIsPropParsDecl]; exact hcd) hb2
          (by simp [hn]) rfl (by simpa [iotaRed, substl] using er)
      · exact absurd hnl he
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_evalS ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_evalS ev, sv, hv⟩
    | lift hct hl hb => exact lift_caseS hE hct hl hb (.beta h₁ hnl h₂ h₃)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := evalS_closed hcl' RealizerWF.closed ew hc'.1
      have hsw := PSS.cseVal hc.2 hw'c h₂ sw hw (evalS_idem hRg ew)
      have hf₀ : PSS R lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PSS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.beta h₁ hnl h₂ h₃) hv hp hh hww
    | deargC hl hb hl' hb' sb hn0 hn =>
      cases const_lam_evalS hl hb h₁
      have hsb := PSS.csubst rfl rfl .box sb 0
      rw [← csubst_noOcc a₁ .box _ 0 hn0] at hsb
      obtain ⟨r, er, sr, hr⟩ := ih₃ hbc hsb (hcl' _ _ _ hl' hb')
      exact ⟨r, .delta hl' hb' er, sr, hr⟩
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := evalS_closed hcl RealizerWF.closed h₁ hc.1
    have hsc := closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _)
    cases hs with
    | letIn hb hcc =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨b'', eb, sb, -⟩ := ih₁ hc.1 hb hc'.1
      have hb''c := evalS_closed hcl' RealizerWF.closed eb hc'.1
      obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (PSS.csubst hbc hb''c sb hcc 0)
        (closedn_csubst hb''c _ 0 0 hc'.2 (Nat.le_refl _))
      exact ⟨r, .zeta eb er, sr, hr⟩
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.zeta h₁ h₂) hv hp hh hww
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hdc := evalS_closed hcl RealizerWF.closed h₂ hc.1
    have hd := cl_mkApps.mp hdc
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl
      · intro t ht
        exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
      · rw [List.length_reverse, h₆, Nat.zero_add]
        simpa using cl_getB hc.2 h₄
    cases hs with
    | case hd' hbs =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd' hc'.1
      obtain ⟨as', rfl, sas⟩ := ps_ctorApps_inv (evalS_ncsS ev) (evalS_spineFixed h₂) sv
      obtain ⟨b', hb', sb'⟩ := hbs.get h₄
      have hd'' := cl_mkApps.mp (evalS_closed hcl' RealizerWF.closed ev hc'.1)
      have hsi : PSS R lenv lenv' (iotaRed pars args br) (iotaRed pars as' (br.1, b')) :=
        PSS.substl (sas.drop _).reverse
          (fun t ht => hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
          (fun t ht => hd''.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))) sb'
      have hic' : closedn 0 (iotaRed pars as' (br.1, b')) = true := by
        apply closedn_substl
        · intro t ht
          exact hd''.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
        · rw [List.length_reverse, ← PSSL.length (sas.drop _), h₆, Nat.zero_add]
          simpa using cl_getB hc'.2 hb'
      obtain ⟨r, er, sr, hr⟩ := ih₂ hic hsi hic'
      refine ⟨r, .iota h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃) hb'
        (by rw [← PSSL.length sas]; exact h₅) (by rw [← PSSL.length (sas.drop _)]; exact h₆) er,
        sr, hr⟩
    | caseId hi hid hd' =>
      obtain ⟨v'', ev, sv, hsv⟩ := ih₁ hc.1 hd' hc'
      have hb := IdBrs.get hid h₄
      rw [Nat.zero_add] at hb
      have hl : args.length = br.1.length := by simpa using h₆
      rw [iotaRed_idBody hb hl hd.2] at h₇
      have e := evalS_fixed RealizerWF.fixed h₂ _ h₇
      subst e
      exact ⟨v'', ev, sv, hsv⟩
    | @caseFun _ _ d' na _ brs' hi hd' hbs =>
      obtain ⟨na₁, e, e', rfl, hb', se, hl⟩ := hbs.get h₄
      have hargs : args = [] := by simpa using h₆
      subst hargs
      have hn : cdecl.nargs = 0 := by simpa using h₅.symm
      have hres : res = .lambda na₁ e := by
        simp only [iotaRed, List.drop_zero, List.reverse_nil, substl, List.foldl_nil] at h₇
        exact fixedS_lambda _ _ _ h₇
      subst hres
      have hd'c : closedn 0 d' = true := by
        simp only [closedn, Bool.and_eq_true] at hc'
        exact closedn_of_lbLift 1 d' 0 0 hc'.1 (Nat.le_refl _)
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd' hd'c
      have ev' : LBEvalS R defaultFlags lenv' d' (.construct ind c []) := by
        rw [← ps_ctor0_inv sv]; exact ev
      rw [lbLift_closedn 1 d' 0 hd'c]
      exact ⟨_, .atom rfl, .lamCase hl h₃ hn hb' se hd'c ev', HSameS.lam⟩
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.iota h₁ h₂ h₃ h₄ h₅ h₆ h₇) hv hp hh hww
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs hc'
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    cases hs with
    | case hd' hbs =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd' hc'.1
      rw [ps_box_inv sv] at ev
      cases hbs with
      | @cons ns₀ b₀ f' bs₀ bs₀' hb hnil =>
        cases hnil
        have hsc' : closedn 0 (substl (List.replicate n.length .box) f') = true := by
          apply closedn_substl _ _ _ (cl_replicate_box _)
          simpa using cl_getB (c := 0) hc'.2 rfl
        obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (PSS.substl (pssL_replicate_box _)
          (cl_replicate_box _) (cl_replicate_box _) hb) hsc'
        exact ⟨r, .iotaSing h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃) rfl er, sr, hr⟩
    | caseId hi => rw [hi] at h₃; cases h₃
    | caseFun hi => rw [hi] at h₃; cases h₃
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.iotaSing h₁ h₂ h₃ rfl h₅) hv hp hh hww
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc t' hs' hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := evalS_closed hcl RealizerWF.closed h₂ hc.1
    have hf := cl_mkApps.mp hfc
    have hfn := cl_cunfoldFix hf.1 h₄
    have hac := evalS_closed hcl RealizerWF.closed h₃ hc.2
    have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, hac⟩
    have hC : ∀ {f₀ a₀ : LBTerm}, PSS R lenv lenv' f f₀ → PSS R lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEvalS R defaultFlags lenv' (.app f₀ a₀) v' ∧ PSS R lenv lenv' res v' ∧ HSameS R lenv lenv' res v' := by
      intro f₀ a₀ hf' ha' hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf' hf₀
      obtain ⟨mfix', as', rfl, sd, sas⟩ := ps_fixApps_inv (evalS_ncsS ef) (evalS_spineFixed h₂) sf
      have hf'' := cl_mkApps.mp (evalS_closed hcl' RealizerWF.closed ef hf₀)
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha' ha₀
      have hfx := hf.1
      simp only [closedn] at hfx
      have hfx' := hf''.1
      simp only [closedn] at hfx'
      obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_ps sd hfx hfx' h₄
      have hfn'c := cl_cunfoldFix hf''.1 hfn'
      have h5c' : closedn 0 (.app (mkApps fn' as') a'') = true := by
        simp only [closedn, Bool.and_eq_true]
        exact ⟨cl_mkApps.mpr ⟨hfn'c, hf''.2⟩, evalS_closed hcl' RealizerWF.closed ea ha₀⟩
      obtain ⟨r, er, sr, hr⟩ := ih₃ h5c (.app (PSS.mkApps sas sfn) sa) h5c'
      rw [PSSL.length sas] at hfn'
      exact ⟨r, .fix h₁ ef ea hfn' er, sr, hr⟩
    cases hs' with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_evalS ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_evalS ev, sv, hv⟩
    | lift hct hl hb => exact lift_caseS hE hct hl hb (.fix h₁ h₂ h₃ h₄ h₅)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := evalS_closed hcl' RealizerWF.closed ew hc'.1
      have hsw := PSS.cseVal hc.2 hw'c h₃ sw hw (evalS_idem hRg ew)
      have hf₀ : PSS R lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PSS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.fix h₁ h₂ h₃ h₄ h₅) hv hp hh hww
    | deargC hl hb => exact absurd (const_lam_evalS hl hb h₂) mkApps_fix_ne_lambda
  | @fixValue f mfix idx argsv a av narg fn h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := evalS_closed hcl RealizerWF.closed h₂ hc.1
    have hf := cl_mkApps.mp hfc
    have hC : ∀ {f₀ a₀ : LBTerm}, PSS R lenv lenv' f f₀ → PSS R lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEvalS R defaultFlags lenv' (.app f₀ a₀) v' ∧
          PSS R lenv lenv' (.app (mkApps (.fix mfix idx) argsv) av) v' ∧
          HSameS R lenv lenv' (.app (mkApps (.fix mfix idx) argsv) av) v' := by
      intro f₀ a₀ hf' ha' hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf' hf₀
      obtain ⟨mfix', as', rfl, sd, sas⟩ := ps_fixApps_inv (evalS_ncsS ef) (evalS_spineFixed h₂) sf
      have hf'' := cl_mkApps.mp (evalS_closed hcl' RealizerWF.closed ef hf₀)
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha' ha₀
      have hfx := hf.1
      simp only [closedn] at hfx
      have hfx' := hf''.1
      simp only [closedn] at hfx'
      obtain ⟨fn', hfn', -⟩ := cunfoldFix_ps sd hfx hfx' h₄
      exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← PSSL.length sas]; exact h₅),
        .app (PSS.mkApps sas (.fix sd)) sa, HSameS.mkApps_fix⟩
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_evalS ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_evalS ev, sv, hv⟩
    | lift hct hl hb => exact lift_caseS hE hct hl hb (.fixValue h₁ h₂ h₃ h₄ h₅)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := evalS_closed hcl' RealizerWF.closed ew hc'.1
      have hsw := PSS.cseVal hc.2 hw'c h₃ sw hw (evalS_idem hRg ew)
      have hf₀ : PSS R lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PSS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.fixValue h₁ h₂ h₃ h₄ h₅) hv hp hh hww
    | deargC hl hb => exact absurd (const_lam_evalS hl hb h₂) mkApps_fix_ne_lambda
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    intro hc t' hs hc'
    have hbc := hcl _ _ _ h₁ h₂
    cases hs with
    | const =>
      obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ h₁ h₂
      obtain ⟨r, er, sr, hr⟩ := ih hbc sb (hcl' _ _ _ hl' hb')
      exact ⟨r, .delta hl' hb' er, sr, hr⟩
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.delta h₁ h₂ h₃) hv hp hh hww
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn] at hc
    have hdc := evalS_closed hcl RealizerWF.closed h₂ hc
    have hac := (cl_mkApps.mp hdc).2 _ (List.mem_of_getElem? h₅)
    cases hs with
    | proj hd' =>
      simp only [closedn] at hc'
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd' hc'
      obtain ⟨as', rfl, sas⟩ := ps_ctorApps_inv (evalS_ncsS ev) (evalS_spineFixed h₂) sv
      obtain ⟨a', ha', sa⟩ := sas.get h₅
      have ha'c := (cl_mkApps.mp (evalS_closed hcl' RealizerWF.closed ev hc')).2 _ (List.mem_of_getElem? ha')
      obtain ⟨r, er, sr, hr⟩ := ih₂ hac sa ha'c
      exact ⟨r, .proj h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃)
        (by rw [← PSSL.length sas]; exact h₄) ha' er, sr, hr⟩
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.proj h₁ h₂ h₃ h₄ h₅ h₆) hv hp hh hww
  | projProp h₁ h₂ h₃ ih₁ =>
    intro hc t' hs hc'
    simp only [closedn] at hc
    cases hs with
    | proj hd' =>
      simp only [closedn] at hc'
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd' hc'
      rw [ps_box_inv sv] at ev
      exact ⟨.box, .projProp h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃), .box, HSameS.refl hE.ax _⟩
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.projProp h₁ h₂ h₃) hv hp hh hww
  | @construct ind c mdecl idecl cdecl f args a a₁ h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hC : ∀ {f₀ a₀ : LBTerm}, PSS R lenv lenv' f f₀ → PSS R lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEvalS R defaultFlags lenv' (.app f₀ a₀) v' ∧
          PSS R lenv lenv' (.app (mkApps (.construct ind c []) args) a₁) v' ∧
          HSameS R lenv lenv' (.app (mkApps (.construct ind c []) args) a₁) v' := by
      intro f₀ a₀ hf' ha' hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf' hf₀
      obtain ⟨as', rfl, sas⟩ := ps_ctorApps_inv (evalS_ncsS ef) (evalS_spineFixed h₃) sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha' ha₀
      exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← PSSL.length sas]; exact h₄) ea,
        .app (PSS.mkApps sas (.construct .nil)) sa, HSameS.mkApps_ctor⟩
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_evalS ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_evalS ev, sv, hv⟩
    | lift hct hl hb => exact lift_caseS hE hct hl hb (.construct h₁ h₂ h₃ h₄ h₅)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := evalS_closed hcl' RealizerWF.closed ew hc'.1
      have hsw := PSS.cseVal hc.2 hw'c h₅ sw hw (evalS_idem hRg ew)
      have hf₀ : PSS R lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PSS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.construct h₁ h₂ h₃ h₄ h₅) hv hp hh hww
    | deargC hl hb => exact absurd (const_lam_evalS hl hb h₃) mkApps_ctor_ne_lambda
  | @appCong f f' a a' h₁ h₂ h₃ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hC : ∀ {f₀ a₀ : LBTerm}, PSS R lenv lenv' f f₀ → PSS R lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEvalS R defaultFlags lenv' (.app f₀ a₀) v' ∧ PSS R lenv lenv' (.app f' a') v' ∧
          HSameS R lenv lenv' (.app f' a') v' := by
      intro f₀ a₀ hf' ha' hf₀ ha₀
      obtain ⟨f'', ef, sf, hsf⟩ := ih₁ hc.1 hf' hf₀
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha' ha₀
      obtain ⟨⟨e1, e2, e3, e4, e5, e6⟩, e7⟩ := hsf
      have h₂' := h₂
      rw [e1, e2, e3, e4, e5, e6, ← e7] at h₂'
      exact ⟨_, .appCong ef h₂' ea, .app sf sa, HSameS.app ⟨⟨e1, e2, e3, e4, e5, e6⟩, e7⟩⟩
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_evalS ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_evalS ev, sv, hv⟩
    | lift hct hl hb => exact lift_caseS hE hct hl hb (.appCong h₁ h₂ h₃)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := evalS_closed hcl' RealizerWF.closed ew hc'.1
      have hsw := PSS.cseVal hc.2 hw'c h₃ sw hw (evalS_idem hRg ew)
      have hf₀ : PSS R lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PSS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.appCong h₁ h₂ h₃) hv hp hh hww
    | deargC hl hb =>
      cases const_lam_evalS hl hb h₁
      simp [isLambdaT] at h₂
  | prim =>
    intro _ t' hs _
    rw [ps_prim_inv hs]
    exact ⟨_, .prim, .prim _, HSameS.refl hE.ax _⟩
  | atom ha =>
    rename_i t
    intro _ t' hs _
    cases t with
    | box => rw [ps_box_inv hs]; exact ⟨_, .atom rfl, .box, HSameS.refl hE.ax _⟩
    | lambda na b =>
      rcases ps_lambda_inv' hs with ⟨b', rfl, -⟩ | ⟨na', ind, c, cdecl, e', d'', brs', rfl, -⟩ |
          ⟨rfl, -, -⟩
      · exact ⟨_, .atom rfl, hs, HSameS.lam⟩
      · exact ⟨_, .atom rfl, hs, HSameS.lam⟩
      · exact ⟨_, .atom rfl, hs, HSameS.lam⟩
    | fix ds i =>
      obtain ⟨ds', rfl, sd⟩ := ps_fix_inv hs
      exact ⟨_, .atom rfl, .fix sd,
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [isRAxApp, EraseProof.headOf]⟩⟩
    | construct ind c args =>
      cases args with
      | nil =>
        rw [ps_ctor0_inv hs]
        exact ⟨_, .atom (by rw [hE.lbAtom]; exact ha), .construct .nil, HSameS.refl hE.ax _⟩
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha
  | @axConst c ar g h₁ h₂ h₃ =>
    intro hc t' hs hc'
    cases hs with
    | const => exact ⟨_, .axConst (hE.ax.none h₁) h₂ h₃, .const c, HSameS.refl hE.ax _⟩
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.axConst h₁ h₂ h₃) hv hp hh hww
  | @axPartial f c vs ar g a v h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hC : ∀ {f₀ a₀ : LBTerm}, PSS R lenv lenv' f f₀ → PSS R lenv lenv' a a₀ →
        closedn 0 f₀ = true → closedn 0 a₀ = true →
        ∃ v', LBEvalS R defaultFlags lenv' (.app f₀ a₀) v' ∧
          PSS R lenv lenv' (mkApps (.const c) (vs ++ [v])) v' ∧
          HSameS R lenv lenv' (mkApps (.const c) (vs ++ [v])) v' := by
      intro f₀ a₀ hf' ha' hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf' hf₀
      obtain ⟨vs', rfl, svs⟩ := ps_constApps_inv h₂ (evalS_ncsS ef) (evalS_spineFixed h₁) sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha' ha₀
      refine ⟨_, .axPartial ef (hE.ax.none h₂) h₃ (by rw [← PSSL.length svs]; exact h₄) ea, ?_,
        HSameS.constApps hE.ax _ _⟩
      rw [mkApps_snoc', mkApps_snoc']
      exact .app (PSS.mkApps svs (.const c)) sa
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_evalS ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_evalS ev, sv, hv⟩
    | lift hct hl hb => exact lift_caseS hE hct hl hb (.axPartial h₁ h₂ h₃ h₄ h₅)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := evalS_closed hcl' RealizerWF.closed ew hc'.1
      have hsw := PSS.cseVal hc.2 hw'c h₅ sw hw (evalS_idem hRg ew)
      have hf₀ : PSS R lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PSS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.axPartial h₁ h₂ h₃ h₄ h₅) hv hp hh hww
    | deargC hl hb =>
      have e := const_lam_evalS hl hb h₁
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
  | @axFull f c vs ar g a v r h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hC : ∀ {f₀ a₀ : LBTerm}, PSS R lenv lenv' f f₀ → PSS R lenv lenv' a a₀ →
        closedn 0 f₀ = true → closedn 0 a₀ = true →
        ∃ v', LBEvalS R defaultFlags lenv' (.app f₀ a₀) v' ∧ PSS R lenv lenv' r v' ∧
          HSameS R lenv lenv' r v' := by
      intro f₀ a₀ hf' ha' hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf' hf₀
      obtain ⟨vs', rfl, svs⟩ := ps_constApps_inv h₂ (evalS_ncsS ef) (evalS_spineFixed h₁) sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha' ha₀
      have hd : ∀ w' ∈ vs' ++ [a''], NcsDeep lenv' w' := by
        intro w' hw'
        rcases List.mem_append.mp hw' with hw' | hw'
        · exact NcsDeep.mkApps_args (evalS_ncsDeep ef) w' hw'
        · simp only [List.mem_singleton] at hw'; subst hw'; exact evalS_ncsDeep ea
      obtain ⟨r', hr', sr, hsr⟩ := real_pss hE.ax h₃ h₆ (svs.append (.cons sa .nil)) hd
      exact ⟨r', .axFull ef (hE.ax.none h₂) h₃ (by rw [← PSSL.length svs]; exact h₄) ea hr', sr, hsr⟩
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_evalS ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_evalS ev, sv, hv⟩
    | lift hct hl hb => exact lift_caseS hE hct hl hb (.axFull h₁ h₂ h₃ h₄ h₅ h₆)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := evalS_closed hcl' RealizerWF.closed ew hc'.1
      have hsw := PSS.cseVal hc.2 hw'c h₅ sw hw (evalS_idem hRg ew)
      have hf₀ : PSS R lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PSS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_caseS (.axFull h₁ h₂ h₃ h₄ h₅ h₆) hv hp hh hww
    | deargC hl hb =>
      have e := const_lam_evalS hl hb h₁
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this

/-- **Forward simulation of `PSS` for the strict binary semantics.** -/
theorem ps_evalS (hcl : BodiesClosed lenv) (hcl' : BodiesClosed lenv') (hE : PEnvS lenv lenv')
    (hRg : RGoodS lenv') {t v : LBTerm} (h : LBEvalS RNatS defaultFlags lenv t v) : closedn 0 t = true →
      ∀ {t' : LBTerm}, PSS RNatS lenv lenv' t t' → closedn 0 t' = true →
      ∃ v', LBEvalS RNatS defaultFlags lenv' t' v' ∧ PSS RNatS lenv lenv' v v' ∧ HSameS RNatS lenv lenv' v v' :=
  ps_evalR hcl hcl' hE hRg h

end Middle.LBoxNat
