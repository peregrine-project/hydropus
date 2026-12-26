import NaturalModel.EraseSim2.StrictE
import MetaleanExt.Compat.Typing.Inversion

/-!
# The term lemma over `let`-contexts

`erases_orelD`, by induction on `Erases`. A `let` is related when its bound value is in `LValL`,
at the top level (any bound value, `or_letL_top`), or when its local occurs strictly in the
emitted body (`SApp`, any bound value, `or_letS` with `rightStrict_of_erases`).
-/

namespace NaturalModel.EraseSim2

open Lean EraseProof NaturalModel.EraseSim NaturalModel.SetModel.Real NaturalModel.Asm
open Metalean (Defeq)

section Main
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo} {σ : EvalEnv} {lenv : GlobalDeclarations} {Ep : ErParams ζ}
  {fl : WcbvFlags}

/-- **The term lemma over contexts with `let`-bound locals.** At the top level (`top₀ = true`, for
the main term) a `let`-bound value may compute: the right instance of its translation terminates
(`htop`, from the typing of the translation, `asm_closed`). -/
theorem erases_orelD (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hc : Ep.Closed) (hE : EpLift Ep)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
      ∃ v, ci = .defnInfo v)
    (O : ErasesSim2Open E B lps σ lenv Ep fl) (top₀ : Bool)
    (htop : top₀ = true → ∀ (v T : Metalean.Expr ζ lps.length 0), E[.nil] ⊢ v : T →
      ∃ w, LBEval fl lenv (erG Ep v) w)
    (hcst : ∀ {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl)),
      ∃ w, LBEval fl lenv (Ep.cst η) w) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Expr} {tb : LBTerm}
    (h : Erases E B lps σ Γ Δ e tb) (hG : ∀ k, HasConst k tb → GoodK2 fl B lenv Ep k)
    (hd : ErasesDeps E B σ lenv tb) (hp : PBL lenv top₀ tb) (hcore : coreL tb = true) :
    ∀ (Δ' : MLCtx ζ lps.length n), LetCtx Δ' → Δ'.length = Δ.length →
      ∀ Γ' t, TrM E B lps Γ' Δ' e t → (top₀ = true → n = 0 ∧ ∃ T, E[Γ'] ⊢ t : T) →
        ORelD2 fl lenv Ep top₀ Δ' tb t := by
  refine Erases.rec
    (motive_1 := fun {n} Γ Δ e tb _ => Erases E B lps σ Γ Δ e tb →
      (∀ k, HasConst k tb → GoodK2 fl B lenv Ep k) → ErasesDeps E B σ lenv tb →
      ∀ topf : Bool, PBL lenv topf tb → (topf = true → top₀ = true) → coreL tb = true →
      ∀ (Δ' : MLCtx ζ lps.length n), LetCtx Δ' → Δ'.length = Δ.length →
      ∀ Γ' t, TrM E B lps Γ' Δ' e t → (topf = true → n = 0 ∧ ∃ T, E[Γ'] ⊢ t : T) →
        ORelD2 fl lenv Ep topf Δ' tb t)
    (motive_2 := fun _ _ _ _ _ _ => True)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h h hG hd top₀ hp
    (fun h => h) hcore
  case done | alam | intro => intros; trivial
  case bvar =>
    intro n Γ Δ i _ _ _ topf _ _ _ Δ' hΔ' hlen Γ' t ht _
    have hf := trM_bvar_inv ht
    have hi := findB_lt hf
    refine ⟨by simp [closedn]; omega, fun k σl σr hσ => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := STop.sd hσ
    rw [substl_bvar σl i (fun t ht => (h₂ t ht).1) (by omega)]
    exact h₅ i t (by omega) hf
  case fvar =>
    intro n Γ Δ x _ _ _ _ _ _ _ Δ' hΔ' hlen Γ' t ht _
    have := trM_fvar_inv ht
    rw [LetCtx.findF x hΔ'] at this
    cases this
  case lam =>
    intro n Γ Δ A A' b b' x bi _ _ hEb ih _ hG hd topf hp htop' hcore Δ' hΔ' hlen Γ' t ht hty
    obtain ⟨A₀, b₀, rfl, hb⟩ := trM_lam_inv ht
    cases hd with
    | lambda hd' =>
      have ih' := ih hEb (fun k hk => hG k hk) hd' false hp.lambda_inv (fun h => by cases h) hcore
        (Δ'.pushLam none) hΔ'.pushLam (by simp [MLCtx.pushLam, hlen]) _ _ hb (fun h => by cases h)
      refine ⟨by simpa [closedn, MLCtx.pushLam] using ih'.1, ?_⟩
      rw [erG_lam]
      exact or_lam (STop.ok topf Δ') (fun hσ hj hva hwa hva' hwa' hr =>
        STop_false.mpr (SD.push hE (STop.sd hσ) hj hva hwa hva' hwa' hr)) ih'.2
  case letE =>
    intro n Γ Δ v v₀ v' b b' x T nd _ _ hEv hEb ihv ihb _ hG hd topf hp htop' hcore Δ' hΔ' hlen Γ' t
      ht hty
    obtain ⟨T', v'', b'', rfl, hv, hb⟩ := trM_letE_inv ht
    simp only [coreL, Bool.and_eq_true] at hcore
    obtain ⟨hlv, hpv, hpb⟩ := hp.letIn_inv
    have hinv : topf = true → n = 0 ∧ (∃ T, E[Γ'] ⊢ v'' : T) ∧ (∃ T, E[Γ'] ⊢ b'' : T) := by
      intro h
      obtain ⟨hn, T₀, hT⟩ := hty h
      subst hn
      obtain ⟨r, _, hv', hb', _⟩ := Metalean.Defeq.letE_inv hT
      rw [Metalean.Expr.inst_wk] at hb'
      exact ⟨rfl, ⟨_, hv'⟩, ⟨_, hb'⟩⟩
    cases hd with
    | letIn hdv hdb =>
      have ihv' := ihv hEv (fun k hk => hG k (.inl hk)) hdv topf hpv htop' hcore.1 Δ' hΔ' hlen _ _ hv
        (fun h => ⟨(hinv h).1, (hinv h).2.1⟩)
      have ihb' := ihb hEb (fun k hk => hG k (.inr hk)) hdb topf hpb htop' hcore.2
        ((none, .vlet v'') :: Δ') (hΔ'.cons _) (by simp [hlen]) _ _ hb
        (fun h => ⟨(hinv h).1, (hinv h).2.2⟩)
      refine ⟨by simp only [closedn, Bool.and_eq_true]; exact ⟨ihv'.1, by simpa using ihb'.1⟩, ?_⟩
      rw [erG_letE_wk]
      cases topf with
      | false =>
        rcases hlv with h | hl | hs | ⟨kc, rfl⟩
        · cases h
        · exact or_letL hcl hfl (STop.ok false Δ') ihv'.1
            (fun hσ => lvalL_term hfl (STop.ok false Δ') hl ihv'.1 hσ)
            (fun hσ hva hva' hr => STop_false.mpr (SD.letE (STop_false.mp hσ) hva hva' hr))
            ihv'.2 ihb'.2
        · exact or_letS hcl hfl (STop.ok false Δ') ihv'.1
            (rightStrict_of_erases henv hsub hinjB hdefs Ep O.ctorStrict hEb hdb hcore.2 0 hs rfl hb)
            (fun hσ hva hva' hr => STop_false.mpr (SD.letE (STop_false.mp hσ) hva hva' hr))
            ihv'.2 ihb'.2
        · -- a constant: it evaluates, since its erasure parameter does (`hcst`) and `GoodK2`
          cases hdv with
          | @const c ci cb hci hlk _ _ =>
            obtain ⟨dv, rfl⟩ := hdefs c ci hci (by rw [hlk]; rfl)
            obtain ⟨η, hB, -⟩ := henv.lookup_def (Extend.findDecl_sub hsub hci)
            have hcr := hG _ (.inl rfl) c η rfl hB
            obtain ⟨w, hw⟩ := hcst η
            obtain ⟨i, hi⟩ := lbevalN_of_lbeval hfl hw
            obtain ⟨va, hva, -⟩ := hcr i i (Nat.le_refl _) w hi
            exact or_letL hcl hfl (STop.ok false Δ') ihv'.1
              (fun {k σl σr} _ => ⟨va, by rw [substl_closed σl _ rfl]; exact hva⟩)
              (fun hσ hva hva' hr => STop_false.mpr (SD.letE (STop_false.mp hσ) hva hva' hr))
              ihv'.2 ihb'.2
      | true =>
        obtain ⟨hn, ⟨T₀, hT⟩, -⟩ := hinv rfl
        subst hn
        have hΓ : Γ' = .nil := by cases Γ'; rfl
        subst hΓ
        obtain ⟨w0, hw0⟩ := htop (htop' rfl) v'' T₀ hT
        refine or_letL_top hcl hfl (STop.ok true Δ') (fun hσ => STop_true.mpr (STop_true.mp hσ))
          ihv'.1 (fun {k σl σr} hσ => ⟨w0, ?_⟩)
          (fun hσ hva hva' hcr => STop_true.mpr fun k' => SD.letE (STop_true.mp hσ k') hva hva' (hcr k'))
          ihv'.2 ihb'.2
        have hr : σr = [] := List.eq_nil_of_length_eq_zero (STop.sd hσ).2.2.1
        subst hr
        simpa [substl] using hw0
  case app =>
    intro f n Γ Δ f' a a' hns hf ha ihf iha _ hG hd topf hp htop' hcore Δ' hΔ' hlen Γ' t ht hty
    simp only [coreL, Bool.and_eq_true, Bool.not_eq_true'] at hcore
    by_cases hsh : SpecialHead B f
    · exfalso
      obtain ⟨c, us, b, hfn, hB, hsp⟩ := hsh
      cases hd with
      | app hdf _ =>
        have hsf : spineOK f' = true := spineOK_of_coreL hcore.1.2
        have := spine_box' henv hsub hinjB hdefs hf c us hfn hns hsf hdf b hB hsp
        subst this
        simp [isBoxT] at hcore
    · obtain ⟨tf, ta, rfl, htf, hta⟩ := trM_app_inv hsh ht
      cases hd with
      | app hdf hda =>
        have ihf' := ihf hf (fun k hk => hG k (.inl hk)) hdf topf hp.app_inv.1 htop' hcore.1.2 Δ' hΔ'
          hlen _ _ htf (fun h => by
            obtain ⟨hn, T₀, hT⟩ := hty h
            obtain ⟨_, _, hf', -, -⟩ := Metalean.Defeq.app_inv hT
            exact ⟨hn, _, hf'⟩)
        have iha' := iha ha (fun k hk => hG k (.inr hk)) hda false hp.app_inv.2 (fun h => by cases h)
          hcore.2 Δ' hΔ' hlen _ _ hta (fun h => by cases h)
        refine ⟨by simp only [closedn, Bool.and_eq_true]; exact ⟨ihf'.1, iha'.1⟩, ?_⟩
        rw [erG_app]
        exact or_app hcl hfl (STop.ok topf Δ') ihf'.1 iha'.1 (erG_closed hc _) (erG_closed hc _) ihf'.2
          (or_top_of_false iha'.2)
  case const =>
    intro c n Γ Δ us h₁ h₂ h₃ _ hG hd _ _ _ _ Δ' hΔ' hlen Γ' t ht _
    have ht0 := ht
    generalize he : Expr.const c us = e at ht
    cases ht with
    | @const _ _ _ _ _ kind nl η ls hB _ =>
      cases he
      refine ⟨rfl, ?_⟩
      show OR fl lenv _ _ (Ep.cst η)
      exact or_closed rfl (hc.cst η) (hG _ rfl c η rfl hB)
    | special hB hsp _ _ _ =>
      have hfn := congrArg Expr.getAppFn he
      rw [mkAppN_const_getAppFn] at hfn
      simp only [Expr.getAppFn, Expr.const.injEq] at hfn
      obtain ⟨rfl, rfl⟩ := hfn
      exact (const_not_special henv hsub hinjB hdefs hB hsp hd).elim
    | _ => cases he
  case fixVar => intros; rename_i hc _ _ _ _ _ _ _; simp [coreL] at hc
  case constFix => intros; rename_i hc _ _ _ _ _ _ _; simp [coreL] at hc
  case ctor =>
    intro c cv iid n Γ Δ us as as' h₁ h₂ h₃ h₄ h₅ h₆ ih _ hG hd topf hp htop' hcore Δ' hΔ' hlen Γ' t
      ht _
    exact ORelD.toD2 (O.ctor h₁ h₂ h₃ h₄ h₅ hΔ' (fun i a a' ha ha' hda hpa hca Γ'' ta hta =>
      (ih i a a' ha ha' (h₆ i a a' ha ha')
        (fun k hk => hG k (hasConst_mkApps_arg _ _ _ (List.mem_of_getElem? ha') hk)) hda false hpa
        (fun h => by cases h) hca Δ' hΔ' hlen Γ'' ta hta (fun h => by cases h)).toD)
      hd hp hcore ht)
  case cases =>
    intros; rename_i hc _ _ _ _ _ _ _
    have := coreL_mkApps_head hc
    simp [coreL] at this
  case casesReduced =>
    intros; rename_i hE _ _ _ _ _ hc Δ' hΔ' hlen Γ' t ht _
    exact ORelD.toD2 (O.casesReduced hE ⟨_, _, _, mkAppN_const_getAppFn _ _ _, ‹_›⟩ hΔ' hlen ht hc)
  case eta =>
    intro c us e' n Γ Δ t as h₁ hE' _ _ _ _ _ _ _ hc Δ' hΔ' hlen Γ' t' ht _
    exact ORelD.toD2 (O.eta h₁ hE' hΔ' hlen ht hc)
  case proj => intros; rename_i hc _ _ _ _ _ _ _; simp [coreL] at hc
  case litZero =>
    intros; rename_i h₁ _ _ _ _ _ _ _ Δ' hΔ' hlen Γ' t ht _
    obtain ⟨ηNat, hB, rfl⟩ := trM_lit_inv' ht
    refine ⟨rfl, ?_⟩
    show OR fl lenv _ _ (Ep.ctor ηNat 0 0 List.nil)
    rw [(O.lit ηNat _ hB h₁).1]
    exact or_ctor _ _
  case litSucc =>
    intros; rename_i h₁ hE ih _ hG hd topf hp htop' hcore Δ' hΔ' hlen Γ' t ht _
    obtain ⟨ηNat, hB, rfl⟩ := trM_lit_inv' ht
    have ht' := trM_lit_pred ht
    simp only [coreL, Bool.and_eq_true] at hcore
    cases hd with
    | app _ hda =>
      have ih' := ih hE (fun k hk => hG k (.inr hk)) hda false hp.app_inv.2 (fun h => by cases h)
        hcore.2 Δ' hΔ' hlen _ _ ht' (fun h => by cases h)
      refine ⟨by simp only [closedn, Bool.and_eq_true]; exact ⟨rfl, ih'.1⟩, ?_⟩
      show OR fl lenv _ _ (Ep.ctor ηNat 0 1 (List.nil ++ List.cons (erG Ep (natLitM ηNat _)) List.nil))
      rw [List.nil_append, (O.lit ηNat _ hB h₁).2]
      exact or_app hcl hfl (STop.ok topf Δ') rfl ih'.1 rfl (erG_closed hc _) (or_ctor _ _)
        (or_top_of_false ih'.2)
  case quotMk =>
    intro c qv n Γ Δ a a' us α r extra extra' h₁ h₂ hEa hlx hEx iha ihx _ hG hd topf hp htop' hcore
      Δ' hΔ' hlen Γ' t ht hty
    obtain ⟨η, hB⟩ := henv.lookup_quot (Extend.findDecl_sub hsub h₁)
    rw [h₂] at hB
    obtain ⟨u, α', r', a₀, rest, rfl, hta, hlr, htx⟩ := trM_quotMk_inv hB ht
    have hpa := PBL.mkApps_inv hp
    have iha' := iha hEa (fun k hk => hG k (hasConst_mkApps_head _ _ hk))
      (deps_mkApps_head hd) topf hpa.1 htop' (coreL_mkApps_head hcore) Δ' hΔ' hlen _ _ hta
      (fun h => by
        obtain ⟨hn, T₀, hT⟩ := hty h
        obtain ⟨T₁, hT₁⟩ := typed_appList_head rest hT
        obtain ⟨_, _, _, _, _, ha, _⟩ := Metalean.Defeq.quotMk_prem hT₁
        exact ⟨hn, _, Metalean.Defeq.right ha⟩)
    have hF := spine_args hcl hc (Δ := Δ') hlx hlr (fun i x x' hx hx' Γ'' t'' ht'' =>
      (ihx i x x' hx hx' (hEx i x x' hx hx')
        (fun k hk => hG k (hasConst_mkApps_arg _ _ _ (List.mem_of_getElem? hx') hk))
        (deps_mkApps_args hd _ (List.mem_of_getElem? hx')) false (hpa.2 _ (List.mem_of_getElem? hx'))
        (fun h => by cases h) (coreL_mkApps_args hcore _ (List.mem_of_getElem? hx')) Δ' hΔ' hlen Γ'' t''
        ht'' (fun h => by cases h)).toD) htx
    refine ⟨cl_mkApps.mpr ⟨iha'.1, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ((List.forall₂_iff_get.mp hF).2 i hi (by rw [← hF.length_eq]; exact hi)).1
    · rw [erG_appList]
      exact or_mkApps hcl hfl (STop.ok topf Δ')
        (hF.imp fun _ _ hx => ⟨hx.1, hx.2.1, or_mono (fun hσ => STop.sd hσ) hx.2.2⟩)
        iha'.1 (erG_closed hc _) iha'.2
  case quotLift =>
    intro c qv n Γ Δ f f' q q' us α r β hh extra extra' h₁ h₂ hEf hEq hlx hEx ihf ihq ihx _ hG hd topf
      hp htop' hcore Δ' hΔ' hlen Γ' t ht hty
    obtain ⟨η, hB⟩ := henv.lookup_quot (Extend.findDecl_sub hsub h₁)
    rw [h₂] at hB
    obtain ⟨u, v, α', r', β', f₀, h₀, q₀, rest, rfl, htf, htq, hlr, htx⟩ := trM_quotLift_inv hB ht
    have hpa := PBL.mkApps_inv hp
    have ihf' := ihf hEf (fun k hk => hG k (hasConst_mkApps_head _ _ hk))
      (deps_mkApps_head hd) topf hpa.1 htop' (coreL_mkApps_head hcore) Δ' hΔ' hlen _ _ htf
      (fun h => by
        obtain ⟨hn, T₀, hT⟩ := hty h
        obtain ⟨T₁, hT₁⟩ := typed_appList_head rest hT
        obtain ⟨_, _, _, _, _, _, _, _, _, hf₁, _⟩ := Metalean.Defeq.quotLift_prem hT₁
        exact ⟨hn, _, Metalean.Defeq.right hf₁⟩)
    have hmq : q' ∈ q' :: extra' := List.mem_cons_self
    have ihq' := ihq hEq (fun k hk => hG k (hasConst_mkApps_arg _ _ _ hmq hk))
      (deps_mkApps_args hd _ hmq) false (hpa.2 _ hmq) (fun h => by cases h)
      (coreL_mkApps_args hcore _ hmq) Δ' hΔ' hlen _ _ htq (fun h => by cases h)
    have hF := spine_args hcl hc (Δ := Δ') hlx hlr (fun i x x' hx hx' Γ'' t'' ht'' =>
      (ihx i x x' hx hx' (hEx i x x' hx hx')
        (fun k hk => hG k (hasConst_mkApps_arg _ _ _ (List.mem_cons_of_mem _ (List.mem_of_getElem? hx')) hk))
        (deps_mkApps_args hd _ (List.mem_cons_of_mem _ (List.mem_of_getElem? hx'))) false
        (hpa.2 _ (List.mem_cons_of_mem _ (List.mem_of_getElem? hx'))) (fun h => by cases h)
        (coreL_mkApps_args hcore _ (List.mem_cons_of_mem _ (List.mem_of_getElem? hx'))) Δ' hΔ' hlen
        Γ'' t'' ht'' (fun h => by cases h)).toD) htx
    have hF' : List.Forall₂ (fun a b => closedn Δ'.length a = true ∧ closedn n b = true ∧
        OR fl lenv (STop fl lenv Ep topf Δ') a b) (q' :: extra') (erG Ep q₀ :: rest.map (erG Ep)) :=
      .cons ⟨ihq'.1, erG_closed hc _, or_top_of_false ihq'.2⟩
        (hF.imp fun _ _ hx => ⟨hx.1, hx.2.1, or_mono (fun hσ => STop.sd hσ) hx.2.2⟩)
    refine ⟨cl_mkApps.mpr ⟨ihf'.1, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ((List.forall₂_iff_get.mp hF').2 i hi (by rw [← hF'.length_eq]; exact hi)).1
    · rw [erG_appList]
      exact or_mkApps hcl hfl (STop.ok topf Δ') hF' ihf'.1 (erG_closed hc _) ihf'.2
  case recLet =>
    intro c rv us minors F n Γ Δ maj maj' ps ms mins is extra mins' is' extra' h₁
    intros; rename_i hE _ _ _ _ _ hc Δ' hΔ' hlen Γ' t ht _
    exact ORelD.toD2 (O.recr hE ⟨_, _, _, mkAppN_const_getAppFn _ _ _, h₁⟩ hΔ' hlen ht hc)
  case recFix =>
    intro c rv us minors F n Γ Δ maj maj' ps ms mins is extra ws is' extra' h₁
    intros; rename_i hE _ _ _ _ _ hc Δ' hΔ' hlen Γ' t ht _
    exact ORelD.toD2 (O.recr hE ⟨_, _, _, mkAppN_const_getAppFn _ _ _, h₁⟩ hΔ' hlen ht hc)
  case mdata =>
    intro n Γ Δ e e' d h₁ ih _ hG hd topf hp htop' hcore Δ' hΔ' hlen Γ' t ht hty
    exact ih h₁ hG hd topf hp htop' hcore Δ' hΔ' hlen _ _ (trM_mdata_inv ht) hty
  case box =>
    intro n Γ Δ e _ _ _ _ _ _ _ _ Δ' hΔ' hlen Γ' t ht _
    exact ⟨rfl, or_box _⟩


end Main

end NaturalModel.EraseSim2
