import Middle.LBoxNat.PEvalS

/-!
# Inversions of `PSS` on strict values

the inversions of `PS` (`Peregrine/PEval.lean`) for `PSS` and `LBEvalS R`: through
`cseVal` they use that a value evaluates only to itself (`FixedS`, `SpineFixed`) in place of
`LBEval.idem`, and the target spines exclude the constants with a body (`ncsS`) in place of all
constants, since a spine of a realised axiom is a value.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS)
open AsmNat (isRAxApp isRAxApp_mkApps mkApps_const_inj)

namespace Middle.LBoxNat

open Middle (HSame HSame.refl mkApps_snoc')
open Middle.PG (CT IdBrs pushB)

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

theorem ps_box_inv' : ∀ {t x : LBTerm}, PSS R lenv lenv' t x → t = .box → x = .box
  | _, _, .box, _ => rfl
  | _, _, .cseVal _ _ hv hp _ _, e => ps_box_inv' hp (by subst e; exact fixedS_box _ hv)
  | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _ _, e | _, _, .letIn _ _, e
  | _, _, .app _ _, e | _, _, .const _, e | _, _, .construct _, e | _, _, .case _ _, e
  | _, _, .proj _, e | _, _, .fix _, e | _, _, .prim _, e | _, _, .lift .., e
  | _, _, .caseId .., e | _, _, .appLet .., e | _, _, .deargC .., e | _, _, .caseFun .., e
  | _, _, .lamCase .., e | _, _, .appCase .., e | _, _, .cseArg .., e | _, _, .enc .., e => by cases e

theorem ps_box_inv {x : LBTerm} (h : PSS R lenv lenv' .box x) : x = .box := ps_box_inv' h rfl

theorem ps_prim_inv' {p : PrimVal} : ∀ {t x : LBTerm}, PSS R lenv lenv' t x → t = .prim p →
    x = .prim p
  | _, _, .prim _, e => e
  | _, _, .cseVal _ _ hv hp _ _, e => ps_prim_inv' hp (by subst e; exact fixedS_prim _ _ hv)
  | _, _, .box, e | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _ _, e
  | _, _, .letIn _ _, e | _, _, .app _ _, e | _, _, .const _, e | _, _, .construct _, e
  | _, _, .case _ _, e | _, _, .proj _, e | _, _, .fix _, e | _, _, .lift .., e
  | _, _, .caseId .., e | _, _, .appLet .., e | _, _, .deargC .., e | _, _, .caseFun .., e
  | _, _, .lamCase .., e | _, _, .appCase .., e | _, _, .cseArg .., e | _, _, .enc .., e => by cases e

theorem ps_prim_inv {p : PrimVal} {x : LBTerm} (h : PSS R lenv lenv' (.prim p) x) : x = .prim p :=
  ps_prim_inv' h rfl

theorem ps_fix_inv' {ds : List (@FixDef LBTerm)} {i : Nat} : ∀ {t x : LBTerm},
    PSS R lenv lenv' t x → t = .fix ds i → ∃ ds', x = .fix ds' i ∧ PSSD R lenv lenv' ds ds'
  | _, _, .fix hd, e => by cases e; exact ⟨_, rfl, hd⟩
  | _, _, .cseVal _ _ hv hp _ _, e => ps_fix_inv' hp (by subst e; exact fixedS_fixT _ _ _ hv)
  | _, _, .box, e | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _ _, e
  | _, _, .letIn _ _, e | _, _, .app _ _, e | _, _, .const _, e | _, _, .construct _, e
  | _, _, .case _ _, e | _, _, .proj _, e | _, _, .prim _, e | _, _, .lift .., e
  | _, _, .caseId .., e | _, _, .appLet .., e | _, _, .deargC .., e | _, _, .caseFun .., e
  | _, _, .lamCase .., e | _, _, .appCase .., e | _, _, .cseArg .., e | _, _, .enc .., e => by cases e

theorem ps_fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm}
    (h : PSS R lenv lenv' (.fix ds i) x) : ∃ ds', x = .fix ds' i ∧ PSSD R lenv lenv' ds ds' :=
  ps_fix_inv' h rfl

theorem ps_ctor0_inv' {ind : InductiveId} {c : Nat} : ∀ {t x : LBTerm}, PSS R lenv lenv' t x →
    t = .construct ind c [] → x = .construct ind c []
  | _, _, .construct hl, e => by cases e; cases hl; rfl
  | _, _, .cseVal _ _ hv hp _ _, e => ps_ctor0_inv' hp (by subst e; exact fixedS_ctorSpine (i := ind) (c := c) [] (by simp) _ hv)
  | _, _, .box, e | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _ _, e
  | _, _, .letIn _ _, e | _, _, .app _ _, e | _, _, .const _, e | _, _, .case _ _, e
  | _, _, .proj _, e | _, _, .fix _, e | _, _, .prim _, e | _, _, .lift .., e
  | _, _, .caseId .., e | _, _, .appLet .., e | _, _, .deargC .., e | _, _, .caseFun .., e
  | _, _, .lamCase .., e | _, _, .appCase .., e | _, _, .cseArg .., e | _, _, .enc .., e => by cases e

theorem ps_ctor0_inv {ind : InductiveId} {c : Nat} {x : LBTerm}
    (h : PSS R lenv lenv' (.construct ind c []) x) : x = .construct ind c [] := ps_ctor0_inv' h rfl

/-- Inversion on a nonempty spine whose source is a value (its prefixes fixed) and whose target
has no head `let`, `case` or constant with a body. -/
theorem ps_spine_inv {h : LBTerm} : ∀ {T x : LBTerm}, PSS R lenv lenv' T x →
    ∀ (init : List LBTerm) (a : LBTerm), T = .app (mkApps h init) a → ncsS lenv' x = true →
      SpineFixed R lenv T →
      ∃ h' as', x = mkApps h' as' ∧ PSS R lenv lenv' h h' ∧ PSSL R lenv lenv' (init ++ [a]) as'
  | _, _, .app (f := f) (f' := f') (a := a₀) (a' := a₀') hf ha, init, a, e, hn, hv => by
    injection e with e1 e2
    rcases List.eq_nil_or_concat init with rfl | ⟨init', b, rfl⟩
    · subst e2
      simp only [mkApps] at e1
      subst e1
      exact ⟨_, [_], rfl, hf, .cons ha .nil⟩
    · obtain ⟨h', as', e3, hh, hl⟩ := ps_spine_inv hf init' b
        (by rw [e1, List.concat_eq_append, mkApps_snoc'])
        (by simpa [ncsS] using hn) hv.2
      subst e2
      refine ⟨h', as' ++ [a₀'], by rw [e3, mkApps_snoc'], hh, ?_⟩
      rw [List.concat_eq_append]
      exact hl.append (.cons ha .nil)
  | _, _, .lift _ hl hb, _, _, _, hn, _ => by rw [ncsS_const_body hl hb] at hn; cases hn
  | _, _, .appLet .., _, _, _, hn, _ => by simp [ncsS] at hn
  | _, _, .deargC _ _ hl' hb' _ _ _, _, _, _, hn, _ => by rw [ncsS_const_body hl' hb'] at hn; cases hn
  | _, _, .appCase .., _, _, _, hn, _ => by simp [ncsS] at hn
  | _, _, .cseArg .., _, _, _, hn, _ => by simp [ncsS] at hn
  | _, _, .cseVal _ _ hv' hp _ _, init, a, e, hn, hv =>
    ps_spine_inv hp init a ((hv.fixed _ hv').trans e) hn (by rw [hv.fixed _ hv']; exact hv)
  | _, _, .box, _, _, e, _, _ | _, _, .bvar _, _, _, e, _, _ | _, _, .fvar _, _, _, e, _, _
  | _, _, .lambda _ _, _, _, e, _, _ | _, _, .letIn _ _, _, _, e, _, _ | _, _, .const _, _, _, e, _, _
  | _, _, .construct _, _, _, e, _, _ | _, _, .case _ _, _, _, e, _, _ | _, _, .proj _, _, _, e, _, _
  | _, _, .fix _, _, _, e, _, _ | _, _, .prim _, _, _, e, _, _ | _, _, .caseId .., _, _, e, _, _
  | _, _, .caseFun .., _, _, e, _, _ | _, _, .lamCase .., _, _, e, _, _ | _, _, .enc .., _, _, e, _, _ => by
    cases e

/-- Inversion on a spine whose source is a value and whose target has no head `let`, `case` or
constant with a body. -/
theorem ps_mkApps_inv {h : LBTerm} (as : List LBTerm) {x : LBTerm} (hn : ncsS lenv' x = true)
    (hv : SpineFixed R lenv (mkApps h as)) (hx : PSS R lenv lenv' (mkApps h as) x) :
    ∃ h' as', x = mkApps h' as' ∧ PSS R lenv lenv' h h' ∧ PSSL R lenv lenv' as as' := by
  rcases List.eq_nil_or_concat as with rfl | ⟨init, a, rfl⟩
  · exact ⟨x, [], rfl, hx, .nil⟩
  · rw [List.concat_eq_append] at hx hv ⊢
    rw [mkApps_snoc'] at hx hv
    exact ps_spine_inv hx init a rfl hn hv

theorem ps_fixApps_inv {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} {x : LBTerm}
    (hn : ncsS lenv' x = true) (hv : SpineFixed R lenv (mkApps (.fix mfix idx) as))
    (h : PSS R lenv lenv' (mkApps (.fix mfix idx) as) x) :
    ∃ mfix' as', x = mkApps (.fix mfix' idx) as' ∧ PSSD R lenv lenv' mfix mfix' ∧
      PSSL R lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := ps_mkApps_inv as hn hv h
  obtain ⟨ds', rfl, hd⟩ := ps_fix_inv hh
  exact ⟨ds', as', rfl, hd, hs⟩

theorem ps_ctorApps_inv {ind : InductiveId} {c : Nat} {as : List LBTerm} {x : LBTerm}
    (hn : ncsS lenv' x = true) (hv : SpineFixed R lenv (mkApps (.construct ind c []) as))
    (h : PSS R lenv lenv' (mkApps (.construct ind c []) as) x) :
    ∃ as', x = mkApps (.construct ind c []) as' ∧ PSSL R lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := ps_mkApps_inv as hn hv h
  rw [ps_ctor0_inv hh]
  exact ⟨as', rfl, hs⟩

theorem fixedS_constAx {L : GlobalDeclarations} {k : Kername} (hk : lookupConst L k = some ⟨none⟩) :
    FixedS R L (.const k) := by
  intro w hw
  cases hw with
  | delta hl hb => rw [hk] at hl; cases hl; cases hb
  | axConst => rfl
  | atom ha => simp [lbAtom] at ha

/-- An axiom is related only to itself. -/
theorem ps_const_inv' {k : Kername} (hk : lookupConst lenv k = some ⟨none⟩) : ∀ {t x : LBTerm},
    PSS R lenv lenv' t x → t = .const k → x = .const k
  | _, _, .const _, e => e
  | _, _, .cseVal _ _ hv hp _ _, e =>
    ps_const_inv' hk hp (by subst e; exact fixedS_constAx hk _ hv)
  | _, _, .box, e | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _ _, e
  | _, _, .letIn _ _, e | _, _, .app _ _, e | _, _, .construct _, e | _, _, .case _ _, e
  | _, _, .proj _, e | _, _, .fix _, e | _, _, .prim _, e | _, _, .lift .., e
  | _, _, .caseId .., e | _, _, .appLet .., e | _, _, .deargC .., e | _, _, .caseFun .., e
  | _, _, .lamCase .., e | _, _, .appCase .., e | _, _, .cseArg .., e | _, _, .enc .., e => by cases e

theorem ps_constApps_inv {k : Kername} (hk : lookupConst lenv k = some ⟨none⟩) {as : List LBTerm}
    {x : LBTerm} (hn : ncsS lenv' x = true) (hv : SpineFixed R lenv (mkApps (.const k) as))
    (h : PSS R lenv lenv' (mkApps (.const k) as) x) :
    ∃ as', x = mkApps (.const k) as' ∧ PSSL R lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := ps_mkApps_inv as hn hv h
  rw [ps_const_inv' hk hh rfl]
  exact ⟨as', rfl, hs⟩

/-! ## Fixpoint unfolding -/

theorem psL_fixSubst {mfix mfix' : List (@FixDef LBTerm)} (hd : PSSD R lenv lenv' mfix mfix') :
    ∀ l : List Nat, PSSL R lenv lenv' (l.map fun i => LBTerm.fix mfix i)
      (l.map fun i => LBTerm.fix mfix' i)
  | [] => .nil
  | _ :: l => .cons (.fix hd) (psL_fixSubst hd l)

theorem cunfoldFix_ps {mfix mfix' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : PSSD R lenv lenv' mfix mfix') (hc : closednD (0 + mfix.length) mfix = true)
    (hc' : closednD (0 + mfix'.length) mfix' = true)
    (h : cunfoldFix mfix idx = some (n, fn)) :
    ∃ fn', cunfoldFix mfix' idx = some (n, fn') ∧ PSS R lenv lenv' fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  refine ⟨substl (fixSubst mfix') b', by simp [cunfoldFix, hb'], ?_⟩
  refine PSS.substl ?_ ?_ ?_ hs
  · simp only [fixSubst, ← PSSD.length hd]; exact psL_fixSubst hd _
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc'

theorem ps_lambda_inv'' : ∀ {t x : LBTerm}, PSS R lenv lenv' t x → ∀ {na : BinderName} {b : LBTerm},
    t = .lambda na b →
    (∃ b', x = .lambda na b' ∧ PSS R lenv lenv' b b' ∧ isLimbs na = false) ∨
    (∃ na' ind c cdecl e' d'' brs', x = .lambda na' (.case (ind, 0) d'' brs') ∧ isLimbs na = false ∧
      ctorIsPropParsDecl lenv ind c = some (false, 0, cdecl) ∧ cdecl.nargs = 0 ∧
      brs'[c]? = some ([], e') ∧ PSS R lenv lenv' b e' ∧ closedn 0 d'' = true ∧
      LBEvalS R defaultFlags lenv' d'' (.construct ind c [])) ∨
    (x = .lambda na b ∧ encLit? (.lambda na b) ≠ none ∧ closedn 0 (.lambda na b) = true)
  | _, _, .lambda hb hl, _, _, e => by cases e; exact .inl ⟨_, rfl, hb, hl⟩
  | _, _, .lamCase hl hc hn hb he hd hev, _, _, e => by
    cases e; exact .inr (.inl ⟨_, _, _, _, _, _, _, rfl, hl, hc, hn, hb, he, hd, hev⟩)
  | _, _, .enc he hc, _, _, e => by cases e; exact .inr (.inr ⟨rfl, he, hc⟩)
  | _, _, .cseVal _ _ hv hp _ _, _, _, e => ps_lambda_inv'' hp (by subst e; exact fixedS_lambda _ _ _ hv)
  | _, _, .box, _, _, e | _, _, .bvar _, _, _, e | _, _, .fvar _, _, _, e
  | _, _, .letIn _ _, _, _, e | _, _, .app _ _, _, _, e | _, _, .const _, _, _, e
  | _, _, .construct _, _, _, e | _, _, .case _ _, _, _, e | _, _, .proj _, _, _, e
  | _, _, .fix _, _, _, e | _, _, .prim _, _, _, e | _, _, .lift .., _, _, e
  | _, _, .caseId .., _, _, e | _, _, .appLet .., _, _, e | _, _, .deargC .., _, _, e
  | _, _, .caseFun .., _, _, e | _, _, .appCase .., _, _, e | _, _, .cseArg .., _, _, e => by cases e

/-- Inversion on a λ: a congruence, or the value of `caseFun` (`lamCase`). -/
theorem ps_lambda_inv' {na : BinderName} {b x : LBTerm} (h : PSS R lenv lenv' (.lambda na b) x) :
    (∃ b', x = .lambda na b' ∧ PSS R lenv lenv' b b' ∧ isLimbs na = false) ∨
    (∃ na' ind c cdecl e' d'' brs', x = .lambda na' (.case (ind, 0) d'' brs') ∧ isLimbs na = false ∧
      ctorIsPropParsDecl lenv ind c = some (false, 0, cdecl) ∧ cdecl.nargs = 0 ∧
      brs'[c]? = some ([], e') ∧ PSS R lenv lenv' b e' ∧ closedn 0 d'' = true ∧
      LBEvalS R defaultFlags lenv' d'' (.construct ind c [])) ∨
    (x = .lambda na b ∧ encLit? (.lambda na b) ≠ none ∧ closedn 0 (.lambda na b) = true) := ps_lambda_inv'' h rfl

/-- The case of the rule `cseVal` in the simulation: the target is the value of the source. -/
theorem cse_caseS {t v v₀ w : LBTerm} (D : LBEvalS R defaultFlags lenv t v)
    (hv : LBEvalS R defaultFlags lenv t v₀) (hp : PSS R lenv lenv' v₀ w)
    (hh : HSameS R lenv lenv' v₀ w) (hww : LBEvalS R defaultFlags lenv' w w) :
    ∃ v', LBEvalS R defaultFlags lenv' w v' ∧ PSS R lenv lenv' v v' ∧
      HSameS R lenv lenv' v v' := by
  obtain rfl := AsmNat.LBEvalD.deterministic D.toD hv.toD
  exact ⟨w, hww, hp, hh⟩

/-- A value that the strict realizer decodes is related only to itself. -/
theorem PSS.decS_eq {w w' : LBTerm} {x : Nat} (h : PSS R lenv lenv' w w') (hx : decS w = some x) :
    w' = w := by
  rcases decS_some hx with ⟨b, rfl⟩ | ⟨na, b, rfl, he⟩
  · exact ps_prim_inv h
  · have hl := encLit_isLimbs (b := b) (by rw [he]; simp)
    rcases ps_lambda_inv' h with ⟨b', -, -, hl'⟩ | ⟨_, _, _, _, _, _, _, -, hl', _⟩ | ⟨rfl, -, -⟩
    · rw [hl] at hl'; cases hl'
    · rw [hl] at hl'; cases hl'
    · rfl

end Middle.LBoxNat
