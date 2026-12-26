import NaturalModel.EraseSim2.TermsD
import NaturalModel.EraseSim2.Strict
import NaturalModel.EraseSim2.CtorD

/-!
# Strict `let`-bound locals, from the emitted program to the translation

`SApp t` (`Pbl.lean`): the innermost bound variable of the emitted λ□ term `t` occurs at a strict
position of applications, entering an argument only below a head other than a constructor, `case`,
`let` or fixpoint (decidable on the emitted program). `rightStrict_of_erases`: if the emitted erasure of a
Lean term has this property, every Metalean translation of the term, in a context whose innermost
entry is the `let`-bound `v`, erases to a term with `erG v` (which `erG` inlines) at a strict
occurrence (`StrictAt`). With `or_letS` this gives the `let` case of the relation for a computing
bound value whose local is used strictly.
-/

namespace NaturalModel.EraseSim2

open Lean EraseProof NaturalModel.EraseSim NaturalModel.SetModel.Real NaturalModel.Asm

variable {lenv : GlobalDeclarations}

theorem StrictAt.trans {a b c : LBTerm} (h₁ : StrictAt a b) (h₂ : StrictAt b c) : StrictAt a c := by
  induction h₂ with
  | here => exact h₁
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | letV _ ih => exact .letV ih
  | caseD _ ih => exact .caseD ih
  | projD _ ih => exact .projD ih

theorem coreL_recLets : ∀ (d : Nat) (l : List (LBTerm × Erasure.RecMinor)) (b : LBTerm),
    coreL (recLets d l b) = true → coreL b = true
  | _, [], _, h => h
  | d, (_, _) :: l, b, h => by
    simp only [recLets, coreL, Bool.and_eq_true] at h
    exact coreL_recLets (d + 1) l b h.2

theorem SApp.mkApps_inv {j : Nat} {h : LBTerm} :
    ∀ {l : List LBTerm}, SApp lenv j (mkApps h l) → SApp lenv j h ∨ ∃ a ∈ l, SApp lenv j a := by
  intro l
  induction l using es_rev_ind with
  | hnil => intro hs; exact .inl hs
  | hsnoc l z ih =>
    intro hs
    rw [es_mkApps_snoc] at hs
    cases hs with
    | appL hs =>
      rcases ih hs with h | ⟨a, ha, hs⟩
      · exact .inl h
      · exact .inr ⟨a, by simp [ha], hs⟩
    | appR _ hs => exact .inr ⟨z, by simp, hs⟩

theorem SApp.mkApps_inv' {j : Nat} {h : LBTerm} :
    ∀ {l : List LBTerm}, SApp lenv j (mkApps h l) → SApp lenv j h ∨
      ∃ i a, l[i]? = some a ∧ SApp lenv j a ∧ AppROK lenv (mkApps h (l.take i)) := by
  intro l
  induction l using es_rev_ind with
  | hnil => intro hs; exact .inl hs
  | hsnoc l z ih =>
    intro hs
    rw [es_mkApps_snoc] at hs
    cases hs with
    | appL hs =>
      rcases ih hs with h | ⟨i, a, ha, hs, hc⟩
      · exact .inl h
      · have hi := (List.getElem?_eq_some_iff.mp ha).1
        refine .inr ⟨i, a, by rw [List.getElem?_append_left hi]; exact ha, hs, ?_⟩
        rw [List.take_append_of_le_length hi.le]
        exact hc
    | appR hc hs => exact .inr ⟨l.length, z, by simp, hs, by simpa using hc⟩

theorem StrictAt.mkApps_head {e h : LBTerm} (hs : StrictAt e h) :
    ∀ (l : List LBTerm), StrictAt e (mkApps h l) := by
  intro l
  induction l using es_rev_ind with
  | hnil => exact hs
  | hsnoc l z ih => rw [es_mkApps_snoc]; exact .appL ih

theorem StrictAt.mkApps_arg {e h a : LBTerm} (hs : StrictAt e a) :
    ∀ (l : List LBTerm), a ∈ l → StrictAt e (mkApps h l) := by
  intro l
  induction l using es_rev_ind with
  | hnil => intro ha; cases ha
  | hsnoc l z ih =>
    intro ha
    rw [es_mkApps_snoc]
    rcases List.mem_append.mp ha with ha | ha
    · exact .appL (ih ha)
    · rw [List.mem_singleton] at ha; subst ha; exact .appR hs

theorem headOf_recLets : ∀ (d : Nat) (l : List (LBTerm × Erasure.RecMinor)) (b : LBTerm),
    headOf (recLets d l b) = headOf b ∨ ∃ na v c, headOf (recLets d l b) = .letIn na v c
  | _, [], _ => .inl rfl
  | _, (_, _) :: _, _ => .inr ⟨_, _, _, rfl⟩

theorem substl_fix_shape {j : Nat} :
    ∀ (σ : List LBTerm) (defs : List (@FixDef LBTerm)), ∃ defs', substl σ (.fix defs j) = .fix defs' j
  | [], defs => ⟨defs, rfl⟩
  | a :: σ, defs => by
    show ∃ defs', substl σ (csubst a 0 (.fix defs j)) = _
    simp only [csubst]
    exact substl_fix_shape σ _

theorem etaSpine?_lam {σ : EvalEnv} {c : Name} {us : List Level} {as : List Expr} {e' : Expr}
    (h : σ.etaSpine? c us as = some e') : ∃ x A b bi, e' = .lam x A b bi := by
  unfold EvalEnv.etaSpine? at h
  split at h
  · rename_i ci ar _ _
    split at h
    · rename_i hlt
      obtain ⟨ty, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k, hk⟩ : ∃ k, ar - as.length = k + 1 := ⟨ar - as.length - 1, by omega⟩
      rw [hk] at h
      cases ty with
      | forallE n d b bi =>
        simp only [lamsOf, Option.map_eq_some_iff] at h
        obtain ⟨_, -, rfl⟩ := h
        exact ⟨_, _, _, _, rfl⟩
      | _ => simp [lamsOf] at h
    · cases h
  · cases h

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo} {σ : EvalEnv} {lenv : GlobalDeclarations}

theorem erases_lam_shape {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Expr} {bi : BinderInfo} {tb : LBTerm}
    (h : Erases E B lps σ Γ Δ (.lam x A b bi) tb) : (∃ na b', tb = .lambda na b') ∨ tb = .box := by
  generalize he : Expr.lam x A b bi = e at h
  cases h with
  | lam => exact .inl ⟨_, _, rfl⟩
  | box => exact .inr rfl
  | ctor => exact absurd he.symm mkAppN_ne_lam
  | cases => exact absurd he.symm mkAppN_ne_lam
  | casesReduced => exact absurd he.symm mkAppN_ne_lam
  | eta => exact absurd he.symm mkAppN_ne_lam
  | quotMk => exact absurd he.symm mkAppN_ne_lam
  | quotLift => exact absurd he.symm mkAppN_ne_lam
  | recLet => exact absurd he.symm mkAppN_ne_lam
  | recFix => exact absurd he.symm mkAppN_ne_lam
  | _ => cases he

theorem mkAppN_ne_lit {c : Name} {us : List Level} {as : List Expr} {l : Literal} :
    mkAppN (.const c us) as.toArray ≠ .lit l := by
  intro h
  have := mkAppN_const_getAppFn c us as
  rw [h] at this
  simp [Expr.getAppFn] at this

/-- The erasure of a literal has no bound variable at a strict position. -/
theorem erases_lit_noSApp :
    ∀ (k : Nat) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {tb : LBTerm}, Erases E B lps σ Γ Δ (.lit (.natVal k)) tb → ∀ j, ¬ SApp lenv j tb := by
  intro k
  induction k with
  | zero =>
    intro n Γ Δ tb h j hs
    generalize he : Expr.lit (.natVal 0) = e at h
    cases h with
    | litZero => cases hs
    | box => cases hs
    | litSucc => simp at he
    | ctor => exact absurd he.symm mkAppN_ne_lit
    | cases => exact absurd he.symm mkAppN_ne_lit
    | casesReduced => exact absurd he.symm mkAppN_ne_lit
    | eta => exact absurd he.symm mkAppN_ne_lit
    | quotMk => exact absurd he.symm mkAppN_ne_lit
    | quotLift => exact absurd he.symm mkAppN_ne_lit
    | recLet => exact absurd he.symm mkAppN_ne_lit
    | recFix => exact absurd he.symm mkAppN_ne_lit
    | _ => cases he
  | succ k ih =>
    intro n Γ Δ tb h j hs
    generalize he : Expr.lit (.natVal (k + 1)) = e at h
    cases h with
    | litZero => simp at he
    | box => cases hs
    | litSucc _ h' =>
      simp only [Expr.lit.injEq, Literal.natVal.injEq, Nat.add_right_cancel_iff] at he
      subst he
      cases hs with
      | appL h => cases h
      | appR _ h => exact ih h' j h
    | ctor => exact absurd he.symm mkAppN_ne_lit
    | cases => exact absurd he.symm mkAppN_ne_lit
    | casesReduced => exact absurd he.symm mkAppN_ne_lit
    | eta => exact absurd he.symm mkAppN_ne_lit
    | quotMk => exact absurd he.symm mkAppN_ne_lit
    | quotLift => exact absurd he.symm mkAppN_ne_lit
    | recLet => exact absurd he.symm mkAppN_ne_lit
    | recFix => exact absurd he.symm mkAppN_ne_lit
    | _ => cases he

/-- **Constructor spines keep strict occurrences** at field and extra argument positions, for an
encoding satisfying `CtorEncP` (the fields in Lean's order after `□` for the parameters). -/
theorem rightStrict_ctor (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hnpI : ∀ C cv iid, findDecl σ.decls C = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid →
      npOf lenv iid = cv.numParams)
    {Ep : ErParams ζ} (hEpP : CtorEncP B σ Ep) {n j : Nat} {c : Name} {us : List Level}
    {as : List Expr} {cv : ConstructorVal} {iid : InductiveId} {i : Nat} {a : Expr}
    (h₁ : findDecl σ.decls c = some (.ctorInfo cv)) (h₃ : IndIdOf σ cv.induct = some iid)
    (h₄ : cv.numParams + cv.numFields ≤ as.length) (hle : npOf lenv iid ≤ i)
    (ha : as[i]? = some a) (hra : RightStrict E B lps Ep (n := n) j a) :
    RightStrict E B lps Ep (n := n) j (mkAppN (.const c us) as.toArray) := by
  intro Γ' Δ₀ v t hv ht
  rw [hnpI c cv iid h₁ h₃] at hle
  obtain ⟨ι, η, s, k, order, hB, hcidx, hnpar, hnf, hmo, -⟩ :=
    henv.lookup_ctor (Extend.findDecl_sub hsub h₁)
  obtain ⟨ls, ps, fds, recFds, fs, rest, rfl, hfs, hl, hargs, hperm⟩ :=
    trM_ctor_inv' hB (by omega) ht
  have hps : (List.ofFn ps).length = cv.numParams := by simp [hnpar]
  set np := cv.numParams with hnp
  set m := (ι.ctors s k).nfields + (ι.ctors s k).nrecFields with hm
  have hws : (List.ofFn (fun f => erCoreG Ep (znG (fds f))) ++
      List.ofFn (fun f => erCoreG Ep (znG (recFds f)))) =
      List.ofFn (fun o => erG Ep (Fin.append fds recFds o)) := by
    rw [← List.ofFn_fin_append]
    congr 1
    funext o
    refine Fin.addCases (fun i => ?_) (fun i => ?_) o <;> simp [erG]
  set ws := List.ofFn (fun o => erG Ep (Fin.append fds recFds o)) with hwsdef
  obtain ⟨L, hEpL, hLlen, hLperm⟩ := hEpP c cv η s k order iid h₁ hB h₃ ws (by simp [hwsdef, hm])
  have hperm' : order.Perm (List.range m) := by
    obtain ⟨_, _, _, _, _, _, _, hp⟩ := hmo
    exact hp
  have hsurj : ∀ j, j < m → ∃ o, o < m ∧ order[o]? = some j := by
    intro j hj
    have : j ∈ order := hperm'.mem_iff.mpr (List.mem_range.mpr hj)
    obtain ⟨o, ho, he⟩ := List.getElem_of_mem this
    exact ⟨o, by rw [hperm'.length_eq, List.length_range] at ho; exact ho,
      List.getElem?_eq_some_iff.mpr ⟨ho, he⟩⟩
  have hr : erG Ep ((Metalean.Expr.ctor η s k ls ps fds recFds).appList rest) =
      mkApps (.construct iid cv.cidx List.nil) (List.replicate np .box ++ L ++ rest.map (erG Ep)) := by
    rw [erG_appList]
    show mkApps (Ep.ctor η s.val k.val (List.ofFn (fun f => erCoreG Ep (znG (fds f))) ++
        List.ofFn (fun f => erCoreG Ep (znG (recFds f))))) _ = _
    rw [hws, hEpL, ← es_mkApps_append, List.append_assoc]
  have hLm : L.length = m := by rw [hLlen, hwsdef, List.length_ofFn]
  rw [hr]
  have hil : i < np + m + rest.length := by
    have := (List.getElem?_eq_some_iff.mp ha).1
    rw [hl] at this
    simp only [List.length_append, hps, hfs] at this
    omega
  by_cases hi' : i < np + m
  · obtain ⟨o, ho, hoj⟩ := hsurj (i - np) (by omega)
    have hLo : L[i - np]? = some (erG Ep (Fin.append fds recFds ⟨o, ho⟩)) := by
      rw [hLperm o (i - np) (by rw [hwsdef, List.length_ofFn]; exact ho) hoj, hwsdef,
        List.getElem?_ofFn]
      simp [ho]
      exact ho
    obtain ⟨j', a₀, hj', hfa, hap⟩ := hperm ⟨o, ho⟩
    rw [hoj] at hj'
    cases hj'
    have ha₀ : (List.ofFn ps ++ fs ++ rest)[i]? = some a₀ := by
      rw [List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega)]
      simpa [hps] using hfa
    have hs := hra hv (hargs i a a₀ ha ha₀)
    refine hs.mkApps_arg _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    rw [← hap]
    exact List.mem_of_getElem? hLo
  · obtain ⟨r, hr'⟩ : ∃ r, rest[i - np - m]? = some r := es_exists_getElem? (by omega)
    have ha₀ : (List.ofFn ps ++ fs ++ rest)[i]? = some r := by
      rw [List.getElem?_append_right (by simp [hps, hfs]; omega)]
      simp only [List.length_append, hps, hfs]
      rw [show i - (np + m) = i - np - m by omega]
      exact hr'
    have hs := hra hv (hargs i a r ha ha₀)
    exact hs.mkApps_arg _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_of_getElem? hr', rfl⟩))

theorem rightStrict_spine {Ep : ErParams ζ} {n j : Nat} {c : Name} {us : List Level}
    (hns : ¬ SpecialHead B (.const c us)) :
    ∀ (L : List Expr), (∃ x ∈ L, RightStrict E B lps Ep (n := n) j x) →
      RightStrict E B lps Ep (n := n) j (mkAppN (.const c us) L.toArray) := by
  intro L
  induction L using es_rev_ind with
  | hnil => intro ⟨x, hx, _⟩; cases hx
  | hsnoc L z ih =>
    intro ⟨x, hx, hr⟩ Γ' Δ₀ v t hv ht
    rw [SrcDefeq.mkAppN_snoc] at ht
    have hns' : ¬ SpecialHead B (mkAppN (.const c us) L.toArray) := by
      intro ⟨c', us', b, he, hB, hsp⟩
      rw [mkAppN_const_getAppFn] at he
      exact hns ⟨c', us', b, he, hB, hsp⟩
    obtain ⟨f₀, a₀, rfl, hf, ha⟩ := trM_app_inv hns' ht
    rw [erG_app]
    rcases List.mem_append.mp hx with hx | hx
    · exact .appL (ih ⟨x, hx, hr⟩ hv hf)
    · rw [List.mem_singleton] at hx; subst hx; exact .appR (hr hv ha)

/-- **Strictness transfers from the emitted program to the translation.** -/
theorem rightStrict_of_erases (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
      ∃ v, ci = .defnInfo v)
    (Ep : ErParams ζ)
    (hct : ∀ {n j : Nat} {c : Name} {us : List Level} {as : List Expr} {cv : ConstructorVal}
      {iid : InductiveId} {i : Nat} {a : Expr}, findDecl σ.decls c = some (.ctorInfo cv) →
      IndIdOf σ cv.induct = some iid → cv.numParams + cv.numFields ≤ as.length →
      npOf lenv iid ≤ i → as[i]? = some a → RightStrict E B lps Ep (n := n) j a →
      RightStrict E B lps Ep (n := n) j (mkAppN (.const c us) as.toArray))
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Expr} {tb : LBTerm} (h : Erases E B lps σ Γ Δ e tb) :
    ErasesDeps E B σ lenv tb → coreL tb = true → ∀ j, SApp lenv j tb →
      RightStrict E B lps Ep (n := n) j e := by
  refine Erases.rec
    (motive_1 := fun {n} Γ Δ e tb _ => ErasesDeps E B σ lenv tb → coreL tb = true → ∀ j,
      SApp lenv j tb → RightStrict E B lps Ep (n := n) j e)
    (motive_2 := fun _ _ _ _ _ _ => True)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h
  case done | alam | intro => intros; trivial
  case fvar | lam | const | fixVar | constFix | proj | litZero | box =>
    intros; rename_i hs; cases hs
  case litSucc =>
    intros; rename_i hEt _ _ _ j hs
    cases hs with
    | appL h => cases h
    | appR _ h => exact (erases_lit_noSApp _ hEt _ h).elim
  case bvar =>
    intros; rename_i hs
    cases hs
    intro Γ' Δ' v t hv ht
    have hf := trM_bvar_inv ht
    rw [hv, Option.some.injEq] at hf
    subst hf
    exact .here
  case letE =>
    intros; rename_i ihv ihb hd hc j hs
    simp only [coreL, Bool.and_eq_true] at hc
    cases hd with
    | letIn hdv hdb =>
      intro Γ' Δ' v₁ t hv₁ ht
      obtain ⟨T', v'', b'', rfl, htv, htb⟩ := trM_letE_inv ht
      rw [erG_letE_wk]
      cases hs with
      | letV h hb =>
        exact (ihv hdv hc.1 _ h hv₁ htv).trans (ihb hdb hc.2 0 hb rfl htb)
      | letB hb =>
        exact ihb hdb hc.2 _ hb (by simpa [MLCtx.findB] using hv₁) htb
  case app =>
    intros; rename_i f _ _ _ f' a a' hns hEf _ ihf iha hd hc j hs
    simp only [coreL, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨hnb, hcf⟩, hca⟩ := hc
    cases hd with
    | app hdf hda =>
      have hsp : ¬ SpecialHead B f := by
        intro ⟨c, us, b, he, hB, hsb⟩
        have := spine_box' henv hsub hinjB hdefs hEf c us he hns (spineOK_of_coreL hcf) hdf b hB hsb
        subst this
        simp [isBoxT] at hnb
      intro Γ' Δ' v t hv ht
      obtain ⟨f₀, a₀, rfl, htf, hta⟩ := trM_app_inv hsp ht
      rw [erG_app]
      cases hs with
      | appL h => exact .appL (ihf hdf hcf _ h hv htf)
      | appR _ h => exact .appR (iha hda hca _ h hv hta)
  case cases =>
    intros; rename_i hc _ _
    have := coreL_mkApps_head hc
    simp [coreL] at this
  case ctor =>
    intro c cv iid n Γ Δ us as as' h₁ _ h₃ h₄ h₅ _ ihx hd hc j hs
    rcases hs.mkApps_inv' with h | ⟨i, x', hx', h, hcond⟩
    · cases h
    · rcases hcond with hh | ⟨ind, c', l, he, hle⟩
      · simp [headOf_mkApps, headOf, strictHeadOK] at hh
      · obtain ⟨rfl, rfl, rfl⟩ := mkApps_construct_inj he
        have hi : i < as'.length := (List.getElem?_eq_some_iff.mp hx').1
        rw [List.length_take, Nat.min_eq_left hi.le] at hle
        obtain ⟨x, hx⟩ : ∃ x, as[i]? = some x := es_exists_getElem? (by omega)
        exact @hct n j c us as cv iid i x h₁ h₃ h₄ hle hx (ihx i x x' hx hx'
          (deps_mkApps_args hd _ (List.mem_of_getElem? hx'))
          (coreL_mkApps_args hc _ (List.mem_of_getElem? hx')) j h)
  case recLet =>
    intro c rv us minors F n Γ Δ maj maj' ps ms mins is extra mins' is' extra' h₁ hR
    intros; rename_i hc _ _
    obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, hF, -, -⟩ := hR
    obtain ⟨defs, hdf⟩ : ∃ defs, F = .fix defs _ := ⟨_, hF⟩
    have := coreL_mkApps_head (coreL_recLets _ _ _ (coreL_mkApps_head hc))
    rw [hdf] at this
    simp [coreL] at this
  case recFix =>
    intro c rv us minors F n Γ Δ maj maj' ps ms mins is extra ws is' extra' h₁ hR
    intros; rename_i hc _ _
    obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, hF, -, -⟩ := hR
    obtain ⟨defs, hdf⟩ : ∃ defs, F = .fix defs _ := ⟨_, hF⟩
    obtain ⟨defs', hd'⟩ := substl_fix_shape ws.reverse defs (j := _)
    have := coreL_mkApps_head hc
    rw [hdf, hd'] at this
    simp [coreL] at this
  case casesReduced =>
    intro c iv cn cv n Γ Δ alt alt' us maj pre extra extra' h₁
    intros; rename_i hlx _ ihalt ihx hd hc j hs
    obtain ⟨d, hd'⟩ := SrcDefeq.casesOn?_defn h₁
    obtain ⟨η, hB, -⟩ := henv.lookup_def (Extend.findDecl_sub hsub hd')
    have hns : ¬ SpecialHead B (.const c us) := by
      intro ⟨c', us', b, he, hB', hsb⟩
      simp only [Expr.getAppFn, Expr.const.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [hB] at hB'
      cases hB'
      simp [MBinding.isSpecial] at hsb
    apply rightStrict_spine hns
    rcases hs.mkApps_inv with h | ⟨x', hx0, h⟩
    · exact ⟨alt, by simp, ihalt (deps_mkApps_head hd) (coreL_mkApps_head hc) j h⟩
    · rcases List.mem_append.mp hx0 with hx | hx
      · rw [List.eq_of_mem_replicate hx] at h; cases h
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hi' : i < extra.length := by omega
        exact ⟨extra[i], by simp [List.getElem_mem],
          ihx i _ _ (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hi)
            (deps_mkApps_args hd _ hx0) (coreL_mkApps_args hc _ hx0) j h⟩
  case quotMk =>
    intro c qv n Γ Δ a a' us α r extra extra' h₁ h₂
    intros; rename_i hlx _ iha ihx hd hc j hs
    obtain ⟨η, hB⟩ := henv.lookup_quot (Extend.findDecl_sub hsub h₁)
    rw [h₂] at hB
    intro Γ' Δ₀ v t hv ht
    obtain ⟨u, α', r', a₀, rest, rfl, hta, hlr, htx⟩ := trM_quotMk_inv hB ht
    rw [erG_appList]
    have hq : erG Ep (Metalean.Expr.quotMk η u α' r' a₀) = erG Ep a₀ := rfl
    rw [hq]
    rcases hs.mkApps_inv with h | ⟨x', hx', h⟩
    · exact (iha (deps_mkApps_head hd) (coreL_mkApps_head hc) j h hv hta).mkApps_head _
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
      have hi1 : i < extra.length := by omega
      have hi2 : i < rest.length := by omega
      have hs' := ihx i _ _ (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi)
        (deps_mkApps_args hd _ hx') (coreL_mkApps_args hc _ hx') j h hv
        (htx i _ _ (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2))
      exact hs'.mkApps_arg _ (List.mem_map.mpr ⟨_, List.getElem_mem hi2, rfl⟩)
  case quotLift =>
    intro c qv n Γ Δ f f' q q' us α r β hh extra extra' h₁ h₂
    intros; rename_i hlx _ ihf ihq ihx hd hc j hs
    obtain ⟨η, hB⟩ := henv.lookup_quot (Extend.findDecl_sub hsub h₁)
    rw [h₂] at hB
    intro Γ' Δ₀ v t hv ht
    obtain ⟨u, v', α', r', β', f₀, h', q₀, rest, rfl, htf, htq, hlr, htx⟩ := trM_quotLift_inv hB ht
    rw [erG_appList]
    have hq : erG Ep (Metalean.Expr.quotLift η u v' α' r' β' f₀ h' q₀) =
        .app (erG Ep f₀) (erG Ep q₀) := rfl
    rw [hq]
    rcases hs.mkApps_inv with h | ⟨x', hx', h⟩
    · exact (StrictAt.appL (ihf (deps_mkApps_head hd) (coreL_mkApps_head hc) j h hv htf)).mkApps_head _
    · rcases List.mem_cons.mp hx' with rfl | hx
      · exact (StrictAt.appR (ihq (deps_mkApps_args hd _ hx') (coreL_mkApps_args hc _ hx') j h hv htq)).mkApps_head _
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hi1 : i < extra.length := by omega
        have hi2 : i < rest.length := by omega
        have hs' := ihx i _ _ (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi)
          (deps_mkApps_args hd _ hx') (coreL_mkApps_args hc _ hx') j h hv
          (htx i _ _ (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2))
        exact hs'.mkApps_arg _ (List.mem_map.mpr ⟨_, List.getElem_mem hi2, rfl⟩)
  case eta =>
    intro c us e' n Γ Δ t as h₁ hE'
    intros; rename_i hs
    obtain ⟨x, A, b, bi, rfl⟩ := etaSpine?_lam h₁
    rcases erases_lam_shape hE' with ⟨na, b', rfl⟩ | rfl <;> cases hs
  case mdata =>
    intros; rename_i ih hd hc j hs
    intro Γ' Δ₀ v t hv ht
    exact ih hd hc j hs hv (trM_mdata_inv ht)

end NaturalModel.EraseSim2
