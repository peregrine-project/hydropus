import NaturalModel.EraseSim4.TypedCaseFix
import NaturalModel.EraseSim3.CasesOnTop
import NaturalModel.EraseSim3.RecHead
import NaturalModel.EraseSim3.CasesOnExtra

/-!
# `casesOn` in the typed relation

The erasure of Metalean's `casesOn` spine under `recEnc` is the λ-telescope of `casesOn`'s value
(`erG_casesOn_full`: `lams D (recApps 0 wms (F (#major)))`, the minors the
alternatives wrapped by `wrapMinor`) applied to the erased arguments. `lbevalN_mkApps_lams_argsN`
is `lbevalN_mkApps_lams_args` with the step counts of the arguments.
-/

namespace NaturalModel.EraseSim4

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- **Arguments of a λ-telescope, with step counts**: each argument evaluates in fewer steps
than the whole minus the body. -/
theorem lbevalN_mkApps_lams_argsN (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) :
    ∀ (as : List LBTerm) (X r : LBTerm) (i : Nat), (∀ a ∈ as, closedn 0 a = true) →
    closedn as.length X = true → as ≠ [] →
    LBEvalN fl lenv (mkApps (lams as.length X) as) r i →
    ∃ (vs : List LBTerm) (i' : Nat), vs.length = as.length ∧
      (∀ (q : Nat) (a : LBTerm), as[q]? = some a → ∃ v n, vs[q]? = some v ∧ LBEvalN fl lenv a v n ∧
        n + i' < i) ∧
      LBEvalN fl lenv (substl vs.reverse X) r i'
  | [], _, _, _, _, _, h, _ => absurd rfl h
  | [a], X, r, i, has, hX, _, h => by
    simp only [List.length_singleton, lams_succ, lams, List.replicate_zero, List.foldr_nil,
      mkApps] at h
    obtain ⟨a', n₁, n₂, ha, hb, hn⟩ := (lbevalN_beta_inv' (fl := fl) (lenv := lenv) h)
    refine ⟨[a'], n₂, rfl, fun q x hx => ?_, by simpa [substl] using hb⟩
    match q, hx with
    | 0, hx => simp at hx; subst hx; exact ⟨a', n₁, rfl, ha, by omega⟩
    | q + 1, hx => simp at hx
  | a :: b :: as, X, r, i, has, hX, _, h => by
    have hca : closedn 0 a = true := has a List.mem_cons_self
    have hrest : ∀ x ∈ b :: as, closedn 0 x = true := fun x hx => has x (List.mem_cons_of_mem _ hx)
    have h0 : LBEvalN fl lenv (mkApps (.app (.lambda .anon (lams (as.length + 1) X)) a) (b :: as)) r i := h
    have hcs : ∀ a', csubst a' 0 (lams (as.length + 1) X) =
        .lambda .anon (lams as.length (csubst a' (as.length + 1) X)) := by
      intro a'; rw [csubst_lams, Nat.zero_add, lams_succ]
    obtain ⟨hv, j, hh, hj, h'⟩ := lbevalN_mkApps_head_inv (fl := fl) (lenv := lenv) (by
      intro hv j hh
      obtain ⟨a', n₁, n₂, -, hb, -⟩ := lbevalN_beta_inv' hh
      rw [hcs] at hb
      obtain ⟨rfl, -⟩ := lbevalN_lambda hb
      exact .atom rfl) (b :: as) r i h0
    obtain ⟨a', n₁, n₂, ha, hb, hj'⟩ := lbevalN_beta_inv' hh
    rw [hcs] at hb
    obtain ⟨rfl, rfl⟩ := lbevalN_lambda hb
    have hca' : closedn 0 a' = true := LBEval.closed hcl hfl ha.toEval hca
    have hX' : closedn (as.length + 1) (csubst a' (as.length + 1) X) = true :=
      TargetLift.closedn_csubst hca' X (as.length + 1) (as.length + 1)
        (by simpa [Nat.add_assoc] using hX) (Nat.le_refl _)
    obtain ⟨vs, i', hvl, hvs, hr⟩ := lbevalN_mkApps_lams_argsN hcl hfl (b :: as)
      (csubst a' (as.length + 1) X) r (i - j) hrest (by simpa using hX') (List.cons_ne_nil _ _)
      (by rw [List.length_cons, lams_succ]; exact h')
    have hj0 : i - j ≤ i := Nat.sub_le _ _
    refine ⟨a' :: vs, i', by simp [hvl], fun q x hx => ?_, ?_⟩
    · match q, hx with
      | 0, hx =>
        simp at hx; subst hx
        have : i' < i - j := by
          obtain ⟨v, n, _, _, hn⟩ := hvs 0 b rfl; omega
        exact ⟨a', n₁, rfl, ha, by omega⟩
      | q + 1, hx =>
        obtain ⟨v, n, hv, hev, hn⟩ := hvs q x (by simpa using hx)
        exact ⟨v, n, by simpa using hv, hev, by omega⟩
    · have hvc : ∀ t ∈ vs.reverse, closedn 0 t = true := by
        intro t ht
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp ht)
        obtain ⟨x, hx⟩ : ∃ x, (b :: as)[q]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨v, n, hv, hev, _⟩ := hvs q x hx
        rw [List.getElem?_eq_getElem hq] at hv
        cases hv
        exact LBEval.closed hcl hfl hev.toEval (hrest x (List.mem_of_getElem? hx))
      rw [List.reverse_cons, ← substl_substlK vs.reverse ([a']) X (as.length + 1) (by simp [hvl]) hvc
        (by simpa using hca')]
      exact hr

/-- **A wrapped minor discards the induction hypotheses** (typed form of `cr_wrapMinor`). -/
theorem crt_wrapMinor (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {j : Nat}
    {B : TyC} {a l : LBTerm} {nf : Nat} {as : List LBTerm} (ha : closedn 0 a = true)
    (has : ∀ x ∈ as, closedn 0 x = true) (hne : as ≠ []) (hnf : nf ≤ as.length)
    (h : ∀ vs, List.Forall₂ (fun x v => LBEval fl lenv x v) as vs →
      CRT fl lenv T j B l (mkApps a (vs.take nf))) :
    CRT fl lenv T j B l (mkApps (wrapMinor as.length nf a) as) := by
  intro i hi r hr
  have hX : closedn as.length (mkApps a ((List.range nf).map fun p => LBTerm.bvar (as.length - 1 - p))) = true := by
    refine cl_mkApps.mpr ⟨TargetLift.closedn_mono _ 0 _ ha (Nat.zero_le _), fun x hx => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hp
    simp [closedn]; omega
  obtain ⟨vs, i', hi', hvs, hr'⟩ := lbevalN_mkApps_lams_args hcl hfl as _ r i has hX hne hr
  have hvl : vs.length = as.length := hvs.length_eq.symm
  have hvc : ∀ t ∈ vs.reverse, closedn 0 t = true := fun t ht =>
    forall₂_eval_closed hcl hfl hvs has t (List.mem_reverse.mp ht)
  rw [EraseSim2.substl_mkApps, substl_closed _ _ ha, List.map_map] at hr'
  have hL : ((List.range nf).map ((substl vs.reverse) ∘ fun p => LBTerm.bvar (as.length - 1 - p))) =
      vs.take nf := by
    apply List.ext_getElem (by simp [hvl]; omega)
    intro q h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_take]
    simp only [List.length_map, List.length_range] at h1
    refine substl_bvar_of hvc ?_
    rw [List.getElem?_reverse' (i := as.length - 1 - q) (j := q) (by rw [hvl]; omega)]
    exact List.getElem?_eq_getElem (by omega)
  rw [hL] at hr'
  obtain ⟨v, hv, hrel⟩ := h vs hvs i' (by omega) r hr'
  exact ⟨v, hv, vrt_mono hrel (by omega)⟩

/-- A λ-telescope applied to as many values evaluates as the substituted body. -/
theorem lbeval_lamsApp_inv (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {X u : LBTerm} {as : List LBTerm} (has : ∀ x ∈ as, closedn 0 x = true ∧ LBEval fl lenv x x)
    (hX : closedn as.length X = true)
    (h : LBEval fl lenv (mkApps (lams as.length X) as) u) :
    LBEval fl lenv (substl as.reverse X) u := by
  rcases as with _ | ⟨a, as'⟩
  · simpa [lams, mkApps, substl] using h
  · obtain ⟨n, hn⟩ := lbevalN_of_lbeval hfl h
    obtain ⟨vs, i', _, hvs, hr⟩ := lbevalN_mkApps_lams_args hcl hfl (a :: as') X u n
      (fun x hx => (has x hx).1) hX (List.cons_ne_nil _ _) hn
    have : vs = a :: as' := by
      have hl := hvs.length_eq
      apply List.ext_getElem hl.symm
      intro q h1 h2
      obtain ⟨b, hb, hab⟩ := f2_get hvs.flip (List.getElem?_eq_getElem h1)
      have hmem := List.mem_of_getElem? hb
      rw [List.getElem?_eq_getElem h2] at hb
      cases hb
      exact Test.LBEval.deterministic hab (has _ hmem).2
    subst this
    exact hr.toEval

/-- The field variables of a branch with `B` fields. -/
def fieldVars (B : Nat) : List LBTerm := (List.range B).map fun q => .bvar (B - 1 - q)

theorem substl_fieldVars {ys σ₀ : List LBTerm} {B : Nat} (hyl : ys.length = B)
    (cσ : ∀ t ∈ ys.reverse ++ σ₀, closedn 0 t = true) :
    (fieldVars B).map (substl (ys.reverse ++ σ₀)) = ys := by
  apply List.ext_getElem (by simp [fieldVars, hyl])
  intro q h1 h2
  simp only [fieldVars, List.getElem_map, List.getElem_range]
  simp only [fieldVars, List.length_map, List.length_range] at h1
  exact substl_bvar_of cσ (by rw [idx_field hyl h1]; exact List.getElem?_eq_getElem h2)

/-- The branch of the right fixpoint at the fields `rs`: the wrapped minor applied to the fields and
to the substituted rest. -/
theorem branch_wrap_eval {rs σ₀ rest : List LBTerm} {nf q L : Nat} {altV r : LBTerm} {m : Nat}
    (hyl : rs.length = nf) (crs : ∀ t ∈ rs, closedn 0 t = true) (cσ₀ : ∀ t ∈ σ₀, closedn 0 t = true)
    (hq : σ₀[2 + q]? = some (wrapMinor L nf altV))
    (g : LBEvalN fl lenv (substl rs.reverse (substlK nf σ₀
      (mkApps (.bvar (nf + 2 + q)) (fieldVars nf ++ rest)))) r m) :
    LBEvalN fl lenv (mkApps (wrapMinor L nf altV) (rs ++ rest.map (substl (rs.reverse ++ σ₀)))) r m := by
  have cσ : ∀ t ∈ rs.reverse ++ σ₀, closedn 0 t = true := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    exacts [crs t (List.mem_reverse.mp h), cσ₀ t h]
  rw [substl_substlK _ _ _ nf (by simp [hyl]) (fun t ht => crs t (List.mem_reverse.mp ht)) cσ₀,
    EraseSim2.substl_mkApps, List.map_append, substl_fieldVars hyl cσ] at g
  have hhead : substl (rs.reverse ++ σ₀) (.bvar (nf + 2 + q)) = wrapMinor L nf altV := by
    refine substl_bvar_of cσ ?_
    rw [Nat.add_assoc, idx_minor (by simp [hyl]) _]
    exact hq
  rw [hhead] at g
  exact g

/-- **A left `case` against the fixpoint of wrapped alternatives** (typed, λ□ level): the right
fixpoint of a `case` whose minors `es` are the alternatives `altV` wrapped by `wrapMinor`, applied
to the major. The alternatives are related as functions of the fields to the left branches
abstracted over the fields. -/
theorem crt_caseFixWrap (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {j : Nat} {I : InductiveId} {ps : List TyC} {pars : Nat} {B : TyC} {nm na : BinderName}
    {brsL brsF : List (List BinderName × LBTerm)} {d w : LBTerm} {es : List LBTerm} {n : Nat}
    (hes : es.length = n) (hesc : ∀ e ∈ es, closedn 0 e = true)
    (hF : closedn n (caseFix nm na I pars brsF) = true) (hcw : closedn 0 w = true)
    (hd : CRT fl lenv T j (.ind I ps) d w)
    (hbr : ∀ (c : Nat) (nsF : List BinderName) (bF : LBTerm), brsF[c]? = some (nsF, bF) →
      c < n ∧ ∃ (rest : List LBTerm) (altV : LBTerm) (nsL : List BinderName) (bL : LBTerm)
        (fts : List TyC),
        bF = mkApps (.bvar (nsF.length + 2 + (n - 1 - c))) (fieldVars nsF.length ++ rest) ∧
        (∀ t ∈ rest, BrArg nsF.length t) ∧
        es[c]? = some (wrapMinor (nsF.length + rest.length) nsF.length altV) ∧
        closedn 0 altV = true ∧ brsL[c]? = some (nsL, bL) ∧ nsL.length = nsF.length ∧
        T.sig I ps c = some fts ∧ fts.length = nsF.length ∧ ∃ fL : LBTerm,
        (∀ ls : List LBTerm, ls.length = nsF.length → (∀ x ∈ ls, closedn 0 x = true ∧ LBEval fl lenv x x) →
          ∀ u, LBEval fl lenv (mkApps fL ls) u → LBEval fl lenv (substl ls.reverse bL) u) ∧
        ∀ j', j' ≤ j → CRT fl lenv T j' (piN fts B) fL altV) :
    CRT fl lenv T j B (.case (I, pars) d brsL) (.app (substl es.reverse (caseFix nm na I pars brsF)) w) := by
  intro i hi r hr
  have hesr : ∀ e ∈ es.reverse, closedn 0 e = true := fun e he => hesc e (List.mem_reverse.mp he)
  have hcm := inst_closed (σ := es.reverse) hesr (by simp [hes]) hF
  unfold caseFix at hr hcm
  rw [substl_fix1] at hr hcm
  simp only [substlK_lambda] at hr hcm
  obtain ⟨w', n₀, n₁, h₀, h₁, hn⟩ := lbevalN_fixApp_inv' (by simp [cunfoldFix]; rfl) hr
  obtain ⟨v, hdv, hvw⟩ := hd n₀ (by omega) w' h₀
  have hw : LBEval fl lenv w' w' := h₀.toEval.idem
  have hcw' : closedn 0 w' = true := LBEval.closed hcl hfl h₀.toEval hcw
  simp only [fixSubst, List.length_singleton, List.range_one, List.reverse_singleton,
    List.map_singleton, substl_lambda] at h₁
  obtain ⟨n₂, hn₂, h₂⟩ := lbevalN_beta_inv hw h₁
  rw [csubst_substl1 hcw' _ _ (by simpa using hcm),
    substl_substlK _ _ _ 2 rfl (by simp [hcw', hcm]) (fun t ht => hesr t (by simpa using ht)),
    substl_case, substl_bvar_of (by simp [hcw', hcm]; exact hesc) rfl] at h₂
  cases h₂ with
  | @iota _ _ c args m₁ _ cdecl₀ _ br _ m₂ _ g₁ hpp hbr' hlen1 hlen2 g₂ =>
    have e := Test.LBEval.deterministic g₁.toEval hw
    subst e
    obtain ⟨c₀, fts', mdecl, idecl, cdecl, pl, pr, ls, rs, hsig', hlk, hfl₁, hpl, hpr, hls, hrs,
      rfl, hw', hcv, hrel⟩ := vrt_ind_inv hvw
    obtain ⟨-, rfl, rfl⟩ := mkApps_construct_inj hw'
    rw [substlB_eq, List.getElem?_map] at hbr'
    obtain ⟨⟨nsF, bF⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp hbr'
    obtain ⟨hcn, rest, altV, nsL, bL, fts, rfl, hrest, hesc', hcalt, hbl, hnsl, hsig, hfts, fL, hfL, hal⟩ :=
      hbr c nsF bF hb
    obtain rfl : fts' = fts := by rw [hsig] at hsig'; exact (Option.some.inj hsig').symm
    have hnp : mdecl.npars = pars := ctor_npars hpp mdecl idecl cdecl hlk
    have hcd : cdecl₀ = cdecl := by
      simp only [ctorIsPropParsDecl, hlk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpp
      exact hpp.2.2.symm
    subst hcd
    have hprl := hpr.length_eq
    have hdr : (pr ++ rs).drop pars = rs := by rw [← hnp, ← hpl, hprl]; simp
    have hdl : (pl ++ ls).drop pars = ls := by rw [← hnp, ← hpl]; simp
    have cy : ∀ t ∈ rs, closedn 0 t = true ∧ LBEval fl lenv t t := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ht
      have hc := hcv q ls[q] rs[q] (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hq)
      exact ⟨hc.2.1, hc.2.2.2⟩
    have cx : ∀ t ∈ ls, closedn 0 t = true ∧ LBEval fl lenv t t := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ht
      have hc := hcv q ls[q] rs[q] (List.getElem?_eq_getElem hq) (List.getElem?_eq_getElem (by omega))
      exact ⟨hc.1, hc.2.2.1⟩
    have hyl : rs.length = nsF.length := by omega
    have hxl : ls.length = nsF.length := by omega
    simp only [iotaRed] at g₂
    rw [hdr] at g₂
    refine (fun g₃ => ?_) (branch_wrap_eval (L := nsF.length + rest.length) (altV := altV) hyl (fun t ht => (cy t ht).1) ?_ ?_ g₂)
    rotate_left
    · intro t ht
      simp only [List.cons_append, List.nil_append, List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      exacts [hcw', hcm, hesr t ht]
    · simp only [List.cons_append, List.nil_append]
      rw [show 2 + (n - 1 - c) = (n - 1 - c) + 1 + 1 by omega]
      simp only [List.getElem?_cons_succ]
      rw [List.getElem?_reverse' (i := n - 1 - c) (j := c) (by omega)]
      exact hesc'
    -- the alternative applied to the fields
    have halt : CRT fl lenv T (j - n₀) B (substl ls.reverse bL) (mkApps altV rs) := by
      have hh := crt_mkApps hcl hfl (k := j - n₀) (As := fts') (B := B) (as := ls) (as' := rs)
        (f := fL) (f' := altV) (by omega) (by omega)
        (fun q A a a' hA ha ha' => by
          have hc := hcv q a a' ha ha'
          exact ⟨hc.1, hc.2.1, crt_of_vrt hc.2.2.1 hc.2.2.2 (hrel q A a a' hA ha ha')⟩)
        (hal (j - n₀) (by omega))
      exact crt_antired_left (fun u hu => hfL ls hxl cx u hu) hh
    have hrestc : ∀ t ∈ rest.map (substl (rs.reverse ++ ([mkApps (.construct I c List.nil) (pr ++ rs),
        LBTerm.fix [{ name := nm, body := LBTerm.lambda na (substlK 2 es.reverse
          (LBTerm.case (I, pars) (LBTerm.bvar 0) brsF)) }] 0] ++ es.reverse))), closedn 0 t = true := by
      intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      refine brArg_substl_closed ?_ (by simp [hyl]) (hrest t₀ ht₀)
      intro x hx
      simp only [List.mem_append, List.mem_reverse, List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with hx | rfl | rfl | hx
      exacts [(cy x hx).1, hcw', hcm, hesr x (List.mem_reverse.mpr hx)]
    have hwrap : CRT fl lenv T (j - n₀) B (substl ls.reverse bL)
        (mkApps (wrapMinor (nsF.length + rest.length) nsF.length altV)
          (rs ++ rest.map (substl (rs.reverse ++ ([mkApps (.construct I c List.nil) (pr ++ rs),
            LBTerm.fix [{ name := nm, body := LBTerm.lambda na (substlK 2 es.reverse
              (LBTerm.case (I, pars) (LBTerm.bvar 0) brsF)) }] 0] ++ es.reverse))))) := by
      by_cases hne : nsF.length + rest.length = 0
      · have h1 : rest = List.nil := List.eq_nil_of_length_eq_zero (by omega)
        have h2 : rs = List.nil := List.eq_nil_of_length_eq_zero (by omega)
        subst h1 h2
        simp only [List.length_nil, Nat.add_zero] at hne
        have h3 : ls = List.nil := List.eq_nil_of_length_eq_zero (by omega)
        subst h3
        rw [hne]
        simpa [wrapMinor, lams, mkApps] using halt
      · have hlen : (rs ++ rest.map (substl (rs.reverse ++ ([mkApps (.construct I c List.nil) (pr ++ rs),
            LBTerm.fix [{ name := nm, body := LBTerm.lambda na (substlK 2 es.reverse
              (LBTerm.case (I, pars) (LBTerm.bvar 0) brsF)) }] 0] ++ es.reverse)))).length =
            nsF.length + rest.length := by simp [hyl]
        rw [← hlen]
        refine crt_wrapMinor hcl hfl hcalt ?_ ?_ (by rw [hlen]; omega) ?_
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          exacts [(cy x hx).1, hrestc x hx]
        · intro he; rw [he] at hlen; simp at hlen; omega
        · intro vs hvs
          obtain ⟨vs₁, vs₂, rfl, h₁, -⟩ := forall₂_append_left_split hvs
          have : vs₁ = rs := by
            apply List.ext_getElem h₁.length_eq.symm
            intro q hq1 hq2
            obtain ⟨b, hb, hab⟩ := f2_get h₁ (List.getElem?_eq_getElem hq2)
            rw [List.getElem?_eq_getElem hq1] at hb
            cases hb
            exact Test.LBEval.deterministic hab (cy _ (List.getElem_mem hq2)).2
          subst this
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          exact halt
    obtain ⟨u, hu, hru⟩ := hwrap m₂ (by omega) r g₃
    refine ⟨u, .iota hfl hdv hpp hbl (by simp; omega) (by simp [hdl]; omega)
      (by unfold iotaRed; rw [hdl]; exact hu), vrt_mono hru (by omega)⟩
  | iotaSing _ g₁ _ _ _ =>
    have e := Test.LBEval.deterministic g₁.toEval hw
    subst e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw', _⟩ := vrt_ind_inv hvw
    exact absurd hw'.symm (mkApps_construct_ne_box _)
  | atom h => simp [lbAtom] at h

/-- **The nested β-form over closed values** evaluates as the substituted body, in at most as
many steps. -/
theorem lbevalN_recApps_vals :
    ∀ (es : List LBTerm) (b r : LBTerm) (i : Nat),
      (∀ e ∈ es, closedn 0 e = true ∧ ∀ y n, LBEvalN fl lenv e y n → y = e) →
      LBEvalN fl lenv (recApps 0 es b) r i → ∃ i', i' ≤ i ∧ LBEvalN fl lenv (substl es.reverse b) r i'
  | [], b, r, i, _, h => ⟨i, Nat.le_refl _, by simpa [recApps, substl] using h⟩
  | e :: es, b, r, i, hes, h => by
    have he := hes e List.mem_cons_self
    have hes' : ∀ x ∈ es, closedn 0 x = true ∧ ∀ y n, LBEvalN fl lenv x y n → y = x :=
      fun x hx => hes x (List.mem_cons_of_mem _ hx)
    have hesc : ∀ x ∈ es, closedn 0 x = true := fun x hx => (hes' x hx).1
    simp only [recApps, lbLift_zero] at h
    obtain ⟨e', n₁, n₂, h₁, h₂, hn⟩ := lbevalN_beta_inv' h
    have hee := (he.2 e' n₁ h₁).symm
    subst hee
    rw [recApps_closed_eq es 1 0 b hesc] at h₂
    have hc := csubst_recApps he.1 es 0 0 b
    simp only [Nat.zero_add, Nat.add_zero] at hc
    rw [hc] at h₂
    have hmap : es.map (csubst e 0) = es := by
      conv => rhs; rw [← List.map_id es]
      apply List.map_congr_left
      intro x hx
      exact TargetSubst.csubst_closedn e x 0 0 (hesc x hx) (Nat.le_refl _)
    rw [hmap] at h₂
    obtain ⟨i', hi', h'⟩ := lbevalN_recApps_vals es _ r n₂ hes' h₂
    refine ⟨i', by omega, ?_⟩
    have hr : (e :: es).reverse = es.reverse ++ (e :: List.nil) := by simp
    rw [hr, ← substl_substlK es.reverse (e :: List.nil) b es.length (by simp)
      (fun x hx => hesc x (List.mem_reverse.mp hx)) (by simpa using he.1)]
    exact h'

/-- A relation with a right term gives one with its value, at the index left after its
evaluation. -/
theorem crt_of_eval_right {k n : Nat} {A : TyC} {a b w : LBTerm} (h : CRT fl lenv T k A a b)
    (hb : LBEvalN fl lenv b w n) (hw : LBEval fl lenv w w) (hn : n ≤ k) :
    CRT fl lenv T (k - n) A a w := by
  intro i hi r hr
  obtain rfl := Test.LBEval.deterministic hr.toEval hw
  obtain ⟨v, hv, hrel⟩ := h n hn r hb
  exact ⟨v, hv, vrt_mono hrel (by omega)⟩

theorem closedn_wrapMinor' {k L nf : Nat} {a : LBTerm} (hnf : nf ≤ L) (ha : closedn (k + L) a = true) :
    closedn k (wrapMinor L nf a) = true := by
  unfold wrapMinor
  rw [closedn_lams]
  refine cl_mkApps.mpr ⟨ha, fun x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  have := List.mem_range.mp hq
  simp [closedn]; omega

/-- The wrapped minors of the erased `casesOn` value. -/
def casesMinors (n : Nat) (Ls nfs : Nat → Nat) : List LBTerm :=
  List.ofFn fun i : Fin n => wrapMinor (Ls i) (nfs i) (.bvar (Ls i + (n - 1 - i)))

/-- **A left `case` against the erased `casesOn` spine under `recEnc`** (typed, λ□ level): the
λ-telescope of `casesOn`'s value applied to closed argument terms; the major and the
alternatives are related to the corresponding arguments. -/
theorem crt_casesOnSpineT (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {k : Nat} {I : InductiveId} {ps : List TyC} {pars : Nat} {B : TyC} {nm na : BinderName}
    {brsL brsF : List (List BinderName × LBTerm)} {d : LBTerm} {p n D : Nat} {Ls nfs : Nat → Nat}
    {args : List LBTerm}
    (hnf : ∀ i, nfs i ≤ Ls i) (hD : D = p + 2 + n) (hlen : args.length = D)
    (hca : ∀ a ∈ args, closedn 0 a = true)
    (hF : closedn n (caseFix nm na I pars brsF) = true)
    (hmaj : CRT fl lenv T k (.ind I ps) d (args.getD (p + 1) .box))
    (hshape : ∀ c nsF bF, brsF[c]? = some (nsF, bF) → c < n ∧ ∃ rest,
      bF = mkApps (.bvar (nsF.length + 2 + (n - 1 - c))) (fieldVars nsF.length ++ rest) ∧
      (∀ t ∈ rest, BrArg nsF.length t) ∧ Ls c = nsF.length + rest.length ∧ nfs c = nsF.length)
    (halt : ∀ c nsF bF, brsF[c]? = some (nsF, bF) → ∃ (nsL : List BinderName) (bL : LBTerm)
      (fts : List TyC), brsL[c]? = some (nsL, bL) ∧ nsL.length = nsF.length ∧
      T.sig I ps c = some fts ∧ fts.length = nsF.length ∧ ∃ fL : LBTerm,
      (∀ ls : List LBTerm, ls.length = nsF.length → (∀ x ∈ ls, closedn 0 x = true ∧ LBEval fl lenv x x) →
        ∀ u, LBEval fl lenv (mkApps fL ls) u → LBEval fl lenv (substl ls.reverse bL) u) ∧
      CRT fl lenv T k (piN fts B) fL (args.getD (p + 2 + c) .box)) :
    CRT fl lenv T k B (.case (I, pars) d brsL)
      (mkApps (lams D (recApps 0 (casesMinors n Ls nfs)
        (.app (caseFix nm na I pars brsF) (lbLift n 0 (.bvar n))))) args) := by
  intro i hi r hr
  have hcm : ∀ e ∈ casesMinors n Ls nfs, closedn D e = true := by
    intro e he
    simp only [casesMinors, List.mem_ofFn] at he
    obtain ⟨q, rfl⟩ := he
    refine closedn_wrapMinor' (hnf q) ?_
    simp [closedn]; omega
  have hml : (casesMinors n Ls nfs).length = n := by simp [casesMinors]
  have hX : closedn D (recApps 0 (casesMinors n Ls nfs)
      (.app (caseFix nm na I pars brsF) (lbLift n 0 (.bvar n)))) = true := by
    have := closedn_recApps D (casesMinors n Ls nfs) 0
      (.app (caseFix nm na I pars brsF) (lbLift n 0 (.bvar n))) hcm (by
      rw [hml]; simp only [closedn, Bool.and_eq_true, Nat.add_zero]
      refine ⟨TargetLift.closedn_mono _ _ _ hF (by omega), ?_⟩
      simp [lbLift, closedn]; omega)
    simpa using this
  have hne : args ≠ List.nil := by intro h; rw [h] at hlen; simp at hlen; omega
  obtain ⟨vs, i', hvl, hvs, hr'⟩ := lbevalN_mkApps_lams_argsN hcl hfl args _ r i hca
    (by rw [hlen]; exact hX) hne (by rw [hlen]; exact hr)
  -- the values of the arguments
  have hval : ∀ q, q < D → ∃ v m, vs[q]? = some v ∧ LBEvalN fl lenv (args.getD q .box) v m ∧
      m + i' < i ∧ closedn 0 v = true ∧ LBEval fl lenv v v := by
    intro q hq
    have ha : args[q]? = some (args.getD q .box) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    obtain ⟨v, m, hv, hev, hm⟩ := hvs q _ ha
    exact ⟨v, m, hv, hev, hm, LBEval.closed hcl hfl hev.toEval
      (hca _ (List.mem_of_getElem? ha)), hev.toEval.idem⟩
  have cvs : ∀ t ∈ vs.reverse, closedn 0 t = true := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp ht)
    obtain ⟨v, m, hv, -, -, hc, -⟩ := hval q (by omega)
    rw [List.getElem?_eq_getElem hq] at hv; cases hv; exact hc
  have hFn : closedn (casesMinors n Ls nfs).length (caseFix nm na I pars brsF) = true := by rw [hml]; exact hF
  rw [substl_recApps vs.reverse _ _ cvs, substlK_app, substlK_closed _ _ _ hFn, hml,
    substlK_lift _ _ _ cvs] at hr'
  -- the major's value
  obtain ⟨vm, mm, hvm, hevm, hmm, hcvm, hvvm⟩ := hval (p + 1) (by omega)
  have hbn : substl vs.reverse (.bvar n) = vm := by
    refine substl_bvar_of cvs ?_
    rw [List.getElem?_reverse' (i := n) (j := p + 1) (by omega)]
    exact hvm
  rw [hbn] at hr'
  -- the minors' values
  set es' := (casesMinors n Ls nfs).map (substl vs.reverse) with hes'
  have hesl : es'.length = n := by simp [hes', hml]
  have hesv : ∀ c, c < n → ∃ v, vs[p + 2 + c]? = some v ∧ es'[c]? = some (wrapMinor (Ls c) (nfs c) v) := by
    intro c hc
    obtain ⟨v, m, hv, -, -, -, -⟩ := hval (p + 2 + c) (by omega)
    refine ⟨v, hv, ?_⟩
    simp only [hes', casesMinors, List.getElem?_map, List.getElem?_ofFn, hc, dite_true, Option.map_some]
    congr 1
    refine substl_wrapMinor (hnf c) vs.reverse (n - 1 - c) v cvs ?_
    rw [List.getElem?_reverse' (i := n - 1 - c) (j := p + 2 + c) (by omega)]
    exact hv
  have hesc : ∀ e ∈ es', closedn 0 e = true ∧ ∀ y m, LBEvalN fl lenv e y m → y = e := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem he
    obtain ⟨v, hv, he'⟩ := hesv c (by omega)
    rw [List.getElem?_eq_getElem hc, Option.some.injEq] at he'
    rw [he']
    obtain ⟨_, _, hv', -, -, hcv, hvv⟩ := hval (p + 2 + c) (by omega)
    rw [hv] at hv'; cases hv'
    have hw := lbeval_wrapMinor (L := Ls c) (nf := nfs c) (hnf c) hvv
    exact ⟨closedn_wrapMinor (hnf c) hcv, fun y m hy => Test.LBEval.deterministic hy.toEval hw⟩
  obtain ⟨i'', hi'', hr''⟩ := lbevalN_recApps_vals es' _ r i' hesc hr'
  rw [substl_app, show lbLift n 0 vm = lbLift es'.reverse.length 0 vm by simp [hesl],
    substl_lift_self] at hr''
  have hj : i' + (k - i) ≤ k - mm := by omega
  have hd : CRT fl lenv T (i' + (k - i)) (.ind I ps) d vm :=
    crt_mono (crt_of_eval_right hmaj hevm hvvm (by omega)) hj
  have key := crt_caseFixWrap (j := i' + (k - i)) (brsL := brsL) hcl hfl hesl
    (fun e he => (hesc e he).1) hF hcvm hd (fun c nsF bF hb => by
      obtain ⟨hc, rest, hbF, hrest, hLs, hnfs⟩ := hshape c nsF bF hb
      obtain ⟨nsL, bL, fts, hbl, hnsl, hsig, hfts, fL, hfL, hal⟩ := halt c nsF bF hb
      obtain ⟨v, hv, hev⟩ := hesv c hc
      obtain ⟨_, mc, hv', hevc, hmc, hcv, hvv⟩ := hval (p + 2 + c) (by omega)
      rw [hv] at hv'; cases hv'
      refine ⟨hc, rest, v, nsL, bL, fts, hbF, hrest, by rw [← hLs, ← hnfs]; exact hev, hcv, hbl,
        hnsl, hsig, hfts, fL, hfL, fun j' hj' => ?_⟩
      exact crt_mono (crt_of_eval_right hal hevc hvv (by omega)) (by omega))
  obtain ⟨u, hu, hru⟩ := key i'' (by omega) r hr''
  exact ⟨u, hu, vrt_mono hru (by omega)⟩


/-- **The reduced `casesOn`** (typed, λ□ level): the left alternative applied to `□` for each
field against the right fixpoint over the wrapped alternative applied to the major, given the
shape of the right major's values (a spine of the one constructor, fields realizing `er`). -/
theorem crt_reducedFixWrap (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {j : Nat} {I : InductiveId} {pars : Nat} {B : TyC} {nm na : BinderName}
    {nsF : List BinderName} {rest : List LBTerm} {a altV w : LBTerm}
    (hF : closedn 1 (caseFix nm na I pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil)) = true)
    (hrest : ∀ t ∈ rest, BrArg nsF.length t) (hcw : closedn 0 w = true)
    (hcalt : closedn 0 altV = true) (hca : closedn 0 a = true)
    (hw : ∀ i, i ≤ j → ∀ w', LBEvalN fl lenv w w' i → ∃ pr rs : List LBTerm,
      w' = mkApps (.construct I 0 List.nil) (pr ++ rs) ∧ pr.length = pars ∧ rs.length = nsF.length ∧
      ∀ r ∈ rs, closedn 0 r = true ∧ LBEval fl lenv r r ∧ T.rz .er r)
    (hal : ∀ j', j' ≤ j → CRT fl lenv T j' (piN (List.replicate nsF.length .er) B) a altV) :
    CRT fl lenv T j B (mkApps a (List.replicate nsF.length .box))
      (.app (substl (wrapMinor (nsF.length + rest.length) nsF.length altV :: List.nil)
        (caseFix nm na I pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil))) w) := by
  intro i hi r hr
  set es : List LBTerm := (wrapMinor (nsF.length + rest.length) nsF.length altV :: List.nil) with hes
  have hesr : ∀ e ∈ es, closedn 0 e = true := by
    intro e he; simp [hes] at he; subst he; exact closedn_wrapMinor (by omega) hcalt
  have hcm := inst_closed (σ := es) hesr (by simp [hes]) hF
  unfold caseFix at hr hcm
  rw [substl_fix1] at hr hcm
  simp only [substlK_lambda] at hr hcm
  obtain ⟨w', n₀, n₁, h₀, h₁, hn⟩ := lbevalN_fixApp_inv' (by simp [cunfoldFix]; rfl) hr
  obtain ⟨pr, rs, rfl, hpr, hrs, hrv⟩ := hw n₀ (by omega) w' h₀
  have hw' : LBEval fl lenv (mkApps (.construct I 0 List.nil) (pr ++ rs))
      (mkApps (.construct I 0 List.nil) (pr ++ rs)) := h₀.toEval.idem
  have hcw' := LBEval.closed hcl hfl h₀.toEval hcw
  simp only [fixSubst, List.length_singleton, List.range_one, List.reverse_singleton,
    List.map_singleton, substl_lambda] at h₁
  obtain ⟨n₂, hn₂, h₂⟩ := lbevalN_beta_inv hw' h₁
  rw [csubst_substl1 hcw' _ _ (by simpa using hcm),
    substl_substlK _ _ _ 2 rfl (by simp [hcw', hcm]) hesr,
    substl_case, substl_bvar_of (by simp [hcw', hcm]; exact hesr) rfl] at h₂
  cases h₂ with
  | @iota _ _ c args m₁ _ cdecl₀ _ br _ m₂ _ g₁ hpp hbr' hlen1 hlen2 g₂ =>
    have e := Test.LBEval.deterministic g₁.toEval hw'
    obtain ⟨-, rfl, rfl⟩ := mkApps_construct_inj e
    rw [substlB_eq, List.getElem?_map] at hbr'
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hbr'
    subst hbr'
    have hdr : (pr ++ rs).drop pars = rs := by rw [← hpr]; simp
    have cy : ∀ t ∈ rs, closedn 0 t = true ∧ LBEval fl lenv t t :=
      fun t ht => ⟨(hrv t ht).1, (hrv t ht).2.1⟩
    simp only [iotaRed] at g₂
    rw [hdr] at g₂
    refine (fun g₃ => ?_) (branch_wrap_eval (q := 0) (L := nsF.length + rest.length) (altV := altV)
      hrs (fun t ht => (cy t ht).1) ?_ ?_ (by simpa using g₂))
    rotate_left
    · intro t ht
      simp only [List.cons_append, List.nil_append, List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      exacts [hcw', hcm, hesr t ht]
    · simp [hes]
    have hrestc : ∀ t ∈ rest.map (substl (rs.reverse ++ ([mkApps (.construct I 0 List.nil) (pr ++ rs),
        LBTerm.fix [{ name := nm, body := LBTerm.lambda na (substlK 2 es
          (LBTerm.case (I, pars) (LBTerm.bvar 0) ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil))) }] 0] ++ es))), closedn 0 t = true := by
      intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      refine brArg_substl_closed ?_ (by simp [hrs]) (hrest t₀ ht₀)
      intro x hx
      simp only [List.mem_append, List.mem_reverse, List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with hx | rfl | rfl | hx
      exacts [(cy x hx).1, hcw', hcm, hesr x hx]
    -- the alternative at `□` against the fields
    have halt : CRT fl lenv T (j - n₀) B (mkApps a (List.replicate nsF.length .box)) (mkApps altV rs) := by
      refine crt_mkApps hcl hfl (As := List.replicate nsF.length .er) (by simp) (by simp [hrs])
        (fun q A x x' hA hx hx' => ?_) (hal (j - n₀) (by omega))
      have hq : q < nsF.length := by simpa using (List.getElem?_eq_some_iff.mp hA).1
      simp [List.getElem?_replicate, hq] at hA hx
      subst hA hx
      have hm := List.mem_of_getElem? hx'
      refine ⟨rfl, (hrv x' hm).1, crt_of_vrt (.atom rfl) (hrv x' hm).2.1 ?_⟩
      rw [vrt_eq]; exact .er (hrv x' hm).1 (hrv x' hm).2.1 (hrv x' hm).2.2
    have hlen : (rs ++ rest.map (substl (rs.reverse ++ ([mkApps (.construct I 0 List.nil) (pr ++ rs),
        LBTerm.fix [{ name := nm, body := LBTerm.lambda na (substlK 2 es
          (LBTerm.case (I, pars) (LBTerm.bvar 0) ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil))) }] 0] ++ es)))).length =
        nsF.length + rest.length := by simp [hrs]
    have hwrap : CRT fl lenv T (j - n₀) B (mkApps a (List.replicate nsF.length .box))
        (mkApps (wrapMinor (nsF.length + rest.length) nsF.length altV)
          (rs ++ rest.map (substl (rs.reverse ++ ([mkApps (.construct I 0 List.nil) (pr ++ rs),
            LBTerm.fix [{ name := nm, body := LBTerm.lambda na (substlK 2 es
              (LBTerm.case (I, pars) (LBTerm.bvar 0) ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil))) }] 0] ++ es))))) := by
      by_cases hne : nsF.length + rest.length = 0
      · have h1 : rest = List.nil := List.eq_nil_of_length_eq_zero (by omega)
        have h2 : rs = List.nil := List.eq_nil_of_length_eq_zero (by omega)
        subst h1 h2
        simp only [List.length_nil, Nat.add_zero] at hne
        rw [hne] at halt ⊢
        simpa [wrapMinor, lams, mkApps] using halt
      · rw [← hlen]
        refine crt_wrapMinor hcl hfl hcalt ?_ ?_ (by rw [hlen]; omega) ?_
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          exacts [(cy x hx).1, hrestc x hx]
        · intro he; rw [he] at hlen; simp at hlen; omega
        · intro vs hvs
          obtain ⟨vs₁, vs₂, rfl, h₁, -⟩ := forall₂_append_left_split hvs
          have : vs₁ = rs := by
            apply List.ext_getElem h₁.length_eq.symm
            intro q hq1 hq2
            obtain ⟨b, hb, hab⟩ := f2_get h₁ (List.getElem?_eq_getElem hq2)
            rw [List.getElem?_eq_getElem hq1] at hb
            cases hb
            exact Test.LBEval.deterministic hab (cy _ (List.getElem_mem hq2)).2
          subst this
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          exact halt
    obtain ⟨u, hu, hru⟩ := hwrap m₂ (by omega) r g₃
    exact ⟨u, hu, vrt_mono hru (by omega)⟩
  | iotaSing _ g₁ _ _ _ =>
    have e := Test.LBEval.deterministic g₁.toEval hw'
    exact absurd e.symm (mkApps_construct_ne_box _)
  | atom h => simp [lbAtom] at h

/-- **The reduced `casesOn` against the erased `casesOn` spine under `recEnc`** (typed, λ□
level): the left alternative applied to `□` for each field, against the λ-telescope of
`casesOn`'s value (one constructor) applied to closed argument terms. -/
theorem crt_casesReducedSpineT (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {k : Nat} {I : InductiveId} {pars : Nat} {B : TyC} {nm na : BinderName}
    {nsF : List BinderName} {rest : List LBTerm} {a : LBTerm} {p n D : Nat} {Ls nfs : Nat → Nat}
    {args : List LBTerm} (hn1 : n = 1)
    (hnf : ∀ i, nfs i ≤ Ls i) (hD : D = p + 2 + n) (hlen : args.length = D)
    (hca : ∀ a ∈ args, closedn 0 a = true)
    (hF : closedn n (caseFix nm na I pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil)) = true)
    (hrest : ∀ t ∈ rest, BrArg nsF.length t) (hLs : Ls 0 = nsF.length + rest.length)
    (hnfs : nfs 0 = nsF.length) (hcla : closedn 0 a = true)
    (hmaj : ∀ i, i ≤ k → ∀ w', LBEvalN fl lenv (args.getD (p + 1) .box) w' i → ∃ pr rs : List LBTerm,
      w' = mkApps (.construct I 0 List.nil) (pr ++ rs) ∧ pr.length = pars ∧ rs.length = nsF.length ∧
      ∀ r ∈ rs, closedn 0 r = true ∧ LBEval fl lenv r r ∧ T.rz .er r)
    (halt : CRT fl lenv T k (piN (List.replicate nsF.length .er) B) a (args.getD (p + 2) .box)) :
    CRT fl lenv T k B (mkApps a (List.replicate nsF.length .box))
      (mkApps (lams D (recApps 0 (casesMinors n Ls nfs)
        (.app (caseFix nm na I pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil)) (lbLift n 0 (.bvar n))))) args) := by
  intro i hi r hr
  have hcm : ∀ e ∈ casesMinors n Ls nfs, closedn D e = true := by
    intro e he
    simp only [casesMinors, List.mem_ofFn] at he
    obtain ⟨q, rfl⟩ := he
    refine closedn_wrapMinor' (hnf q) ?_
    simp [closedn]; omega
  have hml : (casesMinors n Ls nfs).length = n := by simp [casesMinors]
  have hX : closedn D (recApps 0 (casesMinors n Ls nfs)
      (.app (caseFix nm na I pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil)) (lbLift n 0 (.bvar n)))) = true := by
    have := closedn_recApps D (casesMinors n Ls nfs) 0
      (.app (caseFix nm na I pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil)) (lbLift n 0 (.bvar n))) hcm (by
      rw [hml]; simp only [closedn, Bool.and_eq_true, Nat.add_zero]
      refine ⟨TargetLift.closedn_mono _ _ _ hF (by omega), ?_⟩
      simp [lbLift, closedn]; omega)
    simpa using this
  have hne : args ≠ List.nil := by intro h; rw [h] at hlen; simp at hlen; omega
  obtain ⟨vs, i', hvl, hvs, hr'⟩ := lbevalN_mkApps_lams_argsN hcl hfl args _ r i hca
    (by rw [hlen]; exact hX) hne (by rw [hlen]; exact hr)
  -- the values of the arguments
  have hval : ∀ q, q < D → ∃ v m, vs[q]? = some v ∧ LBEvalN fl lenv (args.getD q .box) v m ∧
      m + i' < i ∧ closedn 0 v = true ∧ LBEval fl lenv v v := by
    intro q hq
    have ha : args[q]? = some (args.getD q .box) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    obtain ⟨v, m, hv, hev, hm⟩ := hvs q _ ha
    exact ⟨v, m, hv, hev, hm, LBEval.closed hcl hfl hev.toEval
      (hca _ (List.mem_of_getElem? ha)), hev.toEval.idem⟩
  have cvs : ∀ t ∈ vs.reverse, closedn 0 t = true := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp ht)
    obtain ⟨v, m, hv, -, -, hc, -⟩ := hval q (by omega)
    rw [List.getElem?_eq_getElem hq] at hv; cases hv; exact hc
  have hFn : closedn (casesMinors n Ls nfs).length (caseFix nm na I pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil)) = true := by rw [hml]; exact hF
  rw [substl_recApps vs.reverse _ _ cvs, substlK_app, substlK_closed _ _ _ hFn, hml,
    substlK_lift _ _ _ cvs] at hr'
  -- the major's value
  obtain ⟨vm, mm, hvm, hevm, hmm, hcvm, hvvm⟩ := hval (p + 1) (by omega)
  have hbn : substl vs.reverse (.bvar n) = vm := by
    refine substl_bvar_of cvs ?_
    rw [List.getElem?_reverse' (i := n) (j := p + 1) (by omega)]
    exact hvm
  rw [hbn] at hr'
  -- the minors' values
  set es' := (casesMinors n Ls nfs).map (substl vs.reverse) with hes'
  have hesl : es'.length = n := by simp [hes', hml]
  have hesv : ∀ c, c < n → ∃ v, vs[p + 2 + c]? = some v ∧ es'[c]? = some (wrapMinor (Ls c) (nfs c) v) := by
    intro c hc
    obtain ⟨v, m, hv, -, -, -, -⟩ := hval (p + 2 + c) (by omega)
    refine ⟨v, hv, ?_⟩
    simp only [hes', casesMinors, List.getElem?_map, List.getElem?_ofFn, hc, dite_true, Option.map_some]
    congr 1
    refine substl_wrapMinor (hnf c) vs.reverse (n - 1 - c) v cvs ?_
    rw [List.getElem?_reverse' (i := n - 1 - c) (j := p + 2 + c) (by omega)]
    exact hv
  have hesc : ∀ e ∈ es', closedn 0 e = true ∧ ∀ y m, LBEvalN fl lenv e y m → y = e := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem he
    obtain ⟨v, hv, he'⟩ := hesv c (by omega)
    rw [List.getElem?_eq_getElem hc, Option.some.injEq] at he'
    rw [he']
    obtain ⟨_, _, hv', -, -, hcv, hvv⟩ := hval (p + 2 + c) (by omega)
    rw [hv] at hv'; cases hv'
    have hw := lbeval_wrapMinor (L := Ls c) (nf := nfs c) (hnf c) hvv
    exact ⟨closedn_wrapMinor (hnf c) hcv, fun y m hy => Test.LBEval.deterministic hy.toEval hw⟩
  obtain ⟨i'', hi'', hr''⟩ := lbevalN_recApps_vals es' _ r i' hesc hr'
  rw [substl_app, show lbLift n 0 vm = lbLift es'.reverse.length 0 vm by simp [hesl],
    substl_lift_self] at hr''
  have hj : i' + (k - i) ≤ k - mm := by omega
  subst hn1
  obtain ⟨v, hv, hev⟩ := hesv 0 (by omega)
  obtain ⟨_, mc, hv', hevc, hmc, hcv, hvv⟩ := hval (p + 2 + 0) (by omega)
  rw [hv] at hv'; cases hv'
  have hes1 : es' = wrapMinor (nsF.length + rest.length) nsF.length v :: List.nil := by
    apply List.ext_getElem (by simp [hesl])
    intro q h1 h2
    have hq : q = 0 := by simp [hesl] at h1; omega
    subst hq
    rw [List.getElem?_eq_getElem h1, hLs, hnfs] at hev
    simpa using hev
  rw [hes1] at hr''
  have key := crt_reducedFixWrap (j := i' + (k - i)) (a := a) (altV := v) hcl hfl hF hrest hcvm hcv hcla
    (fun i₀ hi₀ w' hw' => by
      have := Test.LBEval.deterministic hw'.toEval hvvm
      subst this
      obtain ⟨pr, rs, h1, h2, h3, h4⟩ := hmaj mm (by omega) _ hevm
      exact ⟨pr, rs, h1, h2, h3, h4⟩)
    (fun j' hj' => crt_mono (crt_of_eval_right halt (by simpa using hevc) hvv (by omega)) (by omega))
  obtain ⟨u, hu, hru⟩ := key i'' (by omega) r (by simpa using hr'')
  exact ⟨u, hu, vrt_mono hru (by omega)⟩

/-! ## Named λ-telescopes -/

/-- A λ-telescope with the given binder names. -/
def lamsN (ns : List BinderName) (b : LBTerm) : LBTerm := ns.foldr (fun na b => .lambda na b) b

theorem csubst_lamsN (y : LBTerm) : ∀ (ns : List BinderName) (k : Nat) (b : LBTerm),
    csubst y k (lamsN ns b) = lamsN ns (csubst y (k + ns.length) b)
  | [], k, b => rfl
  | na :: ns, k, b => by
    show LBTerm.lambda na (csubst y (k + 1) (lamsN ns b)) = LBTerm.lambda na (lamsN ns _)
    rw [csubst_lamsN y ns (k + 1) b]
    simp only [List.length_cons]
    rw [Nat.add_assoc, Nat.add_comm 1 ns.length]

theorem closedn_lamsN : ∀ (ns : List BinderName) (k : Nat) (b : LBTerm),
    closedn k (lamsN ns b) = closedn (k + ns.length) b
  | [], k, b => rfl
  | na :: ns, k, b => by
    show closedn (k + 1) (lamsN ns b) = _
    rw [closedn_lamsN ns (k + 1) b]; simp only [List.length_cons]; rw [Nat.add_assoc, Nat.add_comm 1]

/-- Replacing the function of an application by a term with the same values. -/
theorem lbeval_app_fun_congr {f f₂ a u : LBTerm} (H : ∀ X, LBEval fl lenv f X → LBEval fl lenv f₂ X)
    (h : LBEval fl lenv (.app f a) u) : LBEval fl lenv (.app f₂ a) u := by
  cases h with
  | box h₁ h₂ => exact .box (H _ h₁) h₂
  | beta h₁ h₂ h₃ => exact .beta (H _ h₁) h₂ h₃
  | fix hg h₁ h₂ hu h₃ => exact .fix hg (H _ h₁) h₂ hu h₃
  | fixValue hg h₁ h₂ hu hl => exact .fixValue hg (H _ h₁) h₂ hu hl
  | fix' hg h₁ hu h₂ h₃ => exact .fix' hg (H _ h₁) hu h₂ h₃
  | construct hb hl h₁ hlt h₂ => exact .construct hb hl (H _ h₁) hlt h₂
  | appCong h₁ hn h₂ => exact .appCong (H _ h₁) hn h₂
  | atom h => simp [lbAtom] at h

theorem lbeval_mkApps_fun_congr {f f₂ : LBTerm} (H : ∀ X, LBEval fl lenv f X → LBEval fl lenv f₂ X) :
    ∀ (as : List LBTerm) (u : LBTerm), LBEval fl lenv (mkApps f as) u → LBEval fl lenv (mkApps f₂ as) u := by
  intro as
  induction as using es_rev_ind with
  | hnil => intro u h; exact H u h
  | hsnoc as z ih =>
    intro u h
    rw [es_mkApps_snoc] at h ⊢
    exact lbeval_app_fun_congr ih h

/-- A β-redex with a value argument has the values of its contractum. -/
theorem lbeval_beta_val {na : BinderName} {Y a X : LBTerm} (ha : LBEval fl lenv a a)
    (h : LBEval fl lenv (.app (.lambda na Y) a) X) : LBEval fl lenv (csubst a 0 Y) X := by
  have lam_inv : ∀ {w : LBTerm}, LBEval fl lenv (.lambda na Y) w → w = .lambda na Y :=
    fun h => Test.LBEval.deterministic h (.atom rfl)
  cases h with
  | beta h₁ h₂ h₃ =>
    have e := lam_inv h₁; cases e
    rw [Test.LBEval.deterministic h₂ ha] at h₃; exact h₃
  | box h₁ _ => cases lam_inv h₁
  | fix _ h₁ _ _ _ => exact absurd (lam_inv h₁) (mkApps_fix_ne_lam _)
  | fixValue _ h₁ _ _ _ => exact absurd (lam_inv h₁) (mkApps_fix_ne_lam _)
  | fix' _ h₁ _ _ _ => cases lam_inv h₁
  | construct _ _ h₁ _ _ =>
    have := congrArg headOf (lam_inv h₁)
    simp [headOf_mkApps, headOf] at this
  | appCong h₁ hn _ => rw [lam_inv h₁] at hn; simp [isLambdaT] at hn
  | atom h => simp [lbAtom] at h

/-- **A named λ-telescope applied to as many values** has the values of the substituted body. -/
theorem lbeval_lamsNApp_inv :
    ∀ (ns : List BinderName) (as : List LBTerm) (X u : LBTerm), ns.length = as.length →
      (∀ x ∈ as, closedn 0 x = true ∧ LBEval fl lenv x x) →
      LBEval fl lenv (mkApps (lamsN ns X) as) u → LBEval fl lenv (substl as.reverse X) u
  | [], [], X, u, _, _, h => by simpa [lamsN, mkApps, substl] using h
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | na :: ns, a :: as, X, u, hl, has, h => by
    have ha := has a List.mem_cons_self
    have has' : ∀ x ∈ as, closedn 0 x = true ∧ LBEval fl lenv x x :=
      fun x hx => has x (List.mem_cons_of_mem _ hx)
    have h' : LBEval fl lenv (mkApps (lamsN ns (csubst a ns.length X)) as) u := by
      refine lbeval_mkApps_fun_congr (f := .app (.lambda na (lamsN ns X)) a) (fun Z hZ => ?_) as u h
      have := lbeval_beta_val ha.2 hZ
      rwa [csubst_lamsN, Nat.zero_add] at this
    have ih := lbeval_lamsNApp_inv ns as (csubst a ns.length X) u (by simpa using hl) has' h'
    have hl' : ns.length = as.length := by simpa using hl
    rw [List.reverse_cons, ← substl_substlK as.reverse (a :: List.nil) X as.length (by simp)
      (fun t ht => (has' t (List.mem_reverse.mp ht)).1) (by simpa using ha.1)]
    rw [hl'] at ih
    exact ih

end NaturalModel.EraseSim4
