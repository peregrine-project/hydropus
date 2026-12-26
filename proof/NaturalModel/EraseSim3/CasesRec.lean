import NaturalModel.EraseSim3.RecHeadEnc

/-!
# `case` against the recursor encoding (λ□ level)

Lean's `T.casesOn` is a definition through `T.rec` whose minors ignore the induction hypotheses
(`fun fields ihs => alt fields`). On the right the fixpoint computes the induction hypotheses
(call by value) and the wrapped minor discards them; on the left λ□'s `case` selects the branch.
`lbevalN_mkApps_lams_args`: a λ-telescope applied to as many closed argument terms evaluates the
arguments and then the substituted body, in at most as many steps. `cr_casesRec`: a left `case`
against the right fixpoint of a `case` (`caseFix`) applied to the major, given the relation of
the branches at related fields and at arbitrary values of the fix variable.
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem forall₂_eval_closed (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) :
    ∀ {as vs : List LBTerm}, List.Forall₂ (fun a v => LBEval fl lenv a v) as vs →
      (∀ a ∈ as, closedn 0 a = true) → ∀ v ∈ vs, closedn 0 v = true
  | _, _, .nil, _, v, hv => by cases hv
  | _, _, .cons h hs, has, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact LBEval.closed hcl hfl h (has _ List.mem_cons_self)
    · exact forall₂_eval_closed hcl hfl hs (fun a ha => has a (List.mem_cons_of_mem _ ha)) v hv

/-- **A λ-telescope applied to argument terms.** -/
theorem lbevalN_mkApps_lams_args (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) :
    ∀ (as : List LBTerm) (X r : LBTerm) (i : Nat), (∀ a ∈ as, closedn 0 a = true) →
    closedn as.length X = true → as ≠ [] →
    LBEvalN fl lenv (mkApps (lams as.length X) as) r i →
    ∃ vs i', i' < i ∧ List.Forall₂ (fun a v => LBEval fl lenv a v) as vs ∧
      LBEvalN fl lenv (substl vs.reverse X) r i'
  | [], _, _, _, _, _, h, _ => absurd rfl h
  | [a], X, r, i, has, hX, _, h => by
    simp only [List.length_singleton, lams_succ, lams, List.replicate_zero, List.foldr_nil,
      mkApps] at h
    obtain ⟨a', n₁, n₂, ha, hb, hn⟩ := (lbevalN_beta_inv' (fl := fl) (lenv := lenv) h)
    exact ⟨[a'], n₂, by omega, .cons ha.toEval .nil, by simpa [substl] using hb⟩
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
    obtain ⟨vs, i', hi', hvs, hr⟩ := lbevalN_mkApps_lams_args hcl hfl (b :: as)
      (csubst a' (as.length + 1) X) r (i - j) hrest (by simpa using hX') (List.cons_ne_nil _ _)
      (by rw [List.length_cons, lams_succ]; exact h')
    refine ⟨a' :: vs, i', by omega, .cons ha.toEval hvs, ?_⟩
    have hvl : vs.length = as.length + 1 := by rw [← hvs.length_eq]; rfl
    have hvc : ∀ t ∈ vs.reverse, closedn 0 t = true := fun t ht =>
      forall₂_eval_closed hcl hfl hvs hrest t (List.mem_reverse.mp ht)
    rw [List.reverse_cons, ← substl_substlK vs.reverse ([a']) X (as.length + 1) (by simp [hvl]) hvc
      (by simpa using hca')]
    exact hr

end NaturalModel.EraseSim3

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **A left `case` against the recursor's fixpoint** (λ□ level): the right fixpoint of a
`case` with minors `ws` applied to the major, given the relation of the branches at related
fields, at every value of the fix variable and of the major. -/
theorem cr_casesRec (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {j : Nat}
    {ind : InductiveId} {pars : Nat} {nm na : BinderName}
    {brsL brsF : List (List BinderName × LBTerm)} {ws : List LBTerm} {d M : LBTerm}
    (hws : ∀ w ∈ ws, closedn 0 w = true) (hcF : closedn ws.length (caseFix nm na ind pars brsF) = true)
    (hcM : closedn 0 M = true) (hdM : CR fl lenv j d M) (hnb : ∀ v, LBEval fl lenv d v → v ≠ .box)
    (hlen : brsL.length = brsF.length)
    (hbr : ∀ (c : Nat) nsL bL nsF bF, brsL[c]? = some (nsL, bL) → brsF[c]? = some (nsF, bF) →
      nsL.length = nsF.length ∧ ∀ j', j' ≤ j → ∀ xs ys (fm w : LBTerm), closedn 0 fm = true →
        closedn 0 w = true → VRels fl lenv j' xs ys → xs.length = nsF.length →
        CR fl lenv j' (substl xs.reverse bL) (substl (ys.reverse ++ w :: fm :: ws) bF)) :
    CR fl lenv j (.case (ind, pars) d brsL) (.app (substl ws (caseFix nm na ind pars brsF)) M) := by
  intro i hi r hr
  have hcm := inst_closed hws rfl hcF
  unfold caseFix at hr hcm
  rw [substl_fix1] at hr hcm
  simp only [substlK_lambda] at hr hcm
  obtain ⟨w, n₀, n₁, h₀, h₁, hn⟩ := lbevalN_fixApp_inv' (by simp [cunfoldFix]; rfl) hr
  obtain ⟨v, hd, hvw⟩ := hdM n₀ (by omega) w h₀
  have hw : LBEval fl lenv w w := h₀.toEval.idem
  have hcw : closedn 0 w = true := LBEval.closed hcl hfl h₀.toEval hcM
  have hnb' := hnb v hd
  simp only [fixSubst, List.length_singleton, List.range_one, List.reverse_singleton,
    List.map_singleton, substl_lambda] at h₁
  obtain ⟨n₂, hn₂, h₂⟩ := lbevalN_beta_inv hw h₁
  rw [csubst_substl1 hcw _ _ (by simpa using hcm),
    substl_substlK _ _ _ 2 rfl (by simp [hcw, hcm]) hws,
    substl_case, substl_bvar_of (by simp [hcw, hcm]; exact hws) rfl] at h₂
  cases h₂ with
  | @iota _ _ c args m₁ _ cdecl _ br _ m₂ _ g₁ hpp hbr' hlen1 hlen2 g₂ =>
    have e := Test.LBEval.deterministic g₁.toEval hw
    subst e
    rcases vrel_inv_ctorApp hvw with rfl | ⟨argsl, rfl, hargs, hpos⟩
    · exact absurd rfl hnb'
    · rw [substlB_eq, List.getElem?_map] at hbr'
      obtain ⟨⟨nsF, bF⟩, hbF, rfl⟩ := Option.map_eq_some_iff.mp hbr'
      have hcL : c < brsL.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hbF).1
      obtain ⟨⟨nsL, bL⟩, hbL⟩ : ∃ p, brsL[c]? = some p := ⟨_, List.getElem?_eq_getElem hcL⟩
      obtain ⟨hns, H⟩ := hbr c nsL bL nsF bF hbL hbF
      have hxy := forall₂_fields hargs hpos (ctor_npars hpp) (Nat.le_refl (j - n₀))
      have hl := hargs.length_eq
      have hyl : (args.drop pars).length = nsF.length := by simpa using hlen2
      have cy : ∀ t ∈ (args.drop pars).reverse, closedn 0 t = true := fun t ht =>
        (forall₂_mem_left hxy.flip t (List.mem_reverse.mp ht)).choose_spec.2.1
      simp only [iotaRed] at g₂
      rw [substl_substlK _ _ _ nsF.length (by simp [hyl]) cy (by simp [hcw, hcm]; exact hws)] at g₂
      have hdl : (argsl.drop pars).length = nsF.length := by
        rw [List.length_drop, hl, ← List.length_drop, hyl]
      obtain ⟨v', hv', hrel⟩ := H (j - n₀) (by omega) (argsl.drop pars) (args.drop pars) _ _ hcm hcw hxy
        hdl m₂ (by omega) r g₂
      exact ⟨v', .iota hfl hd hpp hbL (by rw [hl]; exact hlen1) (by rw [hdl, hns]) hv',
        vrel_mono hrel (by omega)⟩
  | iotaSing _ g₁ _ _ _ =>
    have e := Test.LBEval.deterministic g₁.toEval hw
    subst e
    exfalso
    rcases vrel_cases hvw with h | ⟨_, _, _, _, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact hnb' h
    · cases h
    · simp [isConstructApp, headOf] at h
    · simp [isFixApp, headOf, isFixT] at h
  | atom h => simp [lbAtom] at h

end NaturalModel.EraseSim3

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- The minor `fun fields ihs => alt fields` of `casesOn`, erased: `n` λs (fields and induction
hypotheses) around the closed alternative `a` applied to the first `nf` of them. -/
def wrapMinor (n nf : Nat) (a : LBTerm) : LBTerm :=
  lams n (mkApps a ((List.range nf).map fun p => .bvar (n - 1 - p)))

/-- **A wrapped minor discards the induction hypotheses**: applied to argument terms, it computes
the alternative at the values of the first `nf` arguments. -/
theorem cr_wrapMinor (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {j : Nat}
    {a l : LBTerm} {nf : Nat} {as : List LBTerm} (ha : closedn 0 a = true)
    (has : ∀ x ∈ as, closedn 0 x = true) (hne : as ≠ []) (hnf : nf ≤ as.length)
    (h : ∀ vs, List.Forall₂ (fun x v => LBEval fl lenv x v) as vs → CR fl lenv j l (mkApps a (vs.take nf))) :
    CR fl lenv j l (mkApps (wrapMinor as.length nf a) as) := by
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
  exact ⟨v, hv, vrel_mono hrel (by omega)⟩

end NaturalModel.EraseSim3

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem fieldsBranch_eq {ys σ₀ : List LBTerm} {B : Nat} {w₀ : LBTerm} (hyl : ys.length = B)
    (cy : ∀ t ∈ ys, closedn 0 t = true) (cσ₀ : ∀ t ∈ σ₀, closedn 0 t = true) (h2 : σ₀[2]? = some w₀) :
    substl (ys.reverse ++ σ₀) (mkApps (.bvar (B + 2)) ((List.range B).map fun q => .bvar (B - 1 - q))) =
      mkApps w₀ ys := by
  have cσ : ∀ t ∈ ys.reverse ++ σ₀, closedn 0 t = true := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    exacts [cy t (List.mem_reverse.mp h), cσ₀ t h]
  rw [EraseSim2.substl_mkApps, substl_bvar_of cσ (by rw [idx_minor (by simp [hyl]) 2]; exact h2)]
  congr 1
  apply List.ext_getElem (by simp [hyl])
  intro q h1 h2'
  simp only [List.getElem_map, List.getElem_range]
  simp only [List.length_map, List.length_range] at h1
  exact substl_bvar_of cσ (by rw [idx_field hyl h1]; exact List.getElem?_eq_getElem h2')

/-- **`casesReduced` against the recursor's fixpoint** (λ□ level): the pipeline's reduced form
`alt □ … □` (the discriminant dropped) against the right fixpoint of a one-constructor `case` with
the wrapped minor, applied to the major. No condition on the left major is needed: the left side
does not inspect it, and `□` is related to every right field. -/
theorem cr_casesReducedRec (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {j : Nat} {ind : InductiveId} {pars : Nat} {nm na : BinderName} {ns : List BinderName}
    {M l : LBTerm} {w₀ : LBTerm} (hw₀ : closedn 0 w₀ = true)
    (hcF : closedn 1 (caseFix nm na ind pars ([(ns, mkApps (.bvar (ns.length + 2))
      ((List.range ns.length).map fun q => .bvar (ns.length - 1 - q)))])) = true)
    (hcM : closedn 0 M = true)
    (hbr : ∀ j', j' ≤ j → ∀ ys : List LBTerm, ys.length = ns.length →
      (∀ y ∈ ys, closedn 0 y = true) → CR fl lenv j' l (mkApps w₀ ys)) :
    CR fl lenv j l (.app (substl ([w₀]) (caseFix nm na ind pars ([(ns, mkApps (.bvar (ns.length + 2))
      ((List.range ns.length).map fun q => .bvar (ns.length - 1 - q)))]))) M) := by
  intro i hi r hr
  have hcm := inst_closed (σ := [w₀]) (by simpa using hw₀) rfl hcF
  unfold caseFix at hr hcm
  rw [substl_fix1] at hr hcm
  simp only [substlK_lambda] at hr hcm
  obtain ⟨w, n₀, n₁, h₀, h₁, hn⟩ := lbevalN_fixApp_inv' (by simp [cunfoldFix]; rfl) hr
  have hw : LBEval fl lenv w w := h₀.toEval.idem
  have hcw : closedn 0 w = true := LBEval.closed hcl hfl h₀.toEval hcM
  simp only [fixSubst, List.length_singleton, List.range_one, List.reverse_singleton,
    List.map_singleton, substl_lambda] at h₁
  obtain ⟨n₂, hn₂, h₂⟩ := lbevalN_beta_inv hw h₁
  rw [csubst_substl1 hcw _ _ (by simpa using hcm),
    substl_substlK _ _ _ 2 rfl (by simp [hcw, hcm]) (by simpa using hw₀),
    substl_case, substl_bvar_of (by simp [hcw, hcm, hw₀]) rfl] at h₂
  cases h₂ with
  | @iota _ _ c args m₁ _ cdecl _ br _ m₂ _ g₁ hpp hbr' hlen1 hlen2 g₂ =>
    have e := Test.LBEval.deterministic g₁.toEval hw
    subst e
    rw [substlB_eq, List.getElem?_map] at hbr'
    obtain ⟨⟨ns', b⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp hbr'
    obtain ⟨rfl, -⟩ : c = 0 ∧ True := by
      rcases c with _ | c
      · exact ⟨rfl, trivial⟩
      · simp at hb
    simp at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hyl : (args.drop pars).length = ns.length := by simpa using hlen2
    have cy : ∀ t ∈ args.drop pars, closedn 0 t = true := fun t ht =>
      (cl_mkApps.mp hcw).2 t (List.mem_of_mem_drop ht)
    simp only [iotaRed] at g₂
    rw [substl_substlK _ _ _ ns.length (by simp [hyl]) (fun t ht => cy t (List.mem_reverse.mp ht))
      (by simp [hcw, hcm, hw₀])] at g₂
    rw [fieldsBranch_eq hyl (fun t ht => cy t ht) (by simp [hcw, hcm, hw₀]) rfl] at g₂
    obtain ⟨v, hv, hrel⟩ := hbr j (Nat.le_refl _) _ hyl cy m₂ (by omega) r g₂
    exact ⟨v, hv, vrel_mono hrel (by omega)⟩
  | iotaSing _ g₁ hip hb1 g₂ =>
    rw [substlB_eq] at hb1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb1
    obtain ⟨hns, hf⟩ := Prod.ext_iff.mp hb1
    simp only at hns hf
    subst hns
    rw [← hf, substl_substlK _ _ _ ns.length (by simp)
      (fun t ht => by rw [List.eq_of_mem_replicate ht]; rfl) (by simp [hcw, hcm, hw₀])] at g₂
    rw [show List.replicate ns.length LBTerm.box = (List.replicate ns.length LBTerm.box).reverse by simp,
      fieldsBranch_eq (by simp) (fun t ht => by rw [List.eq_of_mem_replicate ht]; rfl)
        (by simp [hcw, hcm, hw₀]) rfl] at g₂
    obtain ⟨v, hv, hrel⟩ := hbr j (Nat.le_refl _) _ (by simp)
      (fun t ht => by rw [List.eq_of_mem_replicate ht]; rfl) _ (by omega) r g₂
    exact ⟨v, hv, vrel_mono hrel (by omega)⟩
  | atom h => simp [lbAtom] at h

end NaturalModel.EraseSim3
