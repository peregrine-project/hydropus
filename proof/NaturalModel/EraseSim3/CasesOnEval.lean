import NaturalModel.EraseSim3.CasesOnMinor

/-!
# Evaluation of the right side of a `casesOn` spine

The right side of `casesOn ps mot maj alts` under `recHeadEnc` is the erased value of `casesOn`
(`erG_casesOn_full`), a λ-telescope over `mkApps (λ^N. F) (wraps ++ [#n])`, applied to the erased
arguments. `cr_lamsApp`: a telescope applied to as many arguments is related as soon as the
substituted body is, at the values of the arguments. `cr_headApp`: a spine whose head has a
single value, which is an atom, is related as soon as the spine at that value is.
`cr_lamsFixApp`: the closed head `λ^N. fix` applied to `N` values and a major, against
`fix[values] major` (the form of `cr_casesRec`). `cr_of_eval`: a relation at every index passes
to the value of the right side.
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- A λ-telescope applied to as many closed arguments. -/
theorem cr_lamsApp (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {j : Nat}
    {X l : LBTerm} {as : List LBTerm} (has : ∀ x ∈ as, closedn 0 x = true) (hne : as ≠ [])
    (hX : closedn as.length X = true)
    (h : ∀ vs, List.Forall₂ (fun x v => LBEval fl lenv x v) as vs → CR fl lenv j l (substl vs.reverse X)) :
    CR fl lenv j l (mkApps (lams as.length X) as) := by
  intro i hi r hr
  obtain ⟨vs, i', hi', hvs, hr'⟩ := lbevalN_mkApps_lams_args hcl hfl as _ r i has hX hne hr
  obtain ⟨v, hv, hrel⟩ := h vs hvs i' (by omega) r hr'
  exact ⟨v, hv, vrel_mono hrel (by omega)⟩

theorem substl_fix_eq : ∀ (σ : List LBTerm) (m : List (@FixDef LBTerm)) (idx : Nat),
    ∃ m', substl σ (.fix m idx) = .fix m' idx
  | [], m, idx => ⟨m, rfl⟩
  | u :: σ, m, idx => substl_fix_eq σ _ idx

/-- A spine whose head has the single value `hv₀`, an atom. -/
theorem cr_headApp {j : Nat} {h hv₀ l : LBTerm} {args : List LBTerm}
    (hev : ∀ hv n, LBEvalN fl lenv h hv n → hv = hv₀) (h₀ : LBEvalN fl lenv hv₀ hv₀ 0)
    (H : CR fl lenv j l (mkApps hv₀ args)) : CR fl lenv j l (mkApps h args) := by
  intro i hi r hr
  obtain ⟨hv, n, hh, hn, hr'⟩ := lbevalN_mkApps_head_inv (fun hv n hh => by
    rw [hev hv n hh]; exact h₀) args r i hr
  rw [hev hv n hh] at hr'
  obtain ⟨v, hv', hrel⟩ := H (i - n) (by omega) r hr'
  exact ⟨v, hv', vrel_mono hrel (by omega)⟩

/-- **The closed head `λ^N. fix` at `N` values and a major.** -/
theorem cr_lamsFixApp (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {j : Nat} {l m : LBTerm} {es : List LBTerm} {defs : List (@FixDef LBTerm)} {idx : Nat}
    (hes : ∀ e ∈ es, closedn 0 e = true) (hev : ∀ e ∈ es, LBEval fl lenv e e) (hne : es ≠ [])
    (hF : closedn es.length (.fix defs idx) = true)
    (H : CR fl lenv j l (.app (substl es.reverse (.fix defs idx)) m)) :
    CR fl lenv j l (mkApps (lams es.length (.fix defs idx)) (es ++ [m])) := by
  obtain ⟨m', hm'⟩ := substl_fix_eq es.reverse defs idx
  rw [RecEval.mkApps_append]
  refine cr_headApp (hv₀ := substl es.reverse (.fix defs idx)) ?_ (by rw [hm']; exact .atom rfl)
    (by simpa [mkApps] using H)
  intro hv n hh
  obtain ⟨vs, i', -, hvs, hr'⟩ := lbevalN_mkApps_lams_args hcl hfl es _ hv n hes hF hne hh
  have hvse : vs = es := by
    have : ∀ (as bs : List LBTerm), (∀ e ∈ as, LBEval fl lenv e e) →
        List.Forall₂ (fun a v => LBEval fl lenv a v) as bs → bs = as := by
      intro as bs ha hab
      induction hab with
      | nil => rfl
      | cons hx _ ih =>
        rw [ih (fun e he => ha e (List.mem_cons_of_mem _ he)),
          Test.LBEval.deterministic hx (ha _ List.mem_cons_self)]
    exact this es vs hev hvs
  subst hvse
  rw [hm'] at hr' ⊢
  exact (lbevalN_fix hr').1

/-- A relation at every index passes to a value of the right side. -/
theorem cr_of_eval {a b w : LBTerm} (hfl : fl.with_constructor_as_block = false)
    (h : ∀ k, CR fl lenv k a b) (hw : LBEval fl lenv b w) : ∀ j, CR fl lenv j a w := by
  intro j i hi r hr
  obtain ⟨n, hn⟩ := lbevalN_of_lbeval hfl hw
  have e : r = w := Test.LBEval.deterministic hr.toEval hw.idem
  subst e
  obtain ⟨v, hv, hrel⟩ := h (j + n + 1) n (by omega) r hn
  exact ⟨v, hv, vrel_mono hrel (by omega)⟩

theorem csubst_wrapMinor (u : LBTerm) (L nf K : Nat) (hnf : nf ≤ L) (a : LBTerm) :
    csubst u K (wrapMinor L nf a) = wrapMinor L nf (csubst u (K + L) a) := by
  unfold wrapMinor
  rw [csubst_lams, RecLam.csubst_mkApps, List.map_map]
  congr 2
  apply List.map_congr_left
  intro p hp
  have := List.mem_range.mp hp
  simp only [Function.comp_apply, csubst]
  have h1 : ¬ K + L = L - 1 - p := by omega
  have h2 : ¬ K + L < L - 1 - p := by omega
  simp [h1, h2]

theorem closedn_wrapMinor {L nf : Nat} {a : LBTerm} (hnf : nf ≤ L) (ha : closedn 0 a = true) :
    closedn 0 (wrapMinor L nf a) = true := by
  unfold wrapMinor
  rw [closedn_lams, Nat.zero_add]
  refine cl_mkApps.mpr ⟨TargetLift.closedn_mono _ 0 _ ha (Nat.zero_le _), fun x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  have := List.mem_range.mp hq
  simp [closedn]; omega

/-- A wrapped minor at a bound variable, under a closed substitution. -/
theorem substl_wrapMinor {L nf : Nat} (hnf : nf ≤ L) : ∀ (σ : List LBTerm) (k : Nat) (t : LBTerm),
    (∀ u ∈ σ, closedn 0 u = true) → σ[k]? = some t →
    substl σ (wrapMinor L nf (.bvar (L + k))) = wrapMinor L nf t
  | [], k, t, _, h => by simp at h
  | u :: σ, 0, t, hσ, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    show substl σ (csubst u 0 _) = _
    rw [csubst_wrapMinor u L nf 0 hnf, Nat.zero_add]
    simp only [csubst, Nat.add_zero, ite_true]
    exact substl_closed σ _ (closedn_wrapMinor hnf (hσ u List.mem_cons_self))
  | u :: σ, k + 1, t, hσ, h => by
    simp only [List.getElem?_cons_succ] at h
    show substl σ (csubst u 0 _) = _
    rw [csubst_wrapMinor u L nf 0 hnf, Nat.zero_add]
    have h1 : ¬ L = L + (k + 1) := by omega
    have h2 : L < L + (k + 1) := by omega
    simp only [csubst, h1, h2, ite_false, ite_true]
    rw [show L + (k + 1) - 1 = L + k by omega]
    exact substl_wrapMinor hnf σ k t (fun x hx => hσ x (List.mem_cons_of_mem _ hx)) h

theorem lbeval_wrapMinor {L nf : Nat} {v : LBTerm} (hnf : nf ≤ L) (hv : LBEval fl lenv v v) :
    LBEval fl lenv (wrapMinor L nf v) (wrapMinor L nf v) := by
  cases L with
  | zero =>
    have : nf = 0 := by omega
    subst this
    simpa [wrapMinor, lams, mkApps] using hv
  | succ L =>
    unfold wrapMinor
    rw [lams_succ]
    exact .atom rfl

theorem getElem?_getD {α : Type} {l : List α} {q : Nat} (d : α) (h : q < l.length) :
    l[q]? = some (l.getD q d) := by
  rw [List.getElem?_eq_getElem h, ← List.getElem_eq_getD]

theorem forall₂_eval_vals {as vs : List LBTerm}
    (h : List.Forall₂ (fun a v => LBEval fl lenv a v) as vs) : ∀ v ∈ vs, LBEval fl lenv v v := by
  induction h with
  | nil => intro v hv; cases hv
  | cons hx _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hx.idem
    · exact ih v hv

/-- **The right side of a `casesOn` spine**: the erased value of `casesOn` (`erG_casesOn_full`
under `recHeadEnc`, with `F = fix defs 0`) applied to its `p + 2 + n` closed arguments is related
as soon as the fixpoint, substituted with the wrapped values of the alternatives, applied to the
value of the major is, for all values of the arguments. -/
theorem cr_casesOnSpine (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {j : Nat} {l : LBTerm} {p n D : Nat} {Ls nfs : Nat → Nat} {defs : List (@FixDef LBTerm)}
    {args : List LBTerm} (hn : 0 < n) (hnf : ∀ i, nfs i ≤ Ls i) (hD : D = p + 2 + n)
    (hlen : args.length = D) (hca : ∀ a ∈ args, closedn 0 a = true)
    (hF : closedn n (.fix defs 0) = true)
    (H : ∀ vs, List.Forall₂ (fun a v => LBEval fl lenv a v) args vs →
      CR fl lenv j l (.app (substl (List.ofFn fun i : Fin n =>
        wrapMinor (Ls i) (nfs i) (vs.getD (p + 2 + i) .box)).reverse (.fix defs 0))
        (vs.getD (p + 1) .box))) :
    CR fl lenv j l (mkApps (lams D (mkApps (lams n (.fix defs 0))
      (List.ofFn (fun i : Fin n => wrapMinor (Ls i) (nfs i) (.bvar (Ls i + (n - 1 - i)))) ++
        [.bvar n]))) args) := by
  have hcF : closedn 0 (lams n (.fix defs 0)) = true := by rw [closedn_lams, Nat.zero_add]; exact hF
  rw [← hlen]
  refine cr_lamsApp hcl hfl hca (by intro h; rw [h] at hlen; simp at hlen; omega) ?_ ?_
  · refine cl_mkApps.mpr ⟨TargetLift.closedn_mono _ 0 _ hcF (Nat.zero_le _), fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      unfold wrapMinor
      rw [closedn_lams]
      refine cl_mkApps.mpr ⟨?_, fun y hy => ?_⟩
      · simp [closedn]; omega
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        have := List.mem_range.mp hq
        have := hnf i
        simp [closedn]; omega
    · simp only [List.mem_singleton] at hx
      subst hx
      simp [closedn]; omega
  · intro vs hvs
    have hvl : vs.length = args.length := hvs.length_eq.symm
    have hvc : ∀ t ∈ vs, closedn 0 t = true := forall₂_eval_closed hcl hfl hvs hca
    have hvc' : ∀ t ∈ vs.reverse, closedn 0 t = true := fun t ht => hvc t (List.mem_reverse.mp ht)
    have hvv := forall₂_eval_vals hvs
    have hget : ∀ q, q < vs.length → vs.getD q .box ∈ vs := by
      intro q hq
      rw [← List.getElem_eq_getD (h := hq) .box]; exact List.getElem_mem hq
    rw [EraseSim2.substl_mkApps, substl_closed _ _ hcF, List.map_append, List.map_singleton,
      List.map_ofFn]
    have hw : (substl vs.reverse ∘ fun i : Fin n => wrapMinor (Ls i) (nfs i) (.bvar (Ls i + (n - 1 - i)))) =
        fun i : Fin n => wrapMinor (Ls i) (nfs i) (vs.getD (p + 2 + i) .box) := by
      funext i
      simp only [Function.comp_apply]
      refine substl_wrapMinor (hnf i) vs.reverse (n - 1 - i) _ hvc' ?_
      rw [List.getElem?_reverse (by rw [hvl]; omega),
        show vs.length - 1 - (n - 1 - (i : Nat)) = p + 2 + i by rw [hvl]; omega]
      exact getElem?_getD _ (by omega)
    have hm : substl vs.reverse (.bvar n) = vs.getD (p + 1) .box := by
      refine substl_bvar_of hvc' ?_
      rw [List.getElem?_reverse (by rw [hvl]; omega),
        show vs.length - 1 - n = p + 1 by rw [hvl]; omega]
      exact getElem?_getD _ (by omega)
    rw [hw, hm]
    have hl : (List.ofFn fun i : Fin n => wrapMinor (Ls i) (nfs i) (vs.getD (p + 2 + i) .box)).length = n :=
      List.length_ofFn
    have := cr_lamsFixApp (fl := fl) (lenv := lenv) (j := j) (l := l) (m := vs.getD (p + 1) .box)
      (es := List.ofFn fun i : Fin n => wrapMinor (Ls i) (nfs i) (vs.getD (p + 2 + i) .box))
      (defs := defs) (idx := 0) hcl hfl
      (by
        intro e he
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
        exact closedn_wrapMinor (hnf i) (hvc _ (hget _ (by omega))))
      (by
        intro e he
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
        exact lbeval_wrapMinor (hnf i) (hvv _ (hget _ (by omega))))
      (by intro h; rw [h] at hl; simp at hl; omega)
      (by rw [hl]; exact hF) (H vs hvs)
    rw [hl] at this
    exact this

end NaturalModel.EraseSim3
