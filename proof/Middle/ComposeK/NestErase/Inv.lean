import Middle.ComposeK.NestErase.Eval

/-!
# The relation read from the side of the translation; the environments

* `MapLam`, `MapOK`: what a map between a container and its copy is: a function by cases that rebuilds the constructor with related
  arguments.
* `NEnv`: the two λ□ environments correspond.
* `NRel.inv_*`: the source term when the term of the translation is known.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.NestErase

open Middle (mkApps_snoc' BodiesClosed)
open Middle.FrontProg (notLimbs notLimbs_encLit encLit_enc_lambda enc_shape enc_ne_app enc_ne_box enc_ne_const NoBody)
open Middle.LBoxNat (RGood)

/-! ## The maps -/

/-- The branches of a map at a constructor of `i`: at values, the branch corresponds to the source constructor. -/
def MapBrs (S : NSpec) (i : InductiveId) (brs : List (List BinderName × LBTerm)) : Prop :=
  ∀ (c : Nat) br, brs[c]? = some br → ∀ vs ws : List LBTerm, ws.length = br.1.length → List.Forall₂ (NRel S) vs ws →
    (∀ v ∈ vs, S.val v) → (∀ w ∈ ws, closedn 0 w = true) →
    NRel S (mkApps (ctorB (S.ind i) c (S.nb i)) vs) (EraseProof.substl ws.reverse br.2)

/-- **A map as a function**: at a value it is a `case` that rebuilds the constructor. All parameters of its inductive are erased (`S.r i = 0`). -/
def MapLam (S : NSpec) (L' : GlobalDeclarations) (g : LBTerm) : Prop :=
  ∃ na b, g = .lambda na b ∧ ∀ w, closedn 0 w = true → ∃ i brs, EraseProof.csubst w 0 b = .case (i, S.np' i) w brs ∧
    (S.r i = 0 ∧ S.vp i = false) ∧ (∀ p, indIsPropAndPars L' i ≠ some (true, p)) ∧ MapBrs S i brs

/-- The term `g` evaluates to a map, or to a fixpoint whose unfolding does. -/
def MapEv (S : NSpec) (L' : GlobalDeclarations) (g : LBTerm) : Prop :=
  ∃ g₀, Ev S.una L' g g₀ ∧ (MapLam S L' g₀ ∨ ∃ ds j fn g₁, g₀ = .fix ds j ∧ cunfoldFix ds j = some (0, fn) ∧ Ev S.una L' fn g₁ ∧ MapLam S L' g₁)

/-- The head of a map: a constant that is no operation of `Nat`, or a fixpoint that unfolds at its first argument. -/
def MapHead (S : NSpec) (m : LBTerm) : Prop :=
  (∃ c, headOf m = .const c ∧ RU S.una c = none) ∨
    ∃ ds j, headOf m = .fix ds j ∧ ∀ (k : Nat) (d : @FixDef LBTerm), ds[k]? = some d → d.principalArgIdx = 0

/-! ## The environments -/

/-- **The λ□ environment `L` of the source and `L'` of the translation correspond.** -/
structure NEnv (S : NSpec) (L L' : GlobalDeclarations) : Prop where
  val : ∀ v, S.val v ↔ closedn 0 v = true ∧ Ev S.una L v v
  ter : ∀ v, S.ter v → closedn 0 v = true ∧ ∃ w, Ev S.una L v w
  mapClosed : ∀ m, S.map m → closedn 0 m = true
  mapHead : ∀ m, S.map m → MapHead S m
  mapEv : ∀ m, S.map m → MapEv S L' m
  body : ∀ c c₀ d b, S.con c = some c₀ → lookupConst L' c = some d → d.cst_body = some b →
    ∃ d₀ b₀, lookupConst L c₀ = some d₀ ∧ d₀.cst_body = some b₀ ∧ NRel S b₀ b
  noBody : ∀ c, RU S.una c ≠ none → NoBody L' c
  ax : ∀ c, RU S.una c ≠ none → lookupConst L' c = some ⟨none⟩ → lookupConst L c = some ⟨none⟩
  ctor : ∀ i c m o cb, lookupCtor L' i c = some (m, o, cb) → m.npars = S.np' i ∧ ∃ m₀ o₀ cb₀,
    lookupCtor L (S.ind i) c = some (m₀, o₀, cb₀) ∧ m₀.npars = S.np i ∧ cb₀.nargs = cb.nargs ∧ o₀.propositional = o.propositional
  propInd : ∀ i p, indIsPropAndPars L' i = some (true, p) → indIsPropAndPars L (S.ind i) = some (true, S.np i)
  res : ∀ r : NatRes, NRel S r.toLB r.toLB
  closed : BodiesClosed L
  closed' : BodiesClosed L'
  good : RGood (RU S.una) L
  good' : RGood (RU S.una) L'

theorem NEnv.sc {S : NSpec} {L L' : GlobalDeclarations} (E : NEnv S L L') : S.Closed := ⟨E.mapClosed, fun v h => ((E.val v).1 h).1, fun v h => (E.ter v h).1⟩

/-! ## Inversions -/

variable {S : NSpec}

theorem ctorB_head (i : InductiveId) (c n : Nat) : headOf (ctorB i c n) = .construct i c List.nil := by
  unfold ctorB; rw [headOf_mkApps]; rfl

theorem ctor_headOf {i : InductiveId} {c : Nat} {qs : List LBTerm} {w : LBTerm} (h : EraseProof.mkApps (.construct i c List.nil) qs = w) :
    headOf w = .construct i c List.nil := by rw [← h, headOf_mkApps]; rfl

/-- The premises of the rule `ctor`, with one condition on the parameters of the source. -/
structure CtorRel (S : NSpec) (i : InductiveId) (ps qs : List LBTerm) : Prop where
  nb : ps.length = S.nb i
  nb' : qs.length = S.nb' i
  bx : S.vp i = false → ps = List.replicate (S.nb i) .box
  par : ∀ p ∈ ps, ParOK S p ∨ ∃ (k : Nat) (q : LBTerm), qs[k]? = some q ∧ NRel S p q

theorem CtorRel.rel {i : InductiveId} {ps qs : List LBTerm} (h : CtorRel S i ps qs) (c : Nat) :
    NRel S (EraseProof.mkApps (.construct (S.ind i) c List.nil) ps) (EraseProof.mkApps (.construct i c List.nil) qs) :=
  .ctor' h.nb h.nb' h.bx fun p hp => (h.par p hp).imp id fun ⟨_, q, hq, hr⟩ => ⟨q, List.mem_of_getElem? hq, hr⟩

theorem ctorRel_of {i : InductiveId} {ps qs : List LBTerm} (g : Nat → Option Nat) (h1 : ps.length = S.nb i) (h2 : qs.length = S.nb' i)
    (h3 : S.vp i = false → ps = List.replicate (S.nb i) .box) (h4 : ∀ (j : Nat) p, ps[j]? = some p → g j = none → ParOK S p)
    (h5 : ∀ j k, g j = some k → k < S.nb' i) (h6 : ∀ (j k : Nat) p q, ps[j]? = some p → g j = some k → qs[k]? = some q → NRel S p q) :
    CtorRel S i ps qs := by
  refine ⟨h1, h2, h3, fun p hp => ?_⟩
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hp
  have hj' : ps[j]? = some p := by rw [List.getElem?_eq_getElem hj, e]
  cases hg : g j with
  | none => exact .inl (h4 j p hj' hg)
  | some k =>
    have hk : k < qs.length := h2 ▸ h5 j k hg
    exact .inr ⟨k, qs[k], List.getElem?_eq_getElem hk, h6 j k p _ hj' hg (List.getElem?_eq_getElem hk)⟩

theorem NRel.inv_box {v w : LBTerm} (h : NRel S v w) (hw : w = .box) : v = .box := by
  cases h with
  | box => rfl
  | num n => exact absurd hw (enc_ne_box n)
  | ctor => have := ctor_headOf hw; cases this
  | _ => cases hw

theorem NRel.inv_lam {v w : LBTerm} {na : BinderName} {b : LBTerm} (h : NRel S v w) (hw : w = .lambda na b) :
    (∃ nb pb, v = .lambda nb pb ∧ notLimbs nb = true ∧ NRel S pb b) ∨ encLit? (.lambda na b) ≠ none ∨
      (EtaOK S v ∧ NRel S (.app (lbLift 1 0 v) (.bvar 0)) b) := by
  cases h with
  | lam hn _ hb => cases hw; exact .inl ⟨_, _, rfl, hn, hb⟩
  | num n => exact .inr (.inl (by rw [encLit_enc_lambda hw]; simp))
  | eta ht _ hb => cases hw; exact .inr (.inr ⟨ht, hb⟩)
  | ctor => have := ctor_headOf hw; cases this
  | _ => cases hw

theorem NRel.inv_const {v w : LBTerm} {c : Kername} (h : NRel S v w) (hw : w = .const c) :
    (∃ c₀, S.con c = some c₀ ∧ v = .const c₀ ∧ RU S.una c = none) ∨ (v = .const c ∧ RU S.una c ≠ none) := by
  cases h with
  | const hs hc _ => cases hw; exact .inl ⟨_, hs, rfl, hc⟩
  | «axiom» hc => cases hw; exact .inr ⟨rfl, hc⟩
  | num n => exact absurd hw (enc_ne_const n c)
  | ctor => have := ctor_headOf hw; cases this
  | _ => cases hw

theorem NRel.inv_app {v w f a : LBTerm} (h : NRel S v w) (hw : w = .app f a) :
    (∃ pf pa, v = .app pf pa ∧ NRel S pf f ∧ NRel S pa a) ∨
      (∃ i c ps qs, v = EraseProof.mkApps (.construct (S.ind i) c List.nil) ps ∧ LBTerm.app f a = EraseProof.mkApps (.construct i c List.nil) qs ∧
        CtorRel S i ps qs) ∨ (S.map f ∧ NRel S v a) := by
  cases h with
  | app hf ha => cases hw; exact .inl ⟨_, _, rfl, hf, ha⟩
  | ctor g h1 h2 h3 h4 h5 h6 => exact .inr (.inl ⟨_, _, _, _, rfl, hw.symm, ctorRel_of g h1 h2 h3 h4 h5 h6⟩)
  | conv hm ht => cases hw; exact .inr (.inr ⟨hm, ht⟩)
  | num n => exact absurd hw (enc_ne_app n f a)
  | _ => cases hw

theorem enc_cases {n : Nat} {w : LBTerm} (hw : enc n = w) : (∃ p, w = .prim p) ∨ ∃ na b, w = .lambda na b := by
  rcases enc_shape n with e | ⟨b, e⟩
  · exact .inl ⟨_, by rw [← hw, e]; rfl⟩
  · exact .inr ⟨_, _, by rw [← hw, e]⟩

theorem NRel.inv_letIn {v w : LBTerm} {na : BinderName} {a b : LBTerm} (h : NRel S v w) (hw : w = .letIn na a b) :
    ∃ nb pa pb, v = .letIn nb pa pb ∧ NRel S pa a ∧ NRel S pb b := by
  cases h with
  | letIn ha hb => cases hw; exact ⟨_, _, _, rfl, ha, hb⟩
  | num n => rcases enc_cases hw with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
  | ctor => have := ctor_headOf hw; cases this
  | _ => cases hw

theorem NRel.inv_case {v w : LBTerm} {i : InductiveId} {n : Nat} {d : LBTerm} {brs : List (List BinderName × LBTerm)} (h : NRel S v w)
    (hw : w = .case (i, n) d brs) : n = S.np' i ∧ ∃ pd pbrs, v = .case (S.ind i, S.np i) pd pbrs ∧ NRel S pd d ∧
      pbrs.length = brs.length ∧
      (∀ (j : Nat) (b b' : List BinderName × LBTerm), pbrs[j]? = some b → brs[j]? = some b' → b.1.length = b'.1.length) ∧
      (∀ (j : Nat) (b b' : List BinderName × LBTerm), pbrs[j]? = some b → brs[j]? = some b' → NRel S b.2 b'.2) := by
  cases h with
  | case hd hl hbl hb =>
    simp only [LBTerm.case.injEq, Prod.mk.injEq] at hw
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hw
    exact ⟨rfl, _, _, rfl, hd, hl, hbl, hb⟩
  | num n => rcases enc_cases hw with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
  | ctor => have := ctor_headOf hw; cases this
  | _ => cases hw

theorem NRel.inv_proj {v w : LBTerm} {pr : ProjectionInfo} {d : LBTerm} (h : NRel S v w) (hw : w = .proj pr d) :
    pr.paramCount = S.np' pr.indType ∧ ∃ pd, v = .proj ⟨S.ind pr.indType, S.np pr.indType, pr.fieldIdx⟩ pd ∧ NRel S pd d := by
  cases h with
  | proj hd => cases hw; exact ⟨rfl, _, rfl, hd⟩
  | num n => rcases enc_cases hw with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
  | ctor => have := ctor_headOf hw; cases this
  | _ => cases hw

theorem NRel.inv_fix {v w : LBTerm} {ds : List (@FixDef LBTerm)} {j : Nat} (h : NRel S v w) (hw : w = .fix ds j) :
    ∃ ps, v = .fix ps j ∧ ps.length = ds.length ∧
      (∀ (k : Nat) (x x' : @FixDef LBTerm), ps[k]? = some x → ds[k]? = some x' → x.principalArgIdx = x'.principalArgIdx) ∧
      (∀ (k : Nat) (x x' : @FixDef LBTerm), ps[k]? = some x → ds[k]? = some x' → NRel S x.body x'.body) := by
  cases h with
  | fix hl hr hb => cases hw; exact ⟨_, rfl, hl, hr, hb⟩
  | num n => rcases enc_cases hw with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
  | ctor => have := ctor_headOf hw; cases this
  | _ => cases hw

theorem NRel.inv_prim {v w : LBTerm} {pr : PrimVal} (h : NRel S v w) (hw : w = .prim pr) : v = w := by
  cases h with
  | num n => rfl
  | ctor => have := ctor_headOf hw; cases this
  | _ => cases hw

/-- **A number corresponds to itself only.** -/
theorem NRel.inv_dec {v u : LBTerm} {x : Nat} (h : NRel S v u) (hd : decS u = some x) : v = u := by
  cases h with
  | num n => rfl
  | lam _ hn _ => rw [decS, notLimbs_encLit hn] at hd; cases hd
  | eta _ hn _ => rw [decS, notLimbs_encLit hn] at hd; cases hd
  | @ctor i c ps qs =>
    rcases List.eq_nil_or_concat qs with rfl | ⟨init, a, rfl⟩
    · simp [EraseProof.mkApps, decS] at hd
    · rw [List.concat_eq_append, mkApps_snoc'] at hd; simp [decS] at hd
  | _ => simp [decS] at hd

theorem NRel.inv_decs : ∀ {ps ws : List LBTerm} {xs : List Nat}, List.Forall₂ (NRel S) ps ws → ws.mapM decS = some xs → ps = ws
  | _, _, _, .nil, _ => rfl
  | _, _, xs, .cons (l₁ := l₁) (l₂ := l₂) (a := a) (b := b) h hr, hd => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨x, hx, ys, hys, -⟩ := hd
    rw [h.inv_dec hx, NRel.inv_decs hr hys]

/-! ## Spines -/

theorem NRel.mkApps {f f' : LBTerm} (hf : NRel S f f') :
    ∀ {as as' : List LBTerm}, List.Forall₂ (NRel S) as as' → NRel S (mkApps f as) (mkApps f' as') := by
  intro as as' h
  induction h generalizing f f' with
  | nil => exact hf
  | cons ha _ ih => exact ih (.app hf ha)

theorem mapHead_ctor {m : LBTerm} (h : MapHead S m) {i : InductiveId} {c : Nat} {as : List LBTerm} :
    m ≠ EraseProof.mkApps (.construct i c List.nil) as := by
  intro e
  have e' := congrArg headOf e
  rw [headOf_mkApps] at e'
  rcases h with ⟨c, h, -⟩ | ⟨ds, j, h, -⟩ <;> rw [h] at e' <;> cases e'

/-- **A constructor of the translation at arguments corresponds to the source constructor**: at some parameters, and at related arguments. -/
theorem NRel.inv_ctorSpine (hM : ∀ m, S.map m → MapHead S m) {i : InductiveId} {c : Nat} : ∀ (xs : List LBTerm) {v : LBTerm},
    NRel S v (EraseProof.mkApps (.construct i c List.nil) xs) → ∃ ps vs, v = EraseProof.mkApps (.construct (S.ind i) c List.nil) (ps ++ vs) ∧
      ps.length = S.nb i ∧ (S.vp i = false → ps = List.replicate (S.nb i) .box) ∧ S.nb' i ≤ xs.length ∧
      List.Forall₂ (NRel S) vs (xs.drop (S.nb' i)) := by
  have base : ∀ (xs : List LBTerm) (j : InductiveId) (k : Nat) (ps qs : List LBTerm), CtorRel S j ps qs →
      EraseProof.mkApps (.construct i c List.nil) xs = EraseProof.mkApps (.construct j k List.nil) qs →
        ∃ ps' vs, EraseProof.mkApps (.construct (S.ind j) k List.nil) ps = EraseProof.mkApps (.construct (S.ind i) c List.nil) (ps' ++ vs) ∧
          ps'.length = S.nb i ∧ (S.vp i = false → ps' = List.replicate (S.nb i) .box) ∧ S.nb' i ≤ xs.length ∧
          List.Forall₂ (NRel S) vs (xs.drop (S.nb' i)) := by
    intro xs j k ps qs hr e
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj' e
    refine ⟨ps, List.nil, by rw [List.append_nil], hr.nb, hr.bx, le_of_eq hr.nb'.symm, ?_⟩
    rw [← hr.nb', List.drop_length]; exact .nil
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro v h
    generalize hw : EraseProof.mkApps (.construct i c List.nil) List.nil = w at h
    cases h with
    | ctor g h1 h2 h3 h4 h5 h6 => exact base _ _ _ _ _ (ctorRel_of g h1 h2 h3 h4 h5 h6) hw
    | num n => rcases enc_cases (n := n) hw.symm with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
    | _ => cases hw
  | append_singleton init a ih =>
    intro v h
    rw [mkApps_snoc'] at h
    rcases h.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨j, k, ps, qs, rfl, e, hr⟩ | ⟨hm, -⟩
    · obtain ⟨ps, vs, rfl, h1, h2, h3, hr⟩ := ih hf
      refine ⟨ps, vs ++ List.cons pa List.nil, by rw [← List.append_assoc, mkApps_snoc'], h1, h2, by rw [List.length_append]; omega, ?_⟩
      rw [List.drop_append_of_le_length h3]
      exact List.rel_append hr (.cons ha .nil)
    · exact base _ j k ps qs hr (by rw [mkApps_snoc']; exact e)
    · exact absurd rfl (mapHead_ctor (hM _ hm))

/-- **A fixpoint of the translation at too few arguments corresponds to one of the source.** -/
theorem NRel.inv_fixSpine (hM : ∀ m, S.map m → MapHead S m) {ds : List (@FixDef LBTerm)} {j narg : Nat} {fn : LBTerm}
    (hu : cunfoldFix ds j = some (narg, fn)) : ∀ (xs : List LBTerm) {v : LBTerm}, xs.length ≤ narg →
    NRel S v (EraseProof.mkApps (.fix ds j) xs) →
      ∃ ps vs, v = EraseProof.mkApps (.fix ps j) vs ∧ NRel S (.fix ps j) (.fix ds j) ∧ List.Forall₂ (NRel S) vs xs := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro v _ h
    obtain ⟨ps, rfl, h1, h2, h3⟩ := NRel.inv_fix (w := .fix ds j) h rfl
    exact ⟨ps, List.nil, rfl, .fix h1 h2 h3, .nil⟩
  | append_singleton init a ih =>
    intro v hn h
    rw [List.length_append, List.length_singleton] at hn
    rw [mkApps_snoc'] at h
    rcases h.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨i, k, _, _, -, e, -⟩ | ⟨hm, -⟩
    · obtain ⟨ps, vs, rfl, hx, hr⟩ := ih (by omega) hf
      exact ⟨ps, vs ++ List.cons pa List.nil, by rw [mkApps_snoc'], hx, List.rel_append hr (.cons ha .nil)⟩
    · have := ctor_headOf e.symm
      simp [headOf, headOf_mkApps] at this
    · exfalso
      rcases hM _ hm with ⟨c, h, -⟩ | ⟨ds', j', h, h0⟩ <;> rw [headOf_mkApps] at h
      · cases h
      · cases h
        obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 hu
        have := h0 _ _ hd
        simp only [Prod.mk.injEq] at e
        omega

/-- **An operation of `Nat` at arguments corresponds to itself at related arguments.** -/
theorem NRel.inv_axSpine (hM : ∀ m, S.map m → MapHead S m) {c : Kername} (hc : RU S.una c ≠ none) : ∀ (xs : List LBTerm) {v : LBTerm},
    NRel S v (EraseProof.mkApps (.const c) xs) → ∃ vs, v = EraseProof.mkApps (.const c) vs ∧ List.Forall₂ (NRel S) vs xs := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro v h
    rcases NRel.inv_const (w := .const c) h rfl with ⟨_, _, _, h0⟩ | ⟨rfl, -⟩
    · exact absurd h0 hc
    · exact ⟨List.nil, rfl, .nil⟩
  | append_singleton init a ih =>
    intro v h
    rw [mkApps_snoc'] at h
    rcases h.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨i, k, _, _, -, e, -⟩ | ⟨hm, -⟩
    · obtain ⟨vs, rfl, hr⟩ := ih hf
      exact ⟨vs ++ List.cons pa List.nil, by rw [mkApps_snoc'], List.rel_append hr (.cons ha .nil)⟩
    · have := ctor_headOf e.symm
      simp [headOf, headOf_mkApps] at this
    · exfalso
      rcases hM _ hm with ⟨c', h, h0⟩ | ⟨ds', j', h, -⟩ <;> rw [headOf_mkApps] at h <;> cases h
      exact hc h0

end Middle.NestErase
