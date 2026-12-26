import NaturalModel.EraseSim2.LogRel

/-!
# The open relation over an arbitrary substitution relation

`OR S a b`: for every index `k` and every pair of closing substitutions with `S k σl σr`, the
instances are `CR k`-related. `ORel` (`LogRel.lean`) is the case where `S` is `SRel` at a fixed
length; the term lemma over contexts with `let`-bound locals (`TermsD.lean`) uses a substitution
relation indexed by the context, where the left side has one entry per local and the right side
one entry per Metalean variable (a `let`-bound local is inlined on the right).

`SubOK S nl nr`: `S` is downward closed in the index and relates closed substitutions of
lengths `nl` and `nr`, whose left entries are values.

Compatibility lemmas: `or_box`, `or_closed`, `or_ctor`, `or_delta`, `or_app`, `or_lam`, and
`or_letL` (a left `let` against a right term in which the bound value is inlined), which needs
the left bound value to evaluate at every instance (as a λ, `□` or a variable does).
-/

namespace NaturalModel.EraseSim2

open EraseProof NaturalModel.EraseSim NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

section
variable (fl lenv)

/-- The open relation over the substitution relation `S`. -/
def OR (S : Nat → List LBTerm → List LBTerm → Prop) (a b : LBTerm) : Prop :=
  ∀ k σl σr, S k σl σr → CR fl lenv k (substl σl a) (substl σr b)

/-- Admissible substitution relations. -/
structure SubOK (S : Nat → List LBTerm → List LBTerm → Prop) (nl nr : Nat) : Prop where
  mono : ∀ {k k' σl σr}, S k σl σr → k' ≤ k → S k' σl σr
  left : ∀ {k σl σr}, S k σl σr → σl.length = nl ∧ ∀ t ∈ σl, closedn 0 t = true ∧ LBEval fl lenv t t
  right : ∀ {k σl σr}, S k σl σr → σr.length = nr ∧ ∀ t ∈ σr, closedn 0 t = true

end

theorem SubOK.closedL {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat}
    (hS : SubOK fl lenv S nl nr) {k : Nat} {σl σr : List LBTerm} (h : S k σl σr) :
    ∀ t ∈ σl, closedn 0 t = true := fun t ht => ((hS.left h).2 t ht).1

theorem SubOK.closedR {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat}
    (hS : SubOK fl lenv S nl nr) {k : Nat} {σl σr : List LBTerm} (h : S k σl σr) :
    ∀ t ∈ σr, closedn 0 t = true := (hS.right h).2

variable {S S' : Nat → List LBTerm → List LBTerm → Prop}

theorem or_box (b : LBTerm) : OR fl lenv S .box b := by
  intro k σl σr _ i _ w _
  rw [substl_closed σl _ rfl]
  exact ⟨.box, lbeval_box_self, vrel_box _ _⟩

theorem or_ctor (ind : InductiveId) (c : Nat) :
    OR fl lenv S (.construct ind c List.nil) (.construct ind c List.nil) := by
  intro k σl σr _ i _ w hw
  rw [substl_closed σr _ rfl] at hw
  rw [substl_closed σl _ rfl]
  cases hw with
  | atom h => exact ⟨_, .atom h, vrel_ctor _ _ _⟩

/-- Closed related terms are related under every substitution. -/
theorem or_closed {a b : LBTerm} (ha : closedn 0 a = true) (hb : closedn 0 b = true)
    (h : ∀ k, CR fl lenv k a b) : OR fl lenv S a b := by
  intro k σl σr _
  rw [substl_closed σl a ha, substl_closed σr b hb]
  exact h k

theorem or_delta (hcl : LenvClosed lenv) {kn : Kername} {cb : ConstantBody} {body b : LBTerm}
    (hl : lookupConst lenv kn = some cb) (hb : cb.cst_body = some body)
    (h : OR fl lenv S body b) : OR fl lenv S (.const kn) b := by
  intro k σl σr hσ i hi w hw
  obtain ⟨v, hv, hr⟩ := h k σl σr hσ i hi w hw
  rw [substl_closed σl _ (hcl kn cb body hl hb).1] at hv
  rw [substl_closed σl _ rfl]
  exact ⟨v, .delta hl hb hv, hr⟩

theorem or_lam {nl nr : Nat} (hS : SubOK fl lenv S nl nr)
    (hext : ∀ {k j σl σr va wa}, S k σl σr → j < k → closedn 0 va = true → closedn 0 wa = true →
      LBEval fl lenv va va → LBEval fl lenv wa wa → VRel fl lenv j va wa →
      S' j (va :: σl) (wa :: σr))
    {na na' : BinderName} {b b' : LBTerm} (h : OR fl lenv S' b b') :
    OR fl lenv S (.lambda na b) (.lambda na' b') := by
  intro k σl σr hσ i hi w hw
  rw [substl_lambda] at hw ⊢
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda hw
  refine ⟨_, lbeval_lambda_self _ _, ?_⟩
  rw [Nat.sub_zero, vrel_lam_iff]
  intro j hj va wa hva hwa hva' hwa' hr
  rw [csubst_substl1 hva σl b (hS.closedL hσ), csubst_substl1 hwa σr b' (hS.closedR hσ)]
  exact h j (va :: σl) (wa :: σr) (hext hσ hj hva hwa hva' hwa' hr)

theorem vrel_inv_fixApp {k : Nat} {m' : List (@FixDef LBTerm)} {idx : Nat} {args : List LBTerm}
    {v : LBTerm} (h : VRel fl lenv k v (mkApps (.fix m' idx) args)) :
    v = .box ∨ ∃ m args', v = mkApps (.fix m idx) args' ∧
      List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧
        LBEval fl lenv b b ∧ VRel fl lenv k a b) args' args ∧
      VRel fl lenv k (.fix m idx) (.fix m' idx) := by
  rw [vrel_eq] at h
  rcases vf_inv_fixApp args h with h | ⟨m, args', h₁, h₂, h₃⟩
  · exact .inl h
  · refine .inr ⟨m, args', h₁, h₂.imp fun _ _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
      by rw [vrel_eq]; exact hx.2.2.2.2⟩, by rw [vrel_eq]; exact h₃⟩

theorem vrel_fix_unfold {k : Nat} {m m' : List (@FixDef LBTerm)} {idx : Nat}
    (h : VRel fl lenv k (.fix m idx) (.fix m' idx)) {narg : Nat} {fn' : LBTerm}
    (hu : cunfoldFix m' idx = some (narg, fn')) :
    ∃ fn, cunfoldFix m idx = some (narg, fn) ∧ ∀ j, j < k → ∀ argsl argsr av wv,
      List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧
        LBEval fl lenv b b ∧ VRel fl lenv j a b) argsl argsr →
      closedn 0 av = true → closedn 0 wv = true → LBEval fl lenv av av → LBEval fl lenv wv wv →
      VRel fl lenv j av wv → CR fl lenv j (.app (mkApps fn argsl) av) (.app (mkApps fn' argsr) wv) := by
  rw [vrel_eq] at h
  cases h with
  | fix0 H =>
    obtain ⟨fn, hfn, H'⟩ := H narg fn' hu
    refine ⟨fn, hfn, fun j hj argsl argsr av wv hargs hav hwv hav' hwv' hr i hi w hw => ?_⟩
    obtain ⟨v, hv, hL⟩ := H' j hj argsl argsr av wv
      (hargs.imp fun _ _ ⟨x₁, x₂, x₃, x₄, x₅⟩ => ⟨x₁, x₂, x₃, x₄, dite_lt_iff.mpr ⟨hj, x₅⟩⟩)
      hav hwv hav' hwv' (dite_lt_iff.mpr ⟨hj, hr⟩) i hi w hw
    exact ⟨v, hv, (dite_lt_iff.mp hL).2⟩

theorem vrel_fapp {k : Nat} {f f' a a' : LBTerm} (hf : isFixApp f = true) (hf' : isFixApp f' = true)
    (h₁ : closedn 0 a = true) (h₂ : closedn 0 a' = true) (h₃ : LBEval fl lenv a a)
    (h₄ : LBEval fl lenv a' a') (hr₁ : VRel fl lenv k f f') (hr₂ : VRel fl lenv k a a') :
    VRel fl lenv k (.app f a) (.app f' a') := by
  rw [vrel_eq] at *; exact .fapp hf hf' h₁ h₂ h₃ h₄ hr₁ hr₂

/-- With unguarded fixpoints, a value headed by a fixpoint is a bare fixpoint. -/
theorem LBEval.fixApp_bare (hg : fl.with_guarded_fix = false) {t v : LBTerm}
    (h : LBEval fl lenv t v) : isFixApp v = true → ∃ m idx, v = .fix m idx := by
  induction h using LBEval.ind with
  | box => intro h; simp [isFixApp, headOf, isFixT] at h
  | beta _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaBlock _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix hg' => rw [hg] at hg'; cases hg'
  | fixValue hg' => rw [hg] at hg'; cases hg'
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projBlock _ _ _ _ _ _ _ ih => exact ih
  | projProp => intro h; simp [isFixApp, headOf, isFixT] at h
  | construct => intro h; simp [isFixApp, headOf, headOf_mkApps, isFixT] at h
  | constructBlock => intro h; simp [isFixApp, headOf, isFixT] at h
  | appCong _ hnot _ ihf _ =>
    intro h
    obtain ⟨m, idx, rfl⟩ := ihf (by simpa [isFixApp, headOf] using h)
    simp [hg, isFixT] at hnot
  | prim => intro h; simp [isFixApp, headOf, isFixT] at h
  | atom ha =>
    intro h
    rename_i t
    cases t with
    | fix m idx => exact ⟨m, idx, rfl⟩
    | _ => simp_all [isFixApp, headOf, isFixT, lbAtom]

theorem isFixApp_mkApps_fix (m : List (@FixDef LBTerm)) (idx : Nat) (l : List LBTerm) :
    isFixApp (mkApps (.fix m idx) l) = true := by
  simp [isFixApp, headOf_mkApps, headOf, isFixT]

theorem or_app (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {nl nr : Nat} (hS : SubOK fl lenv S nl nr) {f f' a a' : LBTerm}
    (hcf : closedn nl f = true) (hca : closedn nl a = true) (hcf' : closedn nr f' = true)
    (hca' : closedn nr a' = true) (hf : OR fl lenv S f f') (ha : OR fl lenv S a a') :
    OR fl lenv S (.app f a) (.app f' a') := by
  intro k σl σr hσ i hi w hw
  rw [substl_app] at hw ⊢
  have cl := hS.closedL hσ
  have cr := hS.closedR hσ
  have hlen := (hS.left hσ).1
  have hlen' := (hS.right hσ).1
  have hF := hf k σl σr hσ
  have hA := ha k σl σr hσ
  have hFc : closedn 0 (substl σl f) = true := inst_closed cl hlen hcf
  have hAc : closedn 0 (substl σl a) = true := inst_closed cl hlen hca
  have hAc' : closedn 0 (substl σr a') = true := inst_closed cr hlen' hca'
  have boxcase : ∀ {n₂ : Nat} {wa : LBTerm}, n₂ ≤ k → LBEvalN fl lenv (substl σr a') wa n₂ →
      LBEval fl lenv (substl σl f) .box → ∃ v, LBEval fl lenv (.app (substl σl f) (substl σl a)) v ∧
        VRel fl lenv (k - i) v w := by
    intro n₂ wa hn₂ hwa hvf
    obtain ⟨va, hva, -⟩ := hA n₂ hn₂ wa hwa
    exact ⟨.box, .box hvf hva, vrel_box _ _⟩
  cases hw with
  | box h₁ h₂ =>
    obtain ⟨vf, hvf, hrf⟩ := hF _ (by omega) _ h₁
    rcases vrel_cases hrf with rfl | ⟨_, _, _, _, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact boxcase (by omega) h₂ hvf
    · cases h
    · simp [isConstructApp, headOf] at h
    · simp [isFixApp, headOf, isFixT] at h
  | @beta _ _ _ n₁ _ _ n₂ _ n₃ h₁ h₂ h₃ =>
    obtain ⟨vf, hvf, hrf⟩ := hF _ (by omega) _ h₁
    rcases vrel_cases hrf with rfl | ⟨na, b, _, _, rfl, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact boxcase (by omega) h₂ hvf
    · cases h
      obtain ⟨va, hva, hra⟩ := hA _ (by omega) _ h₂
      have hvac : closedn 0 va = true := LBEval.closed hcl hfl hva hAc
      have hwac := LBEval.closed hcl hfl h₂.toEval hAc'
      obtain ⟨v, hv, hr⟩ := (vrel_lam_iff.mp hrf) (k - n₁ - n₂ - 1) (by omega)
        va _ hvac hwac hva.idem h₂.toEval.idem (vrel_mono hra (by omega)) _ (by omega) _ h₃
      exact ⟨v, .beta hvf hva hv, vrel_mono hr (by omega)⟩
    · simp [isConstructApp, headOf] at h
    · simp [isFixApp, headOf, isFixT] at h
  | @fix _ _ _ argsv n₁ _ _ n₂ fn' _ n₃ hg h₁ h₂ hu h₃ =>
    obtain ⟨vf, hvf, hrf⟩ := hF _ (by omega) _ h₁
    rcases vrel_inv_fixApp hrf with rfl | ⟨m, argsl, rfl, hargs, hfix⟩
    · exact boxcase (by omega) h₂ hvf
    · obtain ⟨va, hva, hra⟩ := hA _ (by omega) _ h₂
      have hvac : closedn 0 va = true := LBEval.closed hcl hfl hva hAc
      have hwac := LBEval.closed hcl hfl h₂.toEval hAc'
      have hl := hargs.length_eq
      obtain ⟨fn, hfn, H⟩ := vrel_fix_unfold hfix hu
      obtain ⟨v, hv, hr⟩ := H (k - n₁ - n₂ - 1) (by omega) argsl argsv va _
        (hargs.imp fun _ _ ⟨x₁, x₂, x₃, x₄, x₅⟩ => ⟨x₁, x₂, x₃, x₄, vrel_mono x₅ (by omega)⟩)
        hvac hwac hva.idem h₂.toEval.idem (vrel_mono hra (by omega)) n₃ (by omega) w h₃
      refine ⟨v, .fix hg hvf hva (by rw [hl]; exact hfn) hv, vrel_mono hr (by omega)⟩
  | @fixValue _ _ _ argsv n₁ _ _ n₂ narg fn' hg h₁ h₂ hu hlt =>
    obtain ⟨vf, hvf, hrf⟩ := hF _ (by omega) _ h₁
    obtain ⟨va, hva, hra⟩ := hA _ (by omega) _ h₂
    rcases vrel_inv_fixApp hrf with rfl | ⟨m, argsl, rfl, hargs, hfix⟩
    · exact ⟨.box, .box hvf hva, vrel_box _ _⟩
    · have hvac : closedn 0 va = true := LBEval.closed hcl hfl hva hAc
      have hwac := LBEval.closed hcl hfl h₂.toEval hAc'
      obtain ⟨fn, hfn, -⟩ := vrel_fix_unfold hfix hu
      refine ⟨_, .fixValue hg hvf hva hfn (by rw [hargs.length_eq]; exact hlt), ?_⟩
      exact vrel_fapp (isFixApp_mkApps_fix _ _ _) (isFixApp_mkApps_fix _ _ _) hvac hwac hva.idem
        h₂.toEval.idem (vrel_mono hrf (by omega)) (vrel_mono hra (by omega))
  | @fix' _ _ _ n₁ _ fn' _ _ n₂ _ n₃ hg h₁ hu h₂ h₃ =>
    obtain ⟨vf, hvf, hrf⟩ := hF _ (by omega) _ h₁
    rcases vrel_inv_fixApp (args := List.nil) hrf with rfl | ⟨m, argsl, rfl, hargs, hfix⟩
    · exact boxcase (by omega) h₂ hvf
    · cases hargs
      obtain ⟨va, hva, hra⟩ := hA _ (by omega) _ h₂
      have hvac : closedn 0 va = true := LBEval.closed hcl hfl hva hAc
      have hwac := LBEval.closed hcl hfl h₂.toEval hAc'
      obtain ⟨fn, hfn, H⟩ := vrel_fix_unfold hfix hu
      obtain ⟨v, hv, hr⟩ := H (k - n₁ - n₂ - 1) (by omega) List.nil List.nil va _ .nil hvac hwac hva.idem
        h₂.toEval.idem (vrel_mono hra (by omega)) _ (by omega) w h₃
      exact ⟨v, .fix' hg hvf hfn hva hv, vrel_mono hr (by omega)⟩
  | construct _ hlk h₁ hlt h₂ =>
    obtain ⟨vf, hvf, hrf⟩ := hF _ (by omega) _ h₁
    obtain ⟨va, hva, hra⟩ := hA _ (by omega) _ h₂
    rcases vrel_inv_ctorApp hrf with rfl | ⟨args', rfl, hargs, -⟩
    · exact ⟨.box, .box hvf hva, vrel_box _ _⟩
    · have hvac : closedn 0 va = true := LBEval.closed hcl hfl hva hAc
      have hwac := LBEval.closed hcl hfl h₂.toEval hAc'
      refine ⟨_, .construct hfl hlk hvf (by rw [hargs.length_eq]; exact hlt) hva, ?_⟩
      exact vrel_capp (by simp [isConstructApp, headOf_mkApps, headOf])
        (by simp [isConstructApp, headOf_mkApps, headOf]) hvac hwac hva.idem h₂.toEval.idem
        (vrel_mono hrf (by omega)) (vrel_mono hra (by omega))
  | appCong h₁ hnot h₂ =>
    obtain ⟨vf, hvf, hrf⟩ := hF _ (by omega) _ h₁
    rcases vrel_cases hrf with rfl | ⟨_, _, _, _, -, rfl⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact boxcase (by omega) h₂ hvf
    · simp [isLambdaT] at hnot
    · simp [h] at hnot
    · cases hg : fl.with_guarded_fix
      · have := LBEval.fixApp_bare hg h₁.toEval h
        obtain ⟨m, idx, rfl⟩ := this
        simp [hg, isFixT] at hnot
      · simp [h, hg] at hnot
  | atom h => simp [lbAtom] at h

/-- A left `let` against a right term `b` in which the bound value `e` is inlined: the body is
related under the substitution relation `S'` that extends `S` by the left value of the bound term
against the right instance of `e`. The left bound value must evaluate at every instance
(`hterm`); the right side need not evaluate `e` at all. -/
theorem or_letL (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {nl nr : Nat} (hS : SubOK fl lenv S nl nr) {v e c b : LBTerm} {na : BinderName}
    (hcv : closedn nl v = true)
    (hterm : ∀ {k σl σr}, S k σl σr → ∃ va, LBEval fl lenv (substl σl v) va)
    (hext : ∀ {k σl σr va}, S k σl σr → closedn 0 va = true → LBEval fl lenv va va →
      CR fl lenv k va (substl σr e) → S' k (va :: σl) σr)
    (hv : OR fl lenv S v e) (hc : OR fl lenv S' c b) :
    OR fl lenv S (.letIn na v c) b := by
  intro k σl σr hσ i hi w hw
  rw [substl_letIn]
  obtain ⟨va, hva⟩ := hterm hσ
  have cl := hS.closedL hσ
  have hvac : closedn 0 va = true :=
    LBEval.closed hcl hfl hva (inst_closed cl (hS.left hσ).1 hcv)
  have hcr : CR fl lenv k va (substl σr e) := by
    intro i' hi' w' hw'
    obtain ⟨v', hv', hr⟩ := hv k σl σr hσ i' hi' w' hw'
    obtain rfl := Test.LBEval.deterministic hv' hva
    exact ⟨_, hva.idem, hr⟩
  obtain ⟨r, hr, hrel⟩ := hc k (va :: σl) σr (hext hσ hvac hva.idem hcr) i hi w hw
  exact ⟨r, .zeta hva (by rw [csubst_substl1 hvac σl c cl]; exact hr), hrel⟩

/-- `or_letL` for a substitution relation that does not depend on the index (`hSI`): the left
bound value evaluates because the right instance of the inlined value does (`hrterm`), and the
extension receives the relation of the left value at every index. -/
theorem or_letL_top (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {nl nr : Nat} (hS : SubOK fl lenv S nl nr)
    (hSI : ∀ {k k' σl σr}, S k σl σr → S k' σl σr) {v e c b : LBTerm} {na : BinderName}
    (hcv : closedn nl v = true)
    (hrterm : ∀ {k σl σr}, S k σl σr → ∃ w, LBEval fl lenv (substl σr e) w)
    (hext : ∀ {k σl σr va}, S k σl σr → closedn 0 va = true → LBEval fl lenv va va →
      (∀ k', CR fl lenv k' va (substl σr e)) → S' k (va :: σl) σr)
    (hv : OR fl lenv S v e) (hc : OR fl lenv S' c b) :
    OR fl lenv S (.letIn na v c) b := by
  intro k σl σr hσ i hi w hw
  rw [substl_letIn]
  obtain ⟨w0, hw0⟩ := hrterm hσ
  obtain ⟨j, hj⟩ := lbevalN_of_lbeval hfl hw0
  obtain ⟨va, hva, -⟩ := hv j σl σr (hSI hσ) j (Nat.le_refl _) w0 hj
  have cl := hS.closedL hσ
  have hvac : closedn 0 va = true :=
    LBEval.closed hcl hfl hva (inst_closed cl (hS.left hσ).1 hcv)
  have hcr : ∀ k', CR fl lenv k' va (substl σr e) := by
    intro k' i' hi' w' hw'
    obtain ⟨v', hv', hr⟩ := hv k' σl σr (hSI hσ) i' hi' w' hw'
    obtain rfl := Test.LBEval.deterministic hv' hva
    exact ⟨_, hva.idem, hr⟩
  obtain ⟨r, hr, hrel⟩ := hc k (va :: σl) σr (hext hσ hvac hva.idem hcr) i hi w hw
  exact ⟨r, .zeta hva (by rw [csubst_substl1 hvac σl c cl]; exact hr), hrel⟩

/-- `OR` is antitone in the substitution relation. -/
theorem or_mono {T : Nat → List LBTerm → List LBTerm → Prop}
    (hST : ∀ {k σl σr}, T k σl σr → S k σl σr) {a b : LBTerm} (h : OR fl lenv S a b) :
    OR fl lenv T a b := fun k σl σr hσ => h k σl σr (hST hσ)

/-- Left bound values that evaluate at every instance: λ-abstractions, `□`, variables. -/
def LVal : LBTerm → Prop
  | .lambda .. => True
  | .box => True
  | .bvar _ => True
  | _ => False

theorem lval_term {nl nr : Nat} (hS : SubOK fl lenv S nl nr) {v : LBTerm} (hv : LVal v)
    (hcv : closedn nl v = true) {k : Nat} {σl σr : List LBTerm} (hσ : S k σl σr) :
    ∃ va, LBEval fl lenv (substl σl v) va := by
  match v, hv with
  | .lambda na b, _ => rw [substl_lambda]; exact ⟨_, lbeval_lambda_self _ _⟩
  | .box, _ => rw [substl_closed σl _ rfl]; exact ⟨_, lbeval_box_self⟩
  | .bvar i, _ =>
    have ⟨hlen, hent⟩ := hS.left hσ
    simp only [closedn, decide_eq_true_eq] at hcv
    rw [substl_bvar σl i (hS.closedL hσ) (by omega)]
    exact ⟨_, (hent _ (List.getElem_mem _)).2⟩

/-! ## `ORel` as an instance; `ErRel` implies `ORel` -/

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ t ∈ l₁, ∃ u, R t u
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hr hrest, t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, hr⟩
    · exact forall₂_mem_left hrest t h

/-- `SRel` at a fixed length. -/
def SRelN (n : Nat) (k : Nat) (σl σr : List LBTerm) : Prop :=
  σl.length = n ∧ SRel fl lenv k σl σr

theorem SRelN.ok (n : Nat) : SubOK fl lenv (SRelN (fl := fl) (lenv := lenv) n) n n where
  mono := fun ⟨h₁, h₂⟩ hk => ⟨h₁, srel_mono h₂ hk⟩
  left := fun ⟨h₁, h₂⟩ => ⟨h₁, by
    intro t ht
    obtain ⟨u, hr⟩ := forall₂_mem_left h₂ t ht
    exact ⟨hr.1, hr.2.2.1⟩⟩
  right := fun ⟨h₁, h₂⟩ => ⟨by rw [← h₂.length_eq, h₁], (srel_closed h₂).2⟩

theorem orel_app (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {n : Nat} {f f' a a' : LBTerm} (hf : ORel fl lenv n f f')
    (ha : ORel fl lenv n a a') : ORel fl lenv n (.app f a) (.app f' a') := by
  refine ⟨by simp [closedn, hf.1, ha.1], by simp [closedn, hf.2.1, ha.2.1], fun k σl σr hl hσ => ?_⟩
  exact or_app hcl hfl (SRelN.ok n) hf.1 ha.1 hf.2.1 ha.2.1
    (fun k σl σr ⟨hl, hσ⟩ => hf.2.2 k σl σr hl hσ) (fun k σl σr ⟨hl, hσ⟩ => ha.2.2 k σl σr hl hσ)
    k σl σr ⟨hl, hσ⟩

theorem errel_orel (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {a b : LBTerm} (h : ErRel lenv a b) :
    ∀ n, closedn n a = true → closedn n b = true → ORel fl lenv n a b := by
  induction h with
  | box b => intro n _ hb; exact orel_box hb
  | bvar i => intro n ha _; exact orel_bvar (by simpa [closedn] using ha)
  | lambda na na' _ ih => intro n ha hb; exact orel_lam (ih (n + 1) ha hb)
  | app _ _ ihf iha =>
    intro n ha hb
    simp only [closedn, Bool.and_eq_true] at ha hb
    exact orel_app hcl hfl (ihf n ha.1 hb.1) (iha n ha.2 hb.2)
  | letIn na na' _ _ ihb ihc =>
    intro n ha hb
    simp only [closedn, Bool.and_eq_true] at ha hb
    exact orel_letIn hcl hfl (ihb n ha.1 hb.1) (ihc (n + 1) ha.2 hb.2)
  | construct ind c => intro n _ _; exact orel_ctor n ind c
  | @delta kn cb body b hl hb _ ih =>
    intro n _ hbn
    have hc := TargetLift.closedn_mono body 0 n (hcl kn cb body hl hb).1 (Nat.zero_le _)
    exact orel_delta hcl hl hb (ih n hc hbn)

/-- The simulation for closed related terms: every right evaluation is matched on the left. -/
theorem orel_sim (hfl : fl.with_constructor_as_block = false) {a b w : LBTerm}
    (h : ORel fl lenv 0 a b) (hev : LBEval fl lenv b w) :
    ∃ v, LBEval fl lenv a v ∧ VRel fl lenv 0 v w := by
  obtain ⟨i, hi⟩ := lbevalN_of_lbeval hfl hev
  obtain ⟨v, hv, hr⟩ := h.2.2 i List.nil List.nil rfl .nil i (Nat.le_refl _) w hi
  exact ⟨v, hv, by simpa [substl] using hr⟩

end NaturalModel.EraseSim2
