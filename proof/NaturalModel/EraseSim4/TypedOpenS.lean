import NaturalModel.EraseSim4.TypedLet

/-!
# The typed open relation over an arbitrary substitution relation

`ORT Γ` closes both sides by `SRT Γ`-related substitutions of the same length. In a context with
`let`-bound locals the two sides have different free variables (the translation inlines the bound
value), and the substitution relation is `SDT` (TypedLet). `OTS S nl nr A a b` is the typed open
relation over a substitution relation `S` satisfying `SubOK`: the left side closed under `nl`, the right
under `nr`. `ORT Γ` is `OTS (SRT Γ) Γ.length Γ.length` (`ort_iff_ots`), and `ORTD Δ Γs` is
`OTS (SDT Δ Γs) Δ.length n` on `erG` (`ortD_iff_ots`).

Binders that the λ□ lemmas enter on both sides (the minors of `recLets`/`recApps`) extend `S` by an
`SRT`-related block (`SA`). This file restates over `OTS` the λ□ lemmas that the recursor,
projection and constructor cases use: `ots_app`, `ots_lift`, `ots_extend`, `ots_letBeta`,
`ots_recLets`, `ots_recSpine`, `ots_projRec`, `ots_ctorSpine`, `ots_recFix_of_recLet`.
-/

namespace NaturalModel.EraseSim4

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

section Def
variable (fl lenv T)

/-- The typed open relation over a substitution relation `S`. -/
def OTS (S : Nat → List LBTerm → List LBTerm → Prop) (nl nr : Nat) (A : TyC) (a b : LBTerm) : Prop :=
  closedn nl a = true ∧ closedn nr b = true ∧
    ∀ k σl σr, S k σl σr → CRT fl lenv T k A (substl σl a) (substl σr b)

/-- The realizer obligation over `S`. -/
def RzS (S : Nat → List LBTerm → List LBTerm → Prop) (A : TyC) (b : LBTerm) : Prop :=
  ∀ k σl σr, S k σl σr → ∀ w i, LBEvalN fl lenv (substl σr b) w i → T.rz A w

/-- `S` extended by a block of binders with skeletons `Δ` (innermost first). -/
def SA (Δ : List TyC) (S : Nat → List LBTerm → List LBTerm → Prop) (k : Nat) (σl σr : List LBTerm) :
    Prop :=
  ∃ vs ws σl₀ σr₀, σl = vs ++ σl₀ ∧ σr = ws ++ σr₀ ∧ SRT fl lenv T Δ k vs ws ∧ S k σl₀ σr₀

end Def

theorem ort_iff_ots {Γ : List TyC} {A : TyC} {a b : LBTerm} :
    ORT fl lenv T Γ A a b ↔ OTS fl lenv T (SRT fl lenv T Γ) Γ.length Γ.length A a b := Iff.rfl

theorem ortD_iff_ots {ζ : Metalean.Sigs} {Ep : ErParams ζ} {ℓ n : Nat} {Δ : MLCtx ζ ℓ n}
    {Γs : List TyC} {A : TyC} {a : LBTerm} {t : Metalean.Expr ζ ℓ n} :
    ORTD fl lenv T Ep Δ Γs A a t ↔
      OTS fl lenv T (SDT fl lenv T Ep Δ Γs) Δ.length n A a (erG Ep t) := Iff.rfl

theorem rzD_iff_rzS {ζ : Metalean.Sigs} {Ep : ErParams ζ} {ℓ n : Nat} {Δ : MLCtx ζ ℓ n}
    {Γs : List TyC} {A : TyC} {b : LBTerm} :
    RzD fl lenv T Ep Δ Γs A b ↔ RzS fl lenv T (SDT fl lenv T Ep Δ Γs) A b := Iff.rfl

theorem sdt_ok {ζ : Metalean.Sigs} {Ep : ErParams ζ} {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) (Γs : List TyC) :
    SubOK fl lenv (SDT fl lenv T Ep Δ Γs) Δ.length n where
  mono := fun h hk => sdt_mono h hk
  left := fun h => ⟨h.1, h.2.1⟩
  right := fun h => ⟨h.2.2.1, h.2.2.2.1⟩

theorem srt_ok (Γ : List TyC) : SubOK fl lenv (SRT fl lenv T Γ) Γ.length Γ.length where
  mono := fun h hk => srt_mono h hk
  left := fun {k σl σr} h => ⟨h.1, fun t ht => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have h1 := h.1
    have h2 := h.2.1
    have hiΓ : i < Γ.length := by omega
    have hir : i < σr.length := by omega
    have h' := h.2.2 i Γ[i] σl[i] σr[i] (List.getElem?_eq_getElem hiΓ) (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hir)
    exact ⟨h'.1.1, h'.1.2.2.1⟩⟩
  right := fun h => ⟨h.2.1, (srt_closed h).2⟩

variable {S S' : Nat → List LBTerm → List LBTerm → Prop}

theorem sa_ok {Δ : List TyC} {nl nr : Nat} (hS : SubOK fl lenv S nl nr) :
    SubOK fl lenv (SA fl lenv T Δ S) (Δ.length + nl) (Δ.length + nr) where
  mono := fun ⟨vs, ws, σl₀, σr₀, e₁, e₂, h₁, h₂⟩ hk =>
    ⟨vs, ws, σl₀, σr₀, e₁, e₂, srt_mono h₁ hk, hS.mono h₂ hk⟩
  left := fun ⟨vs, ws, σl₀, σr₀, e₁, e₂, h₁, h₂⟩ => by
    subst e₁
    refine ⟨by simp [h₁.1, (hS.left h₂).1], fun t ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · exact ((srt_ok Δ).left h₁).2 t ht
    · exact (hS.left h₂).2 t ht
  right := fun ⟨vs, ws, σl₀, σr₀, e₁, e₂, h₁, h₂⟩ => by
    subst e₂
    refine ⟨by simp [h₁.2.1, (hS.right h₂).1], fun t ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · exact (srt_closed h₁).2 t ht
    · exact (hS.right h₂).2 t ht

theorem ots_weaken {nl nr : Nat} {A : TyC} {a b : LBTerm} (hSS : ∀ {k σl σr}, S' k σl σr → S k σl σr)
    (h : OTS fl lenv T S nl nr A a b) : OTS fl lenv T S' nl nr A a b :=
  ⟨h.1, h.2.1, fun k σl σr hσ => h.2.2 k σl σr (hSS hσ)⟩

theorem sa_nil {k : Nat} {σl σr : List LBTerm} (h : S k σl σr) : SA fl lenv T List.nil S k σl σr :=
  ⟨List.nil, List.nil, σl, σr, rfl, rfl, ⟨rfl, rfl, fun i A l r hA => by simp at hA⟩, h⟩

theorem sa_cons {A : TyC} {Δ : List TyC} {k : Nat} {σl σr : List LBTerm}
    (h : SA fl lenv T (A :: List.nil) (SA fl lenv T Δ S) k σl σr) : SA fl lenv T (A :: Δ) S k σl σr := by
  obtain ⟨vs, ws, σl₁, σr₁, rfl, rfl, h₁, vs', ws', σl₀, σr₀, rfl, rfl, h₂, h₃⟩ := h
  match vs, ws, h₁ with
  | v :: List.nil, w :: List.nil, h₁ =>
    obtain ⟨hcv, hr⟩ := h₁.2.2 0 A v w rfl rfl rfl
    exact ⟨v :: vs', w :: ws', σl₀, σr₀, rfl, rfl, srt_cons h₂ hcv hr, h₃⟩
  | List.nil, _, h₁ => have := h₁.1; simp at this
  | _ :: _ :: _, _, h₁ => have := h₁.1; simp at this
  | _ :: List.nil, List.nil, h₁ => have := h₁.2.1; simp at this
  | _ :: List.nil, _ :: _ :: _, h₁ => have := h₁.2.1; simp at this

theorem sa_append {Δ₁ Δ₂ : List TyC} {k : Nat} {σl σr : List LBTerm}
    (h : SA fl lenv T (Δ₁ ++ Δ₂) S k σl σr) : SA fl lenv T Δ₁ (SA fl lenv T Δ₂ S) k σl σr := by
  obtain ⟨vs, ws, σl₀, σr₀, rfl, rfl, h₁, h₂⟩ := h
  obtain ⟨hΔ₁, hΔ₂⟩ := srt_append h₁
  refine ⟨vs.take Δ₁.length, ws.take Δ₁.length, vs.drop Δ₁.length ++ σl₀, ws.drop Δ₁.length ++ σr₀,
    by rw [← List.append_assoc, List.take_append_drop], by rw [← List.append_assoc, List.take_append_drop], hΔ₁, vs.drop Δ₁.length, ws.drop Δ₁.length, σl₀, σr₀, rfl, rfl, hΔ₂, h₂⟩

/-! ## Compatibility -/

theorem ots_app (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {nl nr : Nat}
    (hS : SubOK fl lenv S nl nr) {A B : TyC} {f f' a a' : LBTerm}
    (hf : OTS fl lenv T S nl nr (.pi A B) f f') (ha : OTS fl lenv T S nl nr A a a') :
    OTS fl lenv T S nl nr B (.app f a) (.app f' a') := by
  refine ⟨by simp [closedn, hf.1, ha.1], by simp [closedn, hf.2.1, ha.2.1], fun k σl σr hσ => ?_⟩
  rw [substl_app, substl_app]
  exact crt_app hcl hfl (inst_closed (hS.closedL hσ) (hS.left hσ).1 ha.1)
    (inst_closed (hS.closedR hσ) (hS.right hσ).1 ha.2.1) (hf.2.2 k σl σr hσ) (ha.2.2 k σl σr hσ)

/-- Weakening by lifting. -/
theorem ots_lift {Δ : List TyC} {nl nr : Nat} {A : TyC} {a e : LBTerm}
    (h : OTS fl lenv T S nl nr A a e) :
    OTS fl lenv T (SA fl lenv T Δ S) (Δ.length + nl) (Δ.length + nr) A
      (lbLift Δ.length 0 a) (lbLift Δ.length 0 e) := by
  refine ⟨?_, ?_, fun k σl σr hσ => ?_⟩
  · have := TargetLift.closedn_lbLift Δ.length a nl 0 h.1 (Nat.zero_le _)
    simpa [Nat.add_comm] using this
  · have := TargetLift.closedn_lbLift Δ.length e nr 0 h.2.1 (Nat.zero_le _)
    simpa [Nat.add_comm] using this
  obtain ⟨vs, ws, σl₀, σr₀, rfl, rfl, h₁, h₂⟩ := hσ
  have e₁ := substl_append_lift vs σl₀ a
  have e₂ := substl_append_lift ws σr₀ e
  rw [h₁.1] at e₁
  rw [h₁.2.1] at e₂
  rw [e₁, e₂]
  exact h.2.2 k _ _ h₂

/-- Weakening of a pair closed in the binder block. -/
theorem ots_extend {Δ : List TyC} {nl nr : Nat} {A : TyC} {a e : LBTerm}
    (h : ORT fl lenv T Δ A a e) :
    OTS fl lenv T (SA fl lenv T Δ S) (Δ.length + nl) (Δ.length + nr) A a e := by
  refine ⟨TargetLift.closedn_mono a _ _ h.1 (by simp),
    TargetLift.closedn_mono e _ _ h.2.1 (by simp), fun k σl σr hσ => ?_⟩
  obtain ⟨vs, ws, σl₀, σr₀, rfl, rfl, h₁, h₂⟩ := hσ
  obtain ⟨cl, cr⟩ := srt_closed h₁
  rw [substl_append, substl_append, substl_closed _ _ (inst_closed cl h₁.1 h.1),
    substl_closed _ _ (inst_closed cr h₁.2.1 h.2.1)]
  exact h.2.2 k _ _ h₁

/-- A left `let` against a right β-redex, over `S`. -/
theorem ots_letBeta (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {nl nr : Nat} (hS : SubOK fl lenv S nl nr) {A B : TyC} {na na' : BinderName}
    {v v' b b' : LBTerm} (hv : OTS fl lenv T S nl nr A v v')
    (hb : OTS fl lenv T (SA fl lenv T (A :: List.nil) S) (1 + nl) (1 + nr) B b b') :
    OTS fl lenv T S nl nr B (.letIn na v b) (.app (.lambda na' b') v') := by
  have hb₁ : closedn (nl + 1) b = true := by rw [Nat.add_comm]; exact hb.1
  have hb₂ : closedn (nr + 1) b' = true := by rw [Nat.add_comm]; exact hb.2.1
  refine ⟨by simp [closedn, hv.1, hb₁], by simp [closedn, hv.2.1, hb₂],
    fun k σl σr hσ i hi w hw => ?_⟩
  rw [substl_letIn]
  rw [substl_app, substl_lambda] at hw
  have cl := hS.closedL hσ
  have cr := hS.closedR hσ
  obtain ⟨wf, wb, n₀, n₁, n₂, h₀, hb', hk, rfl⟩ := appK_inv hw
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda h₀
  have hc' := appK_lambda hk
  obtain ⟨vb, hvb, hrb⟩ := hv.2.2 k σl σr hσ n₁ (by omega) _ hb'
  have hvbc : closedn 0 vb = true := LBEval.closed hcl hfl hvb (inst_closed cl (hS.left hσ).1 hv.1)
  have hwbc := LBEval.closed hcl hfl hb'.toEval (inst_closed cr (hS.right hσ).1 hv.2.1)
  rw [csubst_substl1 hwbc σr b' cr] at hc'
  have hσ' : SA fl lenv T (A :: List.nil) S (k - n₁) (vb :: σl) (wb :: σr) :=
    ⟨vb :: List.nil, wb :: List.nil, σl, σr, rfl, rfl,
      srt_cons ⟨rfl, rfl, fun i A l r hA => by simp at hA⟩ ⟨hvbc, hwbc, hvb.idem, hb'.toEval.idem⟩ hrb,
      hS.mono hσ (by omega)⟩
  obtain ⟨u, hu, hr⟩ := hb.2.2 (k - n₁) (vb :: σl) (wb :: σr) hσ' n₂ (by omega) w hc'
  exact ⟨u, .zeta hvb (by rw [csubst_substl1 hvbc σl b cl]; exact hu), vrt_mono hr (by omega)⟩

/-! ## The recursor spine -/

/-- `ort_recLets` over `S`. -/
theorem ots_recLets (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {nl nr : Nat} (hS : SubOK fl lenv S nl nr) {B : TyC} :
    ∀ (L : List (LBTerm × Erasure.RecMinor)) (es : List LBTerm) (As Δ : List TyC) (b b' : LBTerm),
      L.length = es.length → es.length = As.length →
      (∀ (i : Nat) (a : LBTerm) (mi : Erasure.RecMinor) (e : LBTerm) (A : TyC), L[i]? = some (a, mi) →
        es[i]? = some e → As[i]? = some A → OTS fl lenv T S nl nr A a e) →
      OTS fl lenv T (SA fl lenv T (As.reverse ++ Δ) S) ((As.reverse ++ Δ).length + nl)
        ((As.reverse ++ Δ).length + nr) B b b' →
      OTS fl lenv T (SA fl lenv T Δ S) (Δ.length + nl) (Δ.length + nr) B
        (recLets Δ.length L b) (recApps Δ.length es b')
  | [], es, As, Δ, b, b', h₁, h₂, _, hb => by
    cases es with
    | nil =>
      cases As with
      | nil => simpa [recLets, recApps] using hb
      | cons => simp at h₂
    | cons => simp at h₁
  | (a, mi) :: L, es, As, Δ, b, b', h₁, h₂, hm, hb => by
    cases es with
    | nil => simp at h₁
    | cons e es =>
      cases As with
      | nil => simp at h₂
      | cons A As =>
        simp only [recLets, recApps]
        have ha := hm 0 a mi e A rfl rfl rfl
        have hb' : OTS fl lenv T (SA fl lenv T (As.reverse ++ A :: Δ) S)
            ((As.reverse ++ A :: Δ).length + nl) ((As.reverse ++ A :: Δ).length + nr) B b b' := by
          have e : (A :: As).reverse ++ Δ = As.reverse ++ A :: Δ := by simp
          rw [e] at hb; exact hb
        have ih := ots_recLets hcl hfl hS L es As (A :: Δ) b b' (by simpa using h₁)
          (by simpa using h₂)
          (fun i a' mi' e' A' x₁ x₂ x₃ => hm (i + 1) a' mi' e' A' (by simpa using x₁)
            (by simpa using x₂) (by simpa using x₃)) hb'
        have e1 : (A :: Δ).length + nl = 1 + (Δ.length + nl) := by simp; omega
        have e2 : (A :: Δ).length + nr = 1 + (Δ.length + nr) := by simp; omega
        rw [e1, e2] at ih
        simp only [List.length_cons] at ih
        exact ots_letBeta hcl hfl (sa_ok hS) (ots_lift (Δ := Δ) ha) (ots_weaken sa_cons ih)

/-- `ort_recSpine` over `S`. -/
theorem ots_recSpine (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {nl nr : Nat} (hS : SubOK fl lenv S nl nr) {I : InductiveId} {ps : List TyC} {B : TyC}
    (L : List (LBTerm × Erasure.RecMinor)) (es : List LBTerm) (As : List TyC)
    (h₁ : L.length = es.length) (h₂ : es.length = As.length)
    (hm : ∀ (i : Nat) (a : LBTerm) (mi : Erasure.RecMinor) (e : LBTerm) (A : TyC), L[i]? = some (a, mi) →
      es[i]? = some e → As[i]? = some A → OTS fl lenv T S nl nr A a e)
    {F F' maj m : LBTerm} (hmaj : OTS fl lenv T S nl nr (.ind I ps) maj m)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I ps) B) F F') :
    OTS fl lenv T S nl nr B (recLets 0 L (.app F (lbLift L.length 0 maj)))
      (recApps 0 es (.app F' (lbLift L.length 0 m))) := by
  have hl : L.length = As.reverse.length := by simp; omega
  have hb : OTS fl lenv T (SA fl lenv T (As.reverse ++ List.nil) S)
      ((As.reverse ++ List.nil).length + nl) ((As.reverse ++ List.nil).length + nr) B
      (.app F (lbLift L.length 0 maj)) (.app F' (lbLift L.length 0 m)) := by
    rw [List.append_nil, hl]
    exact ots_app hcl hfl (sa_ok hS) (ots_extend hfix) (ots_lift hmaj)
  have := ots_recLets hcl hfl hS (B := B) L es As List.nil _ _ h₁ h₂ hm hb
  simp only [List.length_nil, Nat.zero_add] at this
  exact ots_weaken sa_nil this

/-- `ort_recFix_of_recLet` over `S`. -/
theorem ots_recFix_of_recLet {nl nr : Nat} (hS : SubOK fl lenv S nl nr) {B : TyC} {r : LBTerm}
    {ws : List LBTerm} {minors : List Erasure.RecMinor} {F maj' : LBTerm}
    (hlen : minors.length = ws.length)
    (hws : ∀ w ∈ ws, closedn 0 w = true ∧ ∀ y, LBEval fl lenv w y → y = w)
    (hF : closedn ws.length F = true) (hmaj : closedn nl maj' = true)
    (h : OTS fl lenv T S nl nr B (recLets 0 (ws.zip minors) (.app F (lbLift ws.length 0 maj'))) r) :
    OTS fl lenv T S nl nr B (mkApps (substl ws.reverse F) (List.nil ++ [maj'] ++ List.nil)) r := by
  have hwc : ∀ w ∈ ws.reverse, closedn 0 w = true := fun w hw => (hws w (List.mem_reverse.mp hw)).1
  have hcF : closedn 0 (substl ws.reverse F) = true := inst_closed hwc (by simp) hF
  have hfst : (ws.zip minors).map Prod.fst = ws := List.map_fst_zip (by omega)
  have hL : ∀ p ∈ ws.zip minors, closedn 0 p.1 = true ∧ ∀ y, LBEval fl lenv p.1 y → y = p.1 :=
    fun p hp => hws p.1 (List.of_mem_zip hp).1
  have hLc : ∀ p ∈ ws.zip minors, closedn 0 p.1 = true := fun p hp => (hL p hp).1
  have hzl : (ws.zip minors).length = ws.length := by simp [hlen]
  refine ⟨?_, h.2.1, ?_⟩
  · simp only [List.nil_append, List.append_nil, mkApps, closedn, Bool.and_eq_true]
    exact ⟨TargetLift.closedn_mono _ 0 _ hcF (Nat.zero_le _), hmaj⟩
  · intro k σl σr hσ i hi r' hr
    have cl := hS.closedL hσ
    simp only [List.nil_append, List.append_nil, mkApps, substl_app, substl_closed _ _ hcF] at hr ⊢
    obtain ⟨v, hv, hrel⟩ := h.2.2 k σl σr hσ i hi r' hr
    refine ⟨v, ?_, hrel⟩
    rw [substl_recLets σl _ _ cl hLc, hzl, substlK_app, substlK_closed _ _ _ hF,
      substlK_lift _ _ _ cl] at hv
    have := lbeval_recLets_vals _ _ v hL hv
    rw [hfst, substl_app, show lbLift ws.length 0 (substl σl maj') =
      lbLift ws.reverse.length 0 (substl σl maj') by simp, substl_lift_self] at this
    exact this

/-! ## Projections and constructor spines -/

/-- `ort_projRec` over `S`. -/
theorem ots_projRec (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {nl nr : Nat} (hS : SubOK fl lenv S nl nr) {p : ProjectionInfo} {nm na : BinderName}
    {ns : List BinderName} {e m : LBTerm}
    {ps fts : List TyC} {A : TyC} (hsig : T.sig p.indType ps 0 = some fts)
    (hfa : fts[p.fieldIdx]? = some A) (hi : p.fieldIdx < ns.length)
    (hcF : closedn 1 (structFix nm na p.indType p.paramCount ns) = true)
    (hem : OTS fl lenv T S nl nr (.ind p.indType ps) e m) :
    OTS fl lenv T S nl nr A (.proj p e)
      (recApps 0 ([projMinor ns.length p.fieldIdx])
        (.app (structFix nm na p.indType p.paramCount ns) (lbLift 1 0 m))) := by
  have hcP : closedn 0 (projMinor ns.length p.fieldIdx) = true := by
    unfold projMinor; rw [closedn_lams]; simp [closedn]; omega
  refine ⟨by simpa [closedn] using hem.1, ?_, fun k σl σr hσ i hi' r hr => ?_⟩
  · simp only [recApps, closedn, Bool.and_eq_true, lbLift_zero]
    refine ⟨⟨TargetLift.closedn_mono _ _ _ hcF (by omega), ?_⟩, TargetLift.closedn_mono _ _ _ hcP (by omega)⟩
    have := TargetLift.closedn_lbLift 1 m nr 0 hem.2.1 (Nat.zero_le _)
    simpa [Nat.add_comm] using this
  have cr := hS.closedR hσ
  have hcM : closedn 0 (substl σr m) = true := inst_closed cr (hS.right hσ).1 hem.2.1
  simp only [recApps, lbLift_zero, substl_app, substl_lambda, substl_closed _ _ hcP] at hr
  rw [show substl1 σr (.app (structFix nm na p.indType p.paramCount ns) (lbLift 1 0 m)) =
      .app (structFix nm na p.indType p.paramCount ns) (lbLift 1 0 (substl σr m)) from by
    show substlK 1 σr (.app _ _) = _
    rw [substlK_app, substlK_closed 1 σr _ hcF, substlK1_lift σr m cr]] at hr
  have hPe : LBEval fl lenv (projMinor ns.length p.fieldIdx) (projMinor ns.length p.fieldIdx) := by
    obtain ⟨n', hn'⟩ : ∃ n', ns.length = n' + 1 := ⟨ns.length - 1, by omega⟩
    unfold projMinor; rw [hn', lams_succ]; exact lbeval_lambda_self _ _
  obtain ⟨n, hn, h⟩ := lbevalN_beta_inv hPe hr
  simp only [csubst, csubst_lift1] at h
  obtain ⟨x, hx, hrel⟩ := crt_projRec hcl hfl hsig hfa hi hcF hcM (hem.2.2 k σl σr hσ) n (by omega) r h
  rw [substl_proj]
  exact ⟨x, hx, vrt_mono hrel (by omega)⟩

/-- `ort_ctorSpine` over `S`. -/
theorem ots_ctorSpine (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {nl nr : Nat} (hS : SubOK fl lenv S nl nr) {I : InductiveId} {ps : List TyC} {c : Nat}
    {mdecl : MutualInductiveBody}
    {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hlk : lookupCtor lenv I c = some (mdecl, idecl, cdecl)) {fts : List TyC}
    (hsig : T.sig I ps c = some fts) (hfts : fts.length = cdecl.nargs) (al ar : List LBTerm)
    (hlen : al.length = mdecl.npars + cdecl.nargs) (hlen' : ar.length = al.length)
    (hpar : ∀ q, q < mdecl.npars → al[q]? = some .box ∧ ar[q]? = some .box)
    (hfld : ∀ q a b A, mdecl.npars ≤ q → al[q]? = some a → ar[q]? = some b → fts[q - mdecl.npars]? = some A →
      OTS fl lenv T S nl nr A a b)
    (hrz : RzS fl lenv T S (.ind I ps) (mkApps (.construct I c List.nil) ar)) :
    OTS fl lenv T S nl nr (.ind I ps) (mkApps (.construct I c List.nil) al)
      (mkApps (.construct I c List.nil) ar) := by
  have hcla : ∀ a ∈ al, closedn nl a = true := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ha
    by_cases hq' : q < mdecl.npars
    · have := (hpar q hq').1; rw [List.getElem?_eq_getElem hq] at this
      rw [Option.some.inj this]; rfl
    · have hA : ∃ A, fts[q - mdecl.npars]? = some A := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨A, hA⟩ := hA
      exact (hfld q al[q] ar[q] A (by omega) (List.getElem?_eq_getElem hq)
        (List.getElem?_eq_getElem (by omega)) hA).1
  have hclb : ∀ b ∈ ar, closedn nr b = true := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
    by_cases hq' : q < mdecl.npars
    · have := (hpar q hq').2; rw [List.getElem?_eq_getElem hq] at this
      rw [Option.some.inj this]; rfl
    · have hA : ∃ A, fts[q - mdecl.npars]? = some A := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨A, hA⟩ := hA
      exact (hfld q al[q] ar[q] A (by omega) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem hq) hA).2.1
  refine ⟨cl_mkApps.mpr ⟨rfl, hcla⟩, cl_mkApps.mpr ⟨rfl, hclb⟩, fun k σl σr hσ => ?_⟩
  have cl := hS.closedL hσ
  have cr := hS.closedR hσ
  have hrz' := hrz k σl σr hσ
  rw [EraseSim2.substl_mkApps, EraseSim2.substl_mkApps, substl_closed _ _ rfl, substl_closed _ _ rfl]
    at *
  refine crt_ctorSpine hcl hfl hlk hsig hfts _ _ (by simp [hlen]) (by simp [hlen']) ?_ ?_
    (fun i _ r hr => hrz' r i hr)
  · intro q hq
    have h := hpar q hq
    simp only [List.getElem?_map, h.1, h.2, Option.map_some, substl_box, and_self]
  · intro q a b A hq ha hb hA
    rw [List.getElem?_map] at ha hb
    obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
    have h := hfld q a₀ b₀ A hq ha₀ hb₀ hA
    exact ⟨inst_closed cl (hS.left hσ).1 h.1, inst_closed cr (hS.right hσ).1 h.2.1, h.2.2 k σl σr hσ⟩

end NaturalModel.EraseSim4
