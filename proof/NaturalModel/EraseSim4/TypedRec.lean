import NaturalModel.EraseSim4.TypedFix

/-!
# The recursor spine under binders, in the typed relation

`ort_recSpine`: the pipeline's `recLets` spine (the minors let-bound around the fixpoint applied
to the lifted major) against the nested β-form `recApps` of the encoding, in any context `Γ`.
The major is related at `ind I ps` under every related substitution, so the typed condition on
its left values (the hypothesis `hP` of the untyped recursor lemmas) is part of
the premise `ORT Γ (.ind I ps) maj m`. The fixpoint condition is `ORT As.reverse (.pi (.ind I ps)
B) F F'` (the typed `FixRel`).

Auxiliary: `srt_append` (substitutions of a concatenated context), `ort_lift` (weakening by
lifting), `ort_extend` (weakening of a term closed in a prefix context), `crt_beta`,
`crt_mkApps`.
-/

namespace NaturalModel.EraseSim4

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-! ## Contexts and weakening -/

theorem srt_append {Δ Γ : List TyC} {k : Nat} {σl σr : List LBTerm}
    (h : SRT fl lenv T (Δ ++ Γ) k σl σr) :
    SRT fl lenv T Δ k (σl.take Δ.length) (σr.take Δ.length) ∧
      SRT fl lenv T Γ k (σl.drop Δ.length) (σr.drop Δ.length) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only [List.length_append] at h₁ h₂
  refine ⟨⟨by simp; omega, by simp; omega, fun i A l r hA hl hr => ?_⟩,
    ⟨by simp; omega, by simp; omega, fun i A l r hA hl hr => ?_⟩⟩
  · have hi : i < Δ.length := (List.getElem?_eq_some_iff.mp hA).1
    rw [List.getElem?_take_of_lt hi] at hl hr
    exact h₃ i A l r (by rw [List.getElem?_append_left hi]; exact hA) hl hr
  · rw [List.getElem?_drop] at hl hr
    exact h₃ (Δ.length + i) A l r (by rw [List.getElem?_append_right (by omega)]; simpa using hA)
      hl hr

/-- **Weakening by lifting**: a pair related in `Γ` is related, lifted, in `Δ ++ Γ`. -/
theorem ort_lift {Δ Γ : List TyC} {A : TyC} {a e : LBTerm} (h : ORT fl lenv T Γ A a e) :
    ORT fl lenv T (Δ ++ Γ) A (lbLift Δ.length 0 a) (lbLift Δ.length 0 e) := by
  refine ⟨?_, ?_, fun k σl σr hσ => ?_⟩
  · have := TargetLift.closedn_lbLift Δ.length a Γ.length 0 h.1 (Nat.zero_le _)
    simpa [Nat.add_comm] using this
  · have := TargetLift.closedn_lbLift Δ.length e Γ.length 0 h.2.1 (Nat.zero_le _)
    simpa [Nat.add_comm] using this
  obtain ⟨_, hΓ⟩ := srt_append hσ
  have hl : (σl.take Δ.length).length = Δ.length := by simp; have := hσ.1; simp at this; omega
  have hr : (σr.take Δ.length).length = Δ.length := by simp; have := hσ.2.1; simp at this; omega
  have e₁ := substl_append_lift (σl.take Δ.length) (σl.drop Δ.length) a
  have e₂ := substl_append_lift (σr.take Δ.length) (σr.drop Δ.length) e
  rw [List.take_append_drop, hl] at e₁
  rw [List.take_append_drop, hr] at e₂
  rw [e₁, e₂]
  exact h.2.2 k _ _ hΓ

/-- **Weakening of a pair closed in a prefix context.** -/
theorem ort_extend {Δ Γ : List TyC} {A : TyC} {a e : LBTerm} (h : ORT fl lenv T Δ A a e) :
    ORT fl lenv T (Δ ++ Γ) A a e := by
  refine ⟨TargetLift.closedn_mono a _ _ h.1 (by simp),
    TargetLift.closedn_mono e _ _ h.2.1 (by simp), fun k σl σr hσ => ?_⟩
  obtain ⟨hΔ, _⟩ := srt_append hσ
  obtain ⟨cl, cr⟩ := srt_closed hΔ
  have e₁ := substl_append (σl.take Δ.length) (σl.drop Δ.length) a
  have e₂ := substl_append (σr.take Δ.length) (σr.drop Δ.length) e
  rw [List.take_append_drop] at e₁ e₂
  rw [e₁, e₂, substl_closed _ _ (inst_closed cl hΔ.1 h.1),
    substl_closed _ _ (inst_closed cr hΔ.2.1 h.2.1)]
  exact h.2.2 k _ _ hΔ

/-! ## Closed terms -/

/-- A β-redex on both sides, with value arguments, at the same index. -/
theorem crt_beta {k : Nat} {B : TyC} {na na' : BinderName} {b b' v w : LBTerm}
    (hv : LBEval fl lenv v v) (hw : LBEval fl lenv w w)
    (h : CRT fl lenv T k B (csubst v 0 b) (csubst w 0 b')) :
    CRT fl lenv T k B (.app (.lambda na b) v) (.app (.lambda na' b') w) := by
  intro i hi r hr
  obtain ⟨wf, wa, n₁, n₂, n, h₁, h₂, hk, rfl⟩ := appK_inv hr
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda h₁
  obtain rfl := Test.LBEval.deterministic h₂.toEval hw
  obtain ⟨u, hu, hru⟩ := h n (by omega) r (appK_lambda hk)
  exact ⟨u, .beta (.atom rfl) hv hu, vrt_mono hru (by omega)⟩

/-- Iterated `Π` skeletons. -/
def piN : List TyC → TyC → TyC
  | [], B => B
  | A :: As, B => .pi A (piN As B)

theorem crt_mkApps (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {k : Nat} :
    ∀ {As : List TyC} {B : TyC} {as as' : List LBTerm} {f f' : LBTerm},
      as.length = As.length → as'.length = As.length →
      (∀ (i : Nat) (A : TyC) (a a' : LBTerm), As[i]? = some A → as[i]? = some a → as'[i]? = some a' →
        closedn 0 a = true ∧ closedn 0 a' = true ∧ CRT fl lenv T k A a a') →
      CRT fl lenv T k (piN As B) f f' → CRT fl lenv T k B (mkApps f as) (mkApps f' as')
  | [], _, [], [], _, _, _, _, _, hf => hf
  | [], _, _ :: _, _, _, _, h, _, _, _ => by simp at h
  | [], _, [], _ :: _, _, _, _, h, _, _ => by simp at h
  | _ :: _, _, [], _, _, _, h, _, _, _ => by simp at h
  | _ :: _, _, _ :: _, [], _, _, _, h, _, _ => by simp at h
  | A :: As, B, a :: as, a' :: as', f, f', h₁, h₂, H, hf => by
    obtain ⟨c₁, c₂, ha⟩ := H 0 A a a' rfl rfl rfl
    exact crt_mkApps hcl hfl (As := As) (as := as) (as' := as') (f := .app f a) (f' := .app f' a')
      (by simpa using h₁) (by simpa using h₂)
      (fun i A a a' hA ha ha' => H (i + 1) A a a' (by simpa using hA) (by simpa using ha)
        (by simpa using ha')) (crt_app hcl hfl c₁ c₂ hf ha)

/-! ## The recursor spine -/

/-- **The let-spine of `visitRec` against the nested β-form**, typed: the minor at position `i`
related at `As[i]` in `Γ`, the body related in the context extended by the minors' skeletons. -/
theorem ort_recLets (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Γ : List TyC} {B : TyC} :
    ∀ (L : List (LBTerm × Erasure.RecMinor)) (es : List LBTerm) (As Δ : List TyC) (b b' : LBTerm),
      L.length = es.length → es.length = As.length →
      (∀ (i : Nat) (a : LBTerm) (mi : Erasure.RecMinor) (e : LBTerm) (A : TyC), L[i]? = some (a, mi) →
        es[i]? = some e → As[i]? = some A → ORT fl lenv T Γ A a e) →
      ORT fl lenv T (As.reverse ++ Δ ++ Γ) B b b' →
      ORT fl lenv T (Δ ++ Γ) B (recLets Δ.length L b) (recApps Δ.length es b')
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
        have ih := ort_recLets hcl hfl L es As (A :: Δ) b b' (by simpa using h₁) (by simpa using h₂)
          (fun i a' mi' e' A' x₁ x₂ x₃ => hm (i + 1) a' mi' e' A' (by simpa using x₁)
            (by simpa using x₂) (by simpa using x₃))
          (by simpa [List.reverse_cons, List.append_assoc] using hb)
        simp only [List.length_cons] at ih
        exact ort_letBeta hcl hfl (ort_lift (Δ := Δ) ha) (by simpa using ih)

/-- **The recursor spine under binders** (the erasure rule for a recursor spine as `let`s, at any
depth, at the λ□ level). -/
theorem ort_recSpine (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Γ : List TyC} {I : InductiveId} {ps : List TyC} {B : TyC}
    (L : List (LBTerm × Erasure.RecMinor)) (es : List LBTerm) (As : List TyC)
    (h₁ : L.length = es.length) (h₂ : es.length = As.length)
    (hm : ∀ (i : Nat) (a : LBTerm) (mi : Erasure.RecMinor) (e : LBTerm) (A : TyC), L[i]? = some (a, mi) →
      es[i]? = some e → As[i]? = some A → ORT fl lenv T Γ A a e)
    {F F' maj m : LBTerm} (hmaj : ORT fl lenv T Γ (.ind I ps) maj m)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I ps) B) F F') :
    ORT fl lenv T Γ B (recLets 0 L (.app F (lbLift L.length 0 maj)))
      (recApps 0 es (.app F' (lbLift L.length 0 m))) := by
  have hl : L.length = As.reverse.length := by simp; omega
  have hb : ORT fl lenv T (As.reverse ++ List.nil ++ Γ) B (.app F (lbLift L.length 0 maj))
      (.app F' (lbLift L.length 0 m)) := by
    rw [List.append_nil, hl]
    exact ort_app hcl hfl (ort_extend hfix) (ort_lift hmaj)
  have := ort_recLets hcl hfl (Γ := Γ) (B := B) L es As List.nil _ _ h₁ h₂ hm hb
  simpa using this

end NaturalModel.EraseSim4
