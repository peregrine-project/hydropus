import EraseProof.TargetFacts

/-!
# The refinement relation between the `#erase` output and `erG`, and its simulation

`ErRel lenv a b` relates a λ□ term `a` of the program that the pipeline's erasure emits (evaluated
in its λ□ environment `lenv`) to a λ□ term `b` obtained by the erasure `erG` of Metalean terms
(`NaturalModel/EraseSim/Terms.lean`). The left side may

* have `□` where the right side has any term (`box`): the pipeline erases proofs and types to `□`
  by typing, `erG` erases only the type formers `Sort`, `Π`, inductive types and
  `Quot` (a proof `fun h => h` is a λ□ `λ` on the right);
* name a constant of `lenv` where the right side has the erasure of its body (`delta`): the
  pipeline emits `tConst` and an environment, `erG` takes the erasure parameter `Ep.cst`, which
  `defs_closed'` instantiates by the erased body (`ADefModel.erases`).

Otherwise the two sides agree constructor by constructor (`bvar`, `lambda`, `app`, `letIn`, the
constructor heads `construct ind c []`).

`errel_sim` is the simulation: if the right side evaluates (in λ□, in any environment containing
the inductive declarations of `lenv`; here `lenv` itself), the left side evaluates, to a related
value. The relation has no rule for `case`, `proj` and `fix`: on the right such terms are related
only to `□`, so the simulation covers right sides that use them (e.g. a recursor encoding chosen
for `Ep.recr`) below a left `□`; a left `case`/`proj`/`fix` (the pipeline's `casesOn`, structure
projections and recursive definitions) is not covered.
-/

namespace NaturalModel.EraseSim

open EraseProof

section Rel

variable (lenv : GlobalDeclarations)

/-- The refinement relation: left, the pipeline's term over `lenv`; right, the term of `erG`. -/
inductive ErRel : LBTerm → LBTerm → Prop
  /-- The pipeline's `□` stands for any term. -/
  | box (b : LBTerm) : ErRel .box b
  | bvar (i : Nat) : ErRel (.bvar i) (.bvar i)
  | lambda {b b' : LBTerm} (na na' : BinderName) : ErRel b b' → ErRel (.lambda na b) (.lambda na' b')
  | app {f f' a a' : LBTerm} : ErRel f f' → ErRel a a' → ErRel (.app f a) (.app f' a')
  | letIn {b b' c c' : LBTerm} (na na' : BinderName) :
      ErRel b b' → ErRel c c' → ErRel (.letIn na b c) (.letIn na' b' c')
  | construct (ind : InductiveId) (c : Nat) : ErRel (.construct ind c []) (.construct ind c [])
  /-- A constant of the pipeline's environment stands for whatever its body stands for. -/
  | delta {k : Kername} {cb : ConstantBody} {body b : LBTerm} :
      lookupConst lenv k = some cb → cb.cst_body = some body → ErRel body b → ErRel (.const k) b

end Rel

variable {lenv : GlobalDeclarations}

theorem errel_mkApps {as as' : List LBTerm} (hs : List.Forall₂ (ErRel lenv) as as') :
    ∀ {f f' : LBTerm}, ErRel lenv f f' → ErRel lenv (mkApps f as) (mkApps f' as') := by
  induction hs with
  | nil => intro f f' hf; exact hf
  | cons h _ ih => intro f f' hf; exact ih (.app hf h)

theorem forall₂_length {R : LBTerm → LBTerm → Prop} {as bs : List LBTerm}
    (h : List.Forall₂ R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem forall₂_append {R : LBTerm → LBTerm → Prop} {a b c d : List LBTerm}
    (h₁ : List.Forall₂ R a b) (h₂ : List.Forall₂ R c d) : List.Forall₂ R (a ++ c) (b ++ d) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

/-- Reverse induction on lists, as used by the inversion lemmas. -/
theorem es_rev_ind {α : Type} {P : List α → Prop} (hnil : P [])
    (hsnoc : ∀ l z, P l → P (l ++ [z])) : ∀ l, P l := by
  intro l
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact hnil
  | cons z l ih => rw [List.reverse_cons]; exact hsnoc _ _ ih

theorem es_mkApps_snoc : ∀ (t : LBTerm) (l : List LBTerm) (x : LBTerm),
    mkApps t (l ++ [x]) = .app (mkApps t l) x
  | _, [], _ => rfl
  | t, a :: l, x => es_mkApps_snoc (.app t a) l x

/-- Substitution: `ErRel` is closed under substituting related terms (the environment's bodies
are closed, so a left constant is unchanged). -/
theorem errel_csubst (hcl : LenvClosed lenv) {s s' : LBTerm} (hs : ErRel lenv s s') :
    ∀ {a b : LBTerm}, ErRel lenv a b → ∀ k, ErRel lenv (csubst s k a) (csubst s' k b) := by
  intro a b h
  induction h with
  | box b => intro k; exact .box _
  | bvar i =>
    intro k
    simp only [csubst]
    split
    · exact hs
    · split
      · exact .bvar _
      · exact .bvar _
  | lambda na na' _ ih => intro k; exact .lambda na na' (ih (k + 1))
  | app _ _ ihf iha => intro k; exact .app (ihf k) (iha k)
  | letIn na na' _ _ ihb ihc => intro k; exact .letIn na na' (ihb k) (ihc (k + 1))
  | construct ind c => intro k; simp only [csubst, csubstL]; exact .construct ind c
  | @delta kn cb body b hl hb _ ih =>
    intro k
    have hcb := (hcl kn cb body hl hb).1
    have he : csubst s k body = body := TargetSubst.csubst_closedn s body 0 k hcb (Nat.zero_le _)
    have := ih k
    rw [he] at this
    exact .delta hl hb this

theorem errel_substl (hcl : LenvClosed lenv) :
    ∀ {σ σ' : List LBTerm}, List.Forall₂ (ErRel lenv) σ σ' →
      ∀ {a b : LBTerm}, ErRel lenv a b → ErRel lenv (substl σ a) (substl σ' b)
  | [], [], .nil, _, _, h => h
  | _ :: _, _ :: _, .cons hs hσ, _, _, h => by
    simp only [substl, List.foldl_cons]
    exact errel_substl hcl hσ (errel_csubst hcl hs h 0)

/-- Left δ-closure: a property of left terms closed under unfolding a constant holds for every
left term related to `b` once it holds for those that are not constants. -/
theorem errel_delta_ind {b : LBTerm} {P : LBTerm → Prop}
    (hδ : ∀ k cb body, lookupConst lenv k = some cb → cb.cst_body = some body → P body →
      P (.const k))
    (hbase : ∀ a, ErRel lenv a b → (∀ k, a ≠ .const k) → P a) :
    ∀ a, ErRel lenv a b → P a := by
  intro a h
  suffices H : ∀ a b', ErRel lenv a b' → b' = b → P a from H a b h rfl
  intro a b' h
  induction h with
  | box b₀ => intro e; subst e; exact hbase _ (.box _) (by intro k h; cases h)
  | bvar i => intro e; subst e; exact hbase _ (.bvar _) (by intro k h; cases h)
  | @lambda b₀ b₀' na na' h0 _ =>
    intro e; subst e; exact hbase _ (.lambda na na' h0) (by intro k h; cases h)
  | @app f₀ f₀' x₀ x₀' h₁ h₂ _ _ => intro e; subst e; exact hbase _ (.app h₁ h₂) (by intro k h; cases h)
  | @letIn b₀ b₀' c₀ c₀' na na' h₁ h₂ _ _ =>
    intro e; subst e; exact hbase _ (.letIn na na' h₁ h₂) (by intro k h; cases h)
  | construct ind c => intro e; subst e; exact hbase _ (.construct _ _) (by intro k h; cases h)
  | delta hl hb _ ih => intro e; exact hδ _ _ _ hl hb (ih e)

/-- A λ□ evaluation result is not headed by a constant (constants are unfolded). -/
theorem LBEval.headOf_ne_const {fl : WcbvFlags} {s t : LBTerm} (hev : LBEval fl lenv s t) :
    ∀ k, headOf t ≠ .const k := by
  induction hev using LBEval.ind with
  | box => intro k h; cases h
  | beta _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaBlock _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue => intro k h; simp only [headOf, headOf_mkApps] at h; cases h
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projBlock _ _ _ _ _ _ _ ih => exact ih
  | projProp => intro k h; cases h
  | construct => intro k h; simp only [headOf, headOf_mkApps] at h; cases h
  | constructBlock => intro k h; cases h
  | appCong _ _ _ ihf => intro k h; exact ihf k h
  | prim => intro k h; cases h
  | atom ha =>
    rename_i t
    intro k h
    cases t <;> simp_all [headOf, lbAtom]

/-- The shape of a left term related to a right term: its head is `□` or a constant, or it agrees
with the right term on the tests of `eval_app_cong`, and it is never a fixpoint or a primitive. -/
theorem errel_head {a b : LBTerm} (h : ErRel lenv a b) :
    headOf a = .box ∨ (∃ k, headOf a = .const k) ∨
      (isConstructApp a = isConstructApp b ∧ isLambdaT a = isLambdaT b ∧ isFixApp a = false ∧
        isFixT a = false ∧ isPrimApp a = false ∧ isBoxT a = false) := by
  induction h with
  | box => exact .inl rfl
  | bvar => exact .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | lambda => exact .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | letIn => exact .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | construct => exact .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | delta => exact .inr (.inl ⟨_, rfl⟩)
  | app _ _ ihf _ =>
    rcases ihf with hb | ⟨k, hk⟩ | ⟨hc, -, hfx, -, hp, -⟩
    · exact .inl (by simpa [headOf] using hb)
    · exact .inr (.inl ⟨k, by simpa [headOf] using hk⟩)
    · refine .inr (.inr ⟨?_, rfl, ?_, rfl, ?_, rfl⟩)
      · simpa [isConstructApp, headOf] using hc
      · simpa [isFixApp, headOf] using hfx
      · simpa [isPrimApp, headOf] using hp

/-- Inversion at a constructor application. -/
theorem errel_inv_ctor {ind : InductiveId} {c : Nat} :
    ∀ (args : List LBTerm) {v : LBTerm}, ErRel lenv v (mkApps (.construct ind c []) args) →
      (∀ k, headOf v ≠ .const k) →
      headOf v = .box ∨ ∃ largs, v = mkApps (.construct ind c []) largs ∧
        List.Forall₂ (ErRel lenv) largs args := by
  refine es_rev_ind ?_ ?_
  · intro v h hk
    cases h with
    | box => exact .inl rfl
    | construct => exact .inr ⟨[], rfl, .nil⟩
    | delta => exact absurd rfl (hk _)
  · intro args z ih v h hk
    rw [es_mkApps_snoc] at h
    cases h with
    | box => exact .inl rfl
    | delta => exact absurd rfl (hk _)
    | @app f _ x _ hf hx =>
      have hk' : ∀ k, headOf f ≠ .const k := fun k e => hk k (by simpa [headOf] using e)
      rcases ih hf hk' with hb | ⟨largs, rfl, hl⟩
      · exact .inl (by simpa [headOf] using hb)
      · refine .inr ⟨largs ++ [x], (es_mkApps_snoc _ _ _).symm, ?_⟩
        exact forall₂_append hl (.cons hx .nil)

/-- Inversion at a fixpoint application: the left side is headed by `□` or a constant. -/
theorem errel_inv_fix {mfix : List (@FixDef LBTerm)} {idx : Nat} :
    ∀ (args : List LBTerm) {v : LBTerm}, ErRel lenv v (mkApps (.fix mfix idx) args) →
      headOf v = .box ∨ ∃ k, headOf v = .const k := by
  refine es_rev_ind ?_ ?_
  · intro v h
    cases h with
    | box => exact .inl rfl
    | delta => exact .inr ⟨_, rfl⟩
  · intro args z ih v h
    rw [es_mkApps_snoc] at h
    cases h with
    | box => exact .inl rfl
    | delta => exact .inr ⟨_, rfl⟩
    | app hf _ =>
      rcases ih hf with hb | ⟨k, hk⟩
      · exact .inl (by simpa [headOf] using hb)
      · exact .inr ⟨k, by simpa [headOf] using hk⟩

/-- A related evaluation result whose head is `□` is `□`. -/
theorem val_box_or {fl : WcbvFlags} {s v : LBTerm} (hev : LBEval fl lenv s v)
    (h : headOf v = .box ∨ ∃ k, headOf v = .const k) : v = .box := by
  rcases h with hb | ⟨k, hk⟩
  · exact LBEval.eq_box_of_headOf hev hb
  · exact absurd hk (LBEval.headOf_ne_const hev k)

/-- **The simulation.** If the right side evaluates, every related left side evaluates, to a
related value. Evaluation is in the pipeline's environment `lenv` on both sides (the right side
uses it only for the arities of constructors when the erasure parameters are closed terms), at any
flags with `with_constructor_as_block = false`. -/
theorem errel_sim {fl : WcbvFlags} (hcl : LenvClosed lenv)
    (hfl : fl.with_constructor_as_block = false) {b w : LBTerm} (hev : LBEval fl lenv b w) :
    ∀ a, ErRel lenv a b → ∃ v, LBEval fl lenv a v ∧ ErRel lenv v w := by
  induction hev using LBEval.ind with
  | @box a₁ t₁ t₁' h₁ h₂ ih₁ ih₂ =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
    | app hf hx =>
      obtain ⟨vf, hvf, hrf⟩ := ih₁ _ hf
      obtain ⟨vx, hvx, -⟩ := ih₂ _ hx
      have hb : vf = .box := by
        cases hrf with
        | box => rfl
        | delta => exact absurd rfl (LBEval.headOf_ne_const hvf _)
      subst hb
      exact ⟨.box, .box hvf hvx, .box _⟩
  | @beta f na b₁ a₁ a₁' res h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
    | app hf hx =>
      obtain ⟨vf, hvf, hrf⟩ := ih₁ _ hf
      obtain ⟨vx, hvx, hrx⟩ := ih₂ _ hx
      cases hrf with
      | box => exact ⟨.box, .box hvf hvx, .box _⟩
      | delta => exact absurd rfl (LBEval.headOf_ne_const hvf _)
      | lambda na₀ _ hb₀ =>
        obtain ⟨v, hv, hr⟩ := ih₃ _ (errel_csubst hcl hrx hb₀ 0)
        exact ⟨v, .beta hvf hvx hv, hr⟩
  | @zeta b0 b0' b1 res na h₁ h₂ ih₁ ih₂ =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
    | letIn na₀ _ hb hc =>
      obtain ⟨v₀, hv₀, hr₀⟩ := ih₁ _ hb
      obtain ⟨v, hv, hr⟩ := ih₂ _ (errel_csubst hcl hr₀ hc 0)
      exact ⟨v, .zeta hv₀ hv, hr⟩
  | iota =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
  | iotaBlock =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
  | iotaSing =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
  | @fix f mfix idx argsv a₁ av fn res g h₂ h₃ h₄ h₅ ih₂ ih₃ ih₅ =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
    | app hf hx =>
      obtain ⟨vf, hvf, hrf⟩ := ih₂ _ hf
      obtain ⟨vx, hvx, -⟩ := ih₃ _ hx
      have := val_box_or hvf (errel_inv_fix _ hrf)
      subst this
      exact ⟨.box, .box hvf hvx, .box _⟩
  | fixValue g h₂ h₃ h₄ h₅ ih₂ ih₃ =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
    | app hf hx =>
      obtain ⟨vf, hvf, hrf⟩ := ih₂ _ hf
      obtain ⟨vx, hvx, -⟩ := ih₃ _ hx
      have := val_box_or hvf (errel_inv_fix _ hrf)
      subst this
      exact ⟨.box, .box hvf hvx, .box _⟩
  | fix' g h₂ h₃ h₄ h₅ ih₂ ih₄ ih₅ =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
    | app hf hx =>
      obtain ⟨vf, hvf, hrf⟩ := ih₂ _ hf
      obtain ⟨vx, hvx, -⟩ := ih₄ _ hx
      have := val_box_or hvf (errel_inv_fix [] hrf)
      subst this
      exact ⟨.box, .box hvf hvx, .box _⟩
  | delta =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
  | proj =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
  | projBlock =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
  | projProp =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
  | @construct ind c mdecl idecl cdecl f args a₁ a₁' g hlk h₂ hlen h₄ ih₂ ih₄ =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
    | app hf hx =>
      obtain ⟨vf, hvf, hrf⟩ := ih₂ _ hf
      obtain ⟨vx, hvx, hrx⟩ := ih₄ _ hx
      rcases errel_inv_ctor args hrf (LBEval.headOf_ne_const hvf) with hb | ⟨largs, rfl, hl⟩
      · have := LBEval.eq_box_of_headOf hvf hb
        subst this
        exact ⟨.box, .box hvf hvx, .box _⟩
      · refine ⟨_, .construct g hlk hvf (by rw [forall₂_length hl]; exact hlen) hvx, ?_⟩
        exact .app (errel_mkApps hl (.construct _ _)) hrx
  | constructBlock g => rw [hfl] at g; cases g
  | @appCong f f' a₁ a₁' h₁ hc h₂ ih₁ ih₂ =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
    | app hf hx =>
      obtain ⟨vf, hvf, hrf⟩ := ih₁ _ hf
      obtain ⟨vx, hvx, hrx⟩ := ih₂ _ hx
      rcases errel_head hrf with hb | hk' | ⟨hca, hla, hfa, hfx, hpa, hba⟩
      · have := LBEval.eq_box_of_headOf hvf hb
        subst this
        exact ⟨.box, .box hvf hvx, .box _⟩
      · exact absurd (val_box_or hvf (.inr hk')) (by
          intro e; subst e; obtain ⟨k, hk⟩ := hk'; cases hk)
      · refine ⟨_, .appCong hvf ?_ hvx, .app hrf hrx⟩
        simp only [Bool.or_eq_false_iff] at hc ⊢
        obtain ⟨⟨⟨⟨hl, -⟩, -⟩, hcon⟩, -⟩ := hc
        refine ⟨⟨⟨⟨by rw [hla]; exact hl, ?_⟩, hba⟩, by rw [hca]; exact hcon⟩, hpa⟩
        split <;> assumption
  | prim =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
  | atom hat =>
    refine errel_delta_ind (fun k cb body hl hb ⟨v, hv, hr⟩ => ⟨v, .delta hl hb hv, hr⟩) ?_
    intro a ha hk
    cases ha with
    | box => exact ⟨.box, .atom rfl, .box _⟩
    | delta => exact absurd rfl (hk _)
    | bvar => simp [lbAtom] at hat
    | app => simp [lbAtom] at hat
    | letIn => simp [lbAtom] at hat
    | lambda na₀ na' hb => exact ⟨_, .atom rfl, .lambda na₀ na' hb⟩
    | construct ind c => exact ⟨_, .atom hat, .construct ind c⟩

end NaturalModel.EraseSim
