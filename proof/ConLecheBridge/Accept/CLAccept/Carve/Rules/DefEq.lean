import CLAccept.Carve.Rules.Eta
import MetaleanExt.Compat.Typing.TypeEq
import MetaleanExt.Compat.Metatheory.Conversion
import CLAccept.Carve.MathlibBase

/-!
# The conversion rules (`DefEq`, `DefEqLams`, `DefEqExpand`, `UnitLike`)

One lemma per rule (MetaRocq: the cases of the soundness of `isconv` against the declarative
conversion; Lean4Lean: `isDefEq_sound`). Every lemma is an implication between instances of the
motives. The congruences invert both sides (`Defeq.app_inv`, `lam_inv`, `forallE_ty_inv`) and
compare the inverted types by uniqueness (`Defeq.uniqTy`, `TypeEq.forallE_inj`); the binder
rules move a body between the two domains by context conversion (`Defeq.snocConv`). The proof
disjunct of `ConvOK` is closed at the use sites (`ConvOK.typed`, `ConvOK.ofSort`) and propagated
by the congruences (a function into propositions and its applications are proofs).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Subst Ren Expr Defeq TypeEq IsType CtxWF SubstWF)
open ConLeche.RulesG

variable {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {lps : LvCtx} {env : ConLeche.Env}

/-! ## Leaves -/

/-- **Reflexivity**: two typed translations of one term are definitionally equal (`TrX.peq`,
`PEq.defeq`: equal up to the parameters of projection terms, which typing fixes). -/
theorem defeq_refl (hE : Metalean.EnvWF E) (hPB : ProjB E B) {d : Nat} {a : CExpr} :
    DefEqML E B lps d a a := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  exact .inl ((hx.peq hy).defeq hE hPB hΓ.wf hxA hyA')

/-- Reflexivity on a term without projections (`TrX.det_np`). -/
theorem defeq_refl_np {d : Nat} {a : CExpr} (hnp : NoProj a) : DefEqML E B lps d a a := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  rw [TrX.det_np hnp hy hx]
  exact .inl hxA

theorem defeq_symm (hE : Metalean.EnvWF E) {d : Nat} {a b : CExpr}
    (h : DefEqML E B lps d b a) : DefEqML E B lps d a b := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  rcases h Γ tys hΓ hb ha y x A' A hy hx hyA' hxA with h | ⟨h1, h2⟩
  · exact .inl (Defeq.retype hE hΓ.wf h.symm hxA)
  · exact .inr ⟨h2, h1⟩

theorem defeq_redL (hE : Metalean.EnvWF E) {d : Nat} {a a' b : CExpr}
    (hr : RedML E B lps d a a') (h : DefEqML E B lps d a' b) : DefEqML E B lps d a b := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  obtain ⟨x', hx', ha', hxx'⟩ := hr Γ tys hΓ ha x A hx hxA
  rcases h Γ tys hΓ ha' hb x' y A A' hx' hy hxx'.right hyA' with h | ⟨⟨P, hP, hPp⟩, h2⟩
  · exact .inl (hxx'.trans h)
  · refine .inr ⟨⟨P, ?_, hPp⟩, h2⟩
    exact (Defeq.uniqTy hE hΓ.wf hxx'.right hP).conv hxA

theorem defeq_sort {d : Nat} {u v : CLevel} (h : ConLeche.Level.isEquiv u v = some true) :
    DefEqML E B lps d (.sort u) (.sort v) := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  obtain ⟨l, hl, rfl⟩ := hx.sort_inv
  obtain ⟨m, hm, rfl⟩ := hy.sort_inv
  rw [TrL.eq_of_isEquiv hl hm h] at hxA ⊢
  exact .inl hxA

theorem defeq_fvar {d i : Nat} {ty₁ ty₂ : CExpr} :
    DefEqML E B lps d (.fvar i ty₁) (.fvar i ty₂) := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  cases hx; cases hy
  exact .inl hxA

theorem defeq_const {d : Nat} {n : CName} {us us' : List CLevel}
    (h : ConLeche.Level.isEquivList us us' = some true) :
    DefEqML E B lps d (.const n us) (.const n us') := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  cases hx with
  | const _ hB hls =>
    cases hy with
    | const _ hB' hls' =>
      rw [hB] at hB'; cases hB'
      rw [TrLs.eq_of_isEquivList hls hls' h] at hxA ⊢
      exact .inl hxA

/-- A projection of a proof is a proof: the structure is then a proposition, so its fields are
(`IsStructure.ordinaryLevel_eq_zero_of_eval_zero`). -/
theorem projTerm_isProof (hE : Metalean.EnvWF E) {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (hst : (E.get η).block.IsStructure s c)
    {ls : Fin ι.nlevels → Metalean.Level lps.ℓ} {q ps : Fin ι.nparams → Expr ζ lps.ℓ n}
    {f : Fin (ι.ctors s c).nfields} {m : Expr ζ lps.ℓ n}
    (hq : ∀ p, E[Γ] ⊢ q p ≡ ps p : (E.get η).block.paramType ls q p)
    (hm : E[Γ] ⊢ m : .ind η s ls q hst.indices) (hp : IsProof E lps Γ m) :
    IsProof E lps Γ (hst.projTerm η ls ps f m) := by
  obtain ⟨P, hmP, hP⟩ := hp
  obtain ⟨u, hu⟩ := TypeEq.sort_uniq hE hΓ (Defeq.uniqTy hE hΓ hm hmP)
  have hu0 : u = .zero := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hu.right hP)
  subst hu0
  have hind := hst.indType (fun p => (hq p).left)
  have hlev : (E.get η).block.level{ls} = .zero :=
    TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hind hu.left)
  have hBwf := (hE.entryWF η).block
  have hsub : (E.get η).block.Subsingleton := by
    rcases hst.largeElim with h | h
    · exact h
    · exfalso
      have h1 := h (fun p => (ls p).eval (fun _ => 0))
      have h2 := congrArg (Metalean.Level.eval (fun _ => 0)) hlev
      rw [Metalean.Level.eval_inst] at h2
      simp only [Metalean.Level.eval_one, Metalean.Level.eval_zero, Function.comp_def] at h1 h2
      omega
  have hf0 := hsub.field_zero hlev f
  have hspec := hst.projection_spec hBwf hΓ (fun p => (hq p).left) hm f
  have X1 := hst.projTerm_congr hBwf f hq hm
  refine ⟨_, X1.right, ?_⟩
  have ht := hspec.type
  rw [hf0] at ht
  exact ht

/-- **Projection congruence**: definitionally equal majors give definitionally
equal projection terms (`projTerm_defeq`); proof majors give proofs (`projTerm_isProof`). -/
theorem defeq_proj (hE : Metalean.EnvWF E) (hPB : ProjB E B) {d : Nat} {s : CName} {i : Nat}
    {e₁ e₂ : CExpr} (h : DefEqML E B lps d e₁ e₂) :
    DefEqML E B lps d (.proj s i e₁) (.proj s i e₂) := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  cases hx with
  | @proj _ _ _ _ hd ls₁ ps₁ m₁ hi hB hm₁ =>
  cases hy with
  | @proj _ _ _ _ hd' ls₂ ps₂ m₂ hi' hB' hm₂ =>
  rw [hB] at hB'; cases hB'
  obtain ⟨ι, η, I, st, c, hst⟩ := hd
  have hI : (E.get η).block = I := hPB hB
  subst hI
  obtain ⟨q₁, hq₁, hmq₁⟩ := projTerm_inv hst hxA
  obtain ⟨q₂, hq₂, hmq₂⟩ := projTerm_inv hst hyA'
  rcases h Γ tys hΓ ha hb m₁ m₂ _ _ hm₁ hm₂ hmq₁ hmq₂ with hmm | ⟨hp₁, hp₂⟩
  · exact .inl (projTerm_defeq hE hΓ.wf hst hxA hyA' fun h₁ _ => Defeq.retype hE hΓ.wf hmm h₁)
  · exact .inr ⟨projTerm_isProof hE hΓ.wf hst hq₁ hmq₁ hp₁,
      projTerm_isProof hE hΓ.wf hst hq₂ hmq₂ hp₂⟩

/-! ## Binders -/

theorem defeq_forallE (hE : Metalean.EnvWF E) {d : Nat} {ty₁ body₁ ty₂ body₂ : CExpr}
    (hty : DefEqML E B lps d ty₁ ty₂)
    (hbody : DefEqML E B lps (d + 1) (body₁.instantiate1 (.fvar d ty₂))
      (body₂.instantiate1 (.fvar d ty₂))) :
    DefEqML E B lps d (.forallE ty₁ body₁) (.forallE ty₂ body₂) := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  obtain ⟨A₁, b₁, hA₁, hb₁, rfl⟩ := hx.forallE_inv
  obtain ⟨A₂, b₂, hA₂, hb₂, rfl⟩ := hy.forallE_inv
  obtain ⟨l₁, l₂, hA₁l, hb₁l, hAx⟩ := hxA.forallE_ty_inv
  obtain ⟨m₁, m₂, hA₂m, hb₂m, -⟩ := hyA'.forallE_ty_inv
  have h12 : E[Γ] ⊢ A₁ ≡ A₂ : .sort l₁ :=
    ConvOK.ofSort hE hΓ.wf (hty Γ tys hΓ ha.1 hb.1 A₁ A₂ _ _ hA₁ hA₂ hA₁l hA₂m) hA₁l
  have hΓ' := hΓ.snoc hA₂ hb.1 ⟨m₁, hA₂m⟩
  have hb₁' : E[Γ.snoc A₂] ⊢ b₁ : .sort l₂ := h12.snocConv hb₁l
  have hbb : E[Γ.snoc A₂] ⊢ b₁ ≡ b₂ : .sort l₂ :=
    ConvOK.ofSort hE hΓ'.wf
      (hbody _ _ hΓ' (FvTys.open1 ((ha.2.congr fun _ h => rfl))) hb.2.open1 b₁ b₂ _ _
        (hb₁.open1 ty₂) (hb₂.open1 ty₂) hb₁' hb₂m) hb₁'
  have hbb₁ : E[Γ.snoc A₁] ⊢ b₁ ≡ b₂ : .sort l₂ := h12.symm.snocConv hbb
  exact .inl (hAx.symm.conv (Defeq.forallEDF h12 hbb₁ hbb))

theorem defeq_lams {d : Nat} {a b : CExpr} (h : DefEqLamsML E B lps d a b) :
    DefEqML E B lps d a b := h

/-- The type of a λ, by inversion. -/
theorem lam_parts {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {A₁ : Expr ζ lps.ℓ n} {b₁ : Expr ζ lps.ℓ (n + 1)} {T : Expr ζ lps.ℓ n}
    (h : E[Γ] ⊢ .lam A₁ b₁ : T) :
    ∃ (l : Metalean.Level lps.ℓ) (s : Expr ζ lps.ℓ (n + 1)),
      E[Γ] ⊢ A₁ : .sort l ∧ E[Γ.snoc A₁] ⊢ b₁ : s ∧ E[Γ] ⊢ T ≡ .forallE A₁ s typ := by
  obtain ⟨s, -, hbs, hT⟩ := h.lam_inv
  obtain ⟨k, hk⟩ := hT.right
  obtain ⟨l, -, hA, -, -⟩ := hk.forallE_ty_inv
  exact ⟨l, s, hA, hbs, hT⟩

theorem defeqLams_refl (hE : Metalean.EnvWF E) (hPB : ProjB E B) {d : Nat} {a : CExpr} :
    DefEqLamsML E B lps d a a := defeq_refl hE hPB

theorem defeqLams_inner (hE : Metalean.EnvWF E) {d : Nat} {ty₁ body₁ ty₂ body₂ t₁ t₂ : CExpr}
    (hty : DefEqML E B lps d ty₁ ty₂)
    (hbody : DefEqML E B lps (d + 1) (body₁.instantiate1 (.fvar d ty₂))
      (body₂.instantiate1 (.fvar d ty₂)))
    (ht₁ : InferML E B lps .full (d + 1) (body₁.instantiate1 (.fvar d ty₂)) t₁)
    (ht₂ : InferML E B lps .full (d + 1) (body₂.instantiate1 (.fvar d ty₂)) t₂)
    (ht : DefEqML E B lps (d + 1) t₁ t₂) :
    DefEqLamsML E B lps d (.lam ty₁ body₁) (.lam ty₂ body₂) := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  cases hx with
  | @lam _ _ _ A₁ b₁ hA₁ hb₁ =>
  cases hy with
  | @lam _ _ _ A₂ b₂ hA₂ hb₂ =>
  obtain ⟨l₁, s₁, hA₁l, hb₁s, hAx⟩ := lam_parts hΓ.wf hxA
  obtain ⟨m₁, s₂, hA₂m, hb₂s, -⟩ := lam_parts hΓ.wf hyA'
  have h12 : E[Γ] ⊢ A₁ ≡ A₂ : .sort l₁ :=
    ConvOK.ofSort hE hΓ.wf (hty Γ tys hΓ ha.1 hb.1 A₁ A₂ _ _ hA₁ hA₂ hA₁l hA₂m) hA₁l
  have hΓ' := hΓ.snoc hA₂ hb.1 ⟨m₁, hA₂m⟩
  have hfa : FvTys (extendTys tys d ty₂) (d + 1) (body₁.instantiate1 (.fvar d ty₂)) :=
    FvTys.open1 ha.2
  have hfb : FvTys (extendTys tys d ty₂) (d + 1) (body₂.instantiate1 (.fvar d ty₂)) :=
    FvTys.open1 hb.2
  obtain ⟨t₁', ht₁', ht₁fv, hbt₁⟩ := ht₁ _ _ hΓ' hfa b₁ (hb₁.open1 ty₂) (fun h => nomatch h)
    (fun _ => .typed (h12.snocConv hb₁s))
  obtain ⟨t₂', ht₂', ht₂fv, hbt₂⟩ := ht₂ _ _ hΓ' hfb b₂ (hb₂.open1 ty₂) (fun h => nomatch h)
    (fun _ => .typed hb₂s)
  obtain ⟨k₁, hk₁⟩ := hbt₁.regular
  obtain ⟨k₂, hk₂⟩ := hbt₂.regular
  have htt : E[Γ.snoc A₂] ⊢ t₁' ≡ t₂' : .sort k₁ :=
    ConvOK.ofSort hE hΓ'.wf (ht _ _ hΓ' ht₁fv ht₂fv t₁' t₂' _ _ ht₁' ht₂' hk₁ hk₂) hk₁
  have hb₂t₁ : E[Γ.snoc A₂] ⊢ b₂ : t₁' := .defeqDF htt.symm hbt₂
  have hbb : E[Γ.snoc A₂] ⊢ b₁ ≡ b₂ : t₁' :=
    ConvOK.typed hE hΓ'.wf (hbody _ _ hΓ' hfa hfb b₁ b₂ _ _ (hb₁.open1 ty₂) (hb₂.open1 ty₂)
      hbt₁ hbt₂) hbt₁ hb₂t₁
  have hk₁' : E[Γ.snoc A₁] ⊢ t₁' : .sort k₁ := h12.symm.snocConv hk₁
  have hbb₁ : E[Γ.snoc A₁] ⊢ b₁ ≡ b₂ : t₁' := h12.symm.snocConv hbb
  exact .inl (Defeq.retype hE hΓ.wf (Defeq.lamDF h12 hk₁' hk₁ hbb₁ hbb) hxA)

theorem defeqLams_outer (hE : Metalean.EnvWF E) {d : Nat} {ty₁ body₁ ty₂ body₂ : CExpr}
    (hty : DefEqML E B lps d ty₁ ty₂)
    (hbody : DefEqLamsML E B lps (d + 1) (body₁.instantiate1 (.fvar d ty₂))
      (body₂.instantiate1 (.fvar d ty₂))) :
    DefEqLamsML E B lps d (.lam ty₁ body₁) (.lam ty₂ body₂) := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  cases hx with
  | @lam _ _ _ A₁ b₁ hA₁ hb₁ =>
  cases hy with
  | @lam _ _ _ A₂ b₂ hA₂ hb₂ =>
  obtain ⟨l₁, s₁, hA₁l, hbs₁, hAx⟩ := lam_parts hΓ.wf hxA
  obtain ⟨m₁, s₂, hA₂m, hbs₂, hAy⟩ := lam_parts hΓ.wf hyA'
  have h12 : E[Γ] ⊢ A₁ ≡ A₂ : .sort l₁ :=
    ConvOK.ofSort hE hΓ.wf (hty Γ tys hΓ ha.1 hb.1 A₁ A₂ _ _ hA₁ hA₂ hA₁l hA₂m) hA₁l
  have hΓ' := hΓ.snoc hA₂ hb.1 ⟨m₁, hA₂m⟩
  have hbs₁' : E[Γ.snoc A₂] ⊢ b₁ : s₁ := h12.snocConv hbs₁
  rcases hbody _ _ hΓ' (FvTys.open1 ha.2) (FvTys.open1 hb.2) b₁ b₂ _ _ (hb₁.open1 ty₂)
      (hb₂.open1 ty₂) hbs₁' hbs₂ with hbb | ⟨hp₁, hp₂⟩
  · obtain ⟨k, hk⟩ := hbs₁'.regular
    have hk₁ : E[Γ.snoc A₁] ⊢ s₁ : .sort k := h12.symm.snocConv hk
    exact .inl (Defeq.retype hE hΓ.wf
      (Defeq.lamDF h12 hk₁ hk (h12.symm.snocConv hbb) hbb) hxA)
  · -- both bodies are proofs, so both λs are
    have hs₁ : E[Γ.snoc A₂] ⊢ s₁ : .prop := hp₁.of_type hE hΓ'.wf hbs₁'
    have hs₂ : E[Γ.snoc A₂] ⊢ s₂ : .prop := hp₂.of_type hE hΓ'.wf hbs₂
    have hs₁' : E[Γ.snoc A₁] ⊢ s₁ : .prop := h12.symm.snocConv hs₁
    refine .inr ⟨isProof_of_pi (hAx.conv hxA) hs₁', isProof_of_pi (hAy.conv hyA') hs₂⟩

/-! ## Application -/

theorem defeq_app (hE : Metalean.EnvWF E) {d : Nat} {f₁ a₁ f₂ a₂ : CExpr}
    (hf : DefEqML E B lps d f₁ f₂) (ha : DefEqML E B lps d a₁ a₂) :
    DefEqML E B lps d (.app f₁ a₁) (.app f₂ a₂) := by
  intro Γ tys hΓ hfa hfb x y A A' hx hy hxA hyA'
  cases hx with
  | @app _ _ _ F₁ X₁ hF₁ hX₁ =>
  cases hy with
  | @app _ _ _ F₂ X₂ hF₂ hX₂ =>
  obtain ⟨t₁, t₁', hF₁t, hX₁t, hAt⟩ := hxA.app_inv
  obtain ⟨t₂, t₂', hF₂t, hX₂t, hAt'⟩ := hyA'.app_inv
  rcases hf Γ tys hΓ hfa.1 hfb.1 F₁ F₂ _ _ hF₁ hF₂ hF₁t hF₂t with hFF | ⟨hp₁, hp₂⟩
  · have hPi := Defeq.uniqTy hE hΓ.wf hFF.right hF₂t
    obtain ⟨h12, -, -⟩ := TypeEq.forallE_inj hE hΓ.wf hPi
    have hX₂t₁ : E[Γ] ⊢ X₂ : t₁ := h12.symm.conv hX₂t
    have hXX : E[Γ] ⊢ X₁ ≡ X₂ : t₁ :=
      ConvOK.typed hE hΓ.wf (ha Γ tys hΓ hfa.2 hfb.2 X₁ X₂ _ _ hX₁ hX₂ hX₁t hX₂t) hX₁t hX₂t₁
    obtain ⟨k, hk⟩ := hF₁t.regular
    obtain ⟨l₁, l₂, ht₁l, ht₁'l, -⟩ := hk.forallE_ty_inv
    have hres := ht₁'l.inst_congr hXX
    simp only [Expr.inst] at hres
    exact .inl (hAt.symm.conv (Defeq.appDF ht₁l ht₁'l hFF hXX hres))
  · -- both functions are proofs: so are both applications
    have hc₁ := pi_prop_cod hE hΓ.wf (hp₁.of_type hE hΓ.wf hF₁t)
    have hc₂ := pi_prop_cod hE hΓ.wf (hp₂.of_type hE hΓ.wf hF₂t)
    have hr₁ : E[Γ] ⊢ t₁'.inst X₁ : .prop := by
      have := hc₁.substitution (SubstWF.inst hΓ.wf hX₁t); simpa [Expr.inst] using this
    have hr₂ : E[Γ] ⊢ t₂'.inst X₂ : .prop := by
      have := hc₂.substitution (SubstWF.inst hΓ.wf hX₂t); simpa [Expr.inst] using this
    exact .inr ⟨⟨_, hAt.conv hxA, hr₁⟩, ⟨_, hAt'.conv hyA', hr₂⟩⟩

/-! ## η -/

theorem defeq_eta (hE : Metalean.EnvWF E) {d : Nat} {ty₁ body₁ b tb ty₂ Bc t₁ : CExpr}
    (htb : InferML E B lps .io d b tb) (hwtb : RedML E B lps d tb (.forallE ty₂ Bc))
    (hty : DefEqML E B lps d ty₂ ty₁)
    (hbody : DefEqML E B lps (d + 1) (body₁.instantiate1 (.fvar d ty₁))
      (.app b (.fvar d ty₁)))
    (ht₁ : InferML E B lps .full (d + 1) (body₁.instantiate1 (.fvar d ty₁)) t₁)
    (htB : DefEqML E B lps (d + 1) t₁ (Bc.instantiate1 (.fvar d ty₁))) :
    DefEqML E B lps d (.lam ty₁ body₁) b := by
  intro Γ tys hΓ ha hb x Y A A' hx hY hxA hYA'
  cases hx with
  | @lam _ _ _ A₁ b₁ hA₁ hb₁ =>
  obtain ⟨l₁, s₁, hA₁l, hb₁s, hAx⟩ := lam_parts hΓ.wf hxA
  -- the type of `b`, reduced to a Π type
  obtain ⟨tb', htb', htbfv, hYtb⟩ := htb Γ tys hΓ hb Y hY (fun _ => ⟨A', hYA'⟩) (fun h => nomatch h)
  obtain ⟨k, hk⟩ := hYtb.regular
  obtain ⟨w, hw, hwfv, htbw⟩ := hwtb Γ tys hΓ htbfv tb' (.sort k) htb' hk
  obtain ⟨D', Bd', hD', hBd', rfl⟩ := hw.forallE_inv
  have hYPi : E[Γ] ⊢ Y : .forallE D' Bd' := .defeqDF htbw hYtb
  obtain ⟨m₁, m₂, hD'm, hBd'm, -⟩ := htbw.right.forallE_ty_inv
  have hDA : E[Γ] ⊢ D' ≡ A₁ : .sort m₁ :=
    ConvOK.ofSort hE hΓ.wf (hty Γ tys hΓ hwfv.1 ha.1 D' A₁ _ _ hD' hA₁ hD'm hA₁l) hD'm
  -- the body side, in the context extended by `A₁`
  have hΓ' := hΓ.snoc hA₁ ha.1 ⟨l₁, hA₁l⟩
  have hYPi' : E[Γ] ⊢ Y : .forallE A₁ Bd' :=
    (TypeEq.forallE_dom_congr hE hΓ.wf (TypeEq.ofDefEq hDA) ⟨m₂, hBd'm⟩).conv hYPi
  have hBdA : E[Γ.snoc A₁] ⊢ Bd' : .sort m₂ := hDA.snocConv hBd'm
  have happ : E[Γ.snoc A₁] ⊢ .app Y.wk (.var (Fin.last d)) : Bd' := Defeq.app_wk_var hΓ.wf hYPi'
  have hfa : FvTys (extendTys tys d ty₁) (d + 1) (body₁.instantiate1 (.fvar d ty₁)) :=
    FvTys.open1 ha.2
  obtain ⟨t₁', ht₁', ht₁fv, hbt₁⟩ := ht₁ _ _ hΓ' hfa b₁ (hb₁.open1 ty₁) (fun h => nomatch h)
    (fun _ => .typed hb₁s)
  obtain ⟨k₁, hk₁⟩ := hbt₁.regular
  have htB' : E[Γ.snoc A₁] ⊢ t₁' ≡ Bd' : .sort k₁ :=
    ConvOK.ofSort hE hΓ'.wf (htB _ _ hΓ' ht₁fv (FvTys.open1 hwfv.2) t₁' Bd' _ _ ht₁'
      (hBd'.open1 ty₁) hk₁ hBdA) hk₁
  have hb₁B : E[Γ.snoc A₁] ⊢ b₁ : Bd' := .defeqDF htB' hbt₁
  have hYw : TrX B lps (d + 1) (d + 1) (.app b (.fvar d ty₁)) (.app Y.wk (.var (Fin.last d))) :=
    .app hY.wk (.fvar (Nat.lt_succ_self d) (Nat.le_refl _))
  have hbodyeq : E[Γ.snoc A₁] ⊢ b₁ ≡ .app Y.wk (.var (Fin.last d)) : Bd' :=
    ConvOK.typed hE hΓ'.wf (hbody _ _ hΓ' hfa
      ⟨(hb.congr fun _ h => extendTys_lt h).mono (Nat.le_succ d),
        Nat.lt_succ_self d, by simp [extendTys]⟩
      b₁ _ _ _ (hb₁.open1 ty₁) hYw hb₁B happ) hb₁B happ
  -- `λ A₁. b₁ ≡ λ A₁. Y.wk #d ≡ Y`
  have hl : E[Γ] ⊢ .lam A₁ b₁ ≡ .lam A₁ (.app Y.wk (.var (Fin.last d))) : .forallE A₁ Bd' :=
    Defeq.lamDF hA₁l hBdA hBdA hbodyeq hbodyeq
  have hA₁w : E[Γ.snoc A₁] ⊢ A₁.wk : .sort l₁ := hA₁l.wk A₁
  have hYw' : E[Γ.snoc A₁] ⊢ Y.wk : .forallE A₁.wk (Bd'.wkFrom d) := by
    have := hYPi'.wk A₁; simpa [Expr.wk] using this
  have he : E[Γ] ⊢ .lam A₁ (.app Y.wk (.var (Fin.last d))) ≡ Y : .forallE A₁ Bd' :=
    Defeq.eta hA₁l hBdA hA₁w hYw' hYPi'
  exact .inl (Defeq.retype hE hΓ.wf (hl.trans he) hxA)

/-! ## Proof irrelevance -/

/-- A term whose io type reduces to `Sort 0` is a proof. -/
theorem isProof_of_io {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    (hΓ : CtxOK E B lps Γ tys) {a ta tta : CExpr} {u : CLevel}
    (hta : InferML E B lps .io d a ta) (htta : InferML E B lps .io d ta tta)
    (hu : RedML E B lps d tta (.sort u)) (hu0 : ConLeche.Level.isEquiv u .zero = some true)
    (hfv : FvTys tys d a) {x A : Expr ζ lps.ℓ d} (hx : TrX B lps d d a x)
    (hxA : E[Γ] ⊢ x : A) : IsProof E lps Γ x := by
  obtain ⟨ta', hta', htafv, hxta⟩ := hta Γ tys hΓ hfv x hx (fun _ => ⟨A, hxA⟩) (fun h => nomatch h)
  obtain ⟨k, hk⟩ := hxta.regular
  obtain ⟨tta', htta', httafv, htatta⟩ := htta Γ tys hΓ htafv ta' hta' (fun _ => ⟨_, hk⟩)
      (fun h => nomatch h)
  obtain ⟨l, hl, hsort⟩ := typed_sort_of_red hΓ hu httafv htta' htatta
  rw [TrL.eq_zero_of_isEquiv hl hu0] at hsort
  exact ⟨ta', hxta, hsort⟩

theorem defeq_proofIrrel {d : Nat} {a ta tta b tb ttb : CExpr} {u v : CLevel}
    (hta : InferML E B lps .io d a ta) (htta : InferML E B lps .io d ta tta)
    (hu : RedML E B lps d tta (.sort u)) (hu0 : ConLeche.Level.isEquiv u .zero = some true)
    (htb : InferML E B lps .io d b tb) (httb : InferML E B lps .io d tb ttb)
    (hv : RedML E B lps d ttb (.sort v)) (hv0 : ConLeche.Level.isEquiv v .zero = some true) :
    DefEqML E B lps d a b := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  exact .inr ⟨isProof_of_io hΓ hta htta hu hu0 ha hx hxA,
    isProof_of_io hΓ htb httb hv hv0 hb hy hyA'⟩

/-! ## Unit-likeness and η-expansion -/

theorem defeq_unitLike (hE : Metalean.EnvWF E) {d : Nat} {a ta wta b tb wtb : CExpr}
    (hta : InferML E B lps .io d a ta) (hwta : RedML E B lps d ta wta)
    (hu : UnitLikeML E B lps d wta)
    (htb : InferML E B lps .io d b tb) (hwtb : RedML E B lps d tb wtb)
    (hd : DefEqML E B lps d wta wtb) :
    DefEqML E B lps d a b := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  obtain ⟨ta', hta', htafv, hxta⟩ := hta Γ tys hΓ ha x hx (fun _ => ⟨A, hxA⟩) (fun h => nomatch h)
  obtain ⟨k, hk⟩ := hxta.regular
  obtain ⟨wa, hwa, hwafv, htawa⟩ := hwta Γ tys hΓ htafv ta' (.sort k) hta' hk
  obtain ⟨tb', htb', htbfv, hytb⟩ := htb Γ tys hΓ hb y hy (fun _ => ⟨A', hyA'⟩) (fun h => nomatch h)
  obtain ⟨k', hk'⟩ := hytb.regular
  obtain ⟨wb, hwb, hwbfv, htbwb⟩ := hwtb Γ tys hΓ htbfv tb' (.sort k') htb' hk'
  have hww : E[Γ] ⊢ wa ≡ wb : .sort k :=
    ConvOK.ofSort hE hΓ.wf (hd Γ tys hΓ hwafv hwbfv wa wb _ _ hwa hwb htawa.right htbwb.right)
      htawa.right
  have hxw : E[Γ] ⊢ x : wa := .defeqDF htawa hxta
  have hyw : E[Γ] ⊢ y : wa := .defeqDF hww.symm (.defeqDF htbwb hytb)
  have hux := hu Γ tys hΓ hwafv wa hwa ⟨k, htawa.right⟩ Γ Subst.id hΓ.wf (SubstWF.id hΓ.wf) x y
    (by rwa [Expr.subst_id]) (by rwa [Expr.subst_id])
  rw [Expr.subst_id] at hux
  exact .inl (Defeq.retype hE hΓ.wf hux hxA)

theorem defeq_etaExpand (hE : Metalean.EnvWF E) {d : Nat} {a ta b tb : CExpr}
    (hta : InferML E B lps .io d a ta) (htb : InferML E B lps .io d b tb)
    (hd : DefEqML E B lps d tb ta) (hex : DefEqExpandML E B lps d a b ta) :
    DefEqML E B lps d a b := by
  intro Γ tys hΓ ha hb x y A A' hx hy hxA hyA'
  obtain ⟨ta', hta', htafv, hxta⟩ := hta Γ tys hΓ ha x hx (fun _ => ⟨A, hxA⟩) (fun h => nomatch h)
  obtain ⟨tb', htb', htbfv, hytb⟩ := htb Γ tys hΓ hb y hy (fun _ => ⟨A', hyA'⟩) (fun h => nomatch h)
  obtain ⟨k, hk⟩ := hytb.regular
  obtain ⟨k', hk'⟩ := hxta.regular
  have hba : E[Γ] ⊢ tb' ≡ ta' : .sort k :=
    ConvOK.ofSort hE hΓ.wf (hd Γ tys hΓ htbfv htafv tb' ta' _ _ htb' hta' hk hk') hk
  have hyta : E[Γ] ⊢ y : ta' := .defeqDF hba hytb
  rcases hex Γ tys hΓ ha hb htafv x y ta' hx hy hta' hxta hyta with h | h
  · exact .inl (Defeq.retype hE hΓ.wf h hxA)
  · exact .inr h

theorem defEqExpand_done {d : Nat} {a b T : CExpr} (h : DefEqML E B lps d a b) :
    DefEqExpandML E B lps d a b T := by
  intro Γ tys hΓ ha hb hT x y T' hx hy hT' hxT hyT
  exact h Γ tys hΓ ha hb x y T' T' hx hy hxT hyT

theorem defEqExpand_step (hE : Metalean.EnvWF E) {d : Nat} {a b dom body : CExpr}
    (h : DefEqExpandML E B lps (d + 1) (.app a (.fvar d dom)) (.app b (.fvar d dom))
      (body.instantiate1 (.fvar d dom))) :
    DefEqExpandML E B lps d a b (.forallE dom body) := by
  intro Γ tys hΓ ha hb hT x y T' hx hy hT' hxT hyT
  obtain ⟨D', Bd', hD', hBd', rfl⟩ := hT'.forallE_inv
  obtain ⟨k, hk⟩ := hxT.regular
  obtain ⟨l₁, l₂, hD'l, hBd'l, -⟩ := hk.forallE_ty_inv
  have hΓ' := hΓ.snoc hD' hT.1 ⟨l₁, hD'l⟩
  have hxa := Defeq.app_wk_var hΓ.wf hxT
  have hya := Defeq.app_wk_var hΓ.wf hyT
  have hfv : ∀ {e : CExpr}, FvTys tys d e →
      FvTys (extendTys tys d dom) (d + 1) (.app e (.fvar d dom)) := fun he =>
    ⟨(he.congr fun _ h => extendTys_lt h).mono (Nat.le_succ d),
      Nat.lt_succ_self d, by simp [extendTys]⟩
  have hv : TrX B lps (d + 1) (d + 1) (.fvar d dom) (.var (Fin.last d)) :=
    .fvar (Nat.lt_succ_self d) (Nat.le_refl _)
  rcases h _ _ hΓ' (hfv ha) (hfv hb) (FvTys.open1 hT.2) _ _ Bd' (.app hx.wk hv) (.app hy.wk hv)
      (hBd'.open1 dom) hxa hya with h | ⟨hp, -⟩
  · exact .inl (Defeq.eta_ext hxT hyT h)
  · have hc : E[Γ.snoc D'] ⊢ Bd' : .prop := hp.of_type hE hΓ'.wf hxa
    exact .inr ⟨isProof_of_pi hxT hc, isProof_of_pi hyT hc⟩

theorem unitLike_pi {d : Nat} {T dom body : CExpr} (hr : RedML E B lps d T (.forallE dom body))
    (h : UnitLikeML E B lps (d + 1) (body.instantiate1 (.fvar d dom))) :
    UnitLikeML E B lps d T := by
  intro Γ tys hΓ hT T' hT' hTty m Δ σ hΔ hσ x y hx hy
  obtain ⟨k, hk⟩ := hTty
  obtain ⟨w, hw, hwfv, hTw⟩ := hr Γ tys hΓ hT T' (.sort k) hT' hk
  obtain ⟨D', Bd', hD', hBd', rfl⟩ := hw.forallE_inv
  have hTwσ := hTw.substitution hσ
  simp only [Expr.subst] at hTwσ
  have hxP : E[Δ] ⊢ x : .forallE (D'.subst σ) (Bd'.subst σ.lift) := .defeqDF hTwσ hx
  have hyP : E[Δ] ⊢ y : .forallE (D'.subst σ) (Bd'.subst σ.lift) := .defeqDF hTwσ hy
  obtain ⟨l₁, l₂, hD'l, hBd'l, -⟩ := hTw.right.forallE_ty_inv
  have hΓ' := hΓ.snoc hD' hwfv.1 ⟨l₁, hD'l⟩
  have hσ' := SubstWF.lift ⟨l₁, hD'l⟩ hσ
  have hD'σ := hD'l.substitution hσ
  have hΔ' : E[Δ.snoc (D'.subst σ)] ⊢ ok := hΔ.snoc ⟨l₁, by simpa using hD'σ⟩
  have heq := h _ _ hΓ' (FvTys.open1 hwfv.2) Bd' (hBd'.open1 dom) ⟨l₂, hBd'l⟩ _ σ.lift hΔ' hσ'
    _ _ (Defeq.app_wk_var hΔ hxP) (Defeq.app_wk_var hΔ hyP)
  exact .defeqDF hTwσ.symm (Defeq.eta_ext hxP hyP heq)

/-! ## The fields of a unit-like structure -/

theorem unitFields_nil {d : Nat} {tele : CExpr} : UnitFieldsML E B lps d tele 0 :=
  fun _ _ _ _ _ _ _ => trivial

theorem unitFields_prop {d n : Nat} {dom body tt : CExpr} {u : CLevel}
    (hdom : InferML E B lps .io d dom tt) (hred : RedML E B lps d tt (.sort u))
    (h0 : ConLeche.Level.isEquiv u .zero = some true)
    (hrest : UnitFieldsML E B lps (d + 1) (body.instantiate1 (.fvar d dom)) n) :
    UnitFieldsML E B lps d (.forallE dom body) (n + 1) := by
  intro Γ tys hΓ hfv tele' htr htyp
  obtain ⟨D', Bd', hD', hBd', rfl⟩ := htr.forallE_inv
  obtain ⟨k, hk⟩ := htyp
  obtain ⟨l₁, l₂, hDl, hBdl, -⟩ := hk.forallE_ty_inv
  obtain ⟨tt', htt', hfvtt, hDtt⟩ := hdom Γ tys hΓ hfv.1 D' hD' (fun _ => ⟨_, hDl⟩)
    (fun h => nomatch h)
  obtain ⟨l, hl, hDs⟩ := typed_sort_of_red hΓ hred hfvtt htt' hDtt
  rw [TrL.eq_zero_of_isEquiv hl h0] at hDs
  have hΓ' := hΓ.snoc hD' hfv.1 ⟨l₁, hDl⟩
  exact ⟨D', Bd', rfl, .inl hDs,
    hrest _ _ hΓ' (FvTys.open1 hfv.2) Bd' (hBd'.open1 dom) ⟨l₂, hBdl⟩⟩

theorem unitFields_unit {d n : Nat} {dom body : CExpr}
    (hdom : UnitLikeML E B lps d dom)
    (hrest : UnitFieldsML E B lps (d + 1) (body.instantiate1 (.fvar d dom)) n) :
    UnitFieldsML E B lps d (.forallE dom body) (n + 1) := by
  intro Γ tys hΓ hfv tele' htr htyp
  obtain ⟨D', Bd', hD', hBd', rfl⟩ := htr.forallE_inv
  obtain ⟨k, hk⟩ := htyp
  obtain ⟨l₁, l₂, hDl, hBdl, -⟩ := hk.forallE_ty_inv
  have hΓ' := hΓ.snoc hD' hfv.1 ⟨l₁, hDl⟩
  exact ⟨D', Bd', rfl, .inr fun Δ σ hΔ hσ x y hx hy =>
      hdom Γ tys hΓ hfv.1 D' hD' ⟨l₁, hDl⟩ Δ σ hΔ hσ x y hx hy,
    hrest _ _ hΓ' (FvTys.open1 hfv.2) Bd' (hBd'.open1 dom) ⟨l₂, hBdl⟩⟩

end CLAccept
