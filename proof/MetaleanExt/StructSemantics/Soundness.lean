module

public import MetaleanExt.StructSemantics.Substitution

/-!
# Soundness of the typing judgement in the empty environment

`soundness`: if `E₀[Γ] ⊢ e₁ ≡ e₂ : t`, then for every valuation `ν` of the level parameters and
every valuation `γ` of `Γ`, the values of `e₁` and `e₂` are equal, and the value of `e₁` is a member
of the semantic type that the value of `t` denotes.

Every constructor of the judgement is treated. The rules with a head (constants, inductive types,
quotients, `δ`, `ι`, structure `η`) are vacuous, since `Head .nil _` is empty; this is the
`nomatch` in each such case.

The other rules (variables, sorts, `Π`, `λ`, application, `let`, conversion, proof irrelevance,
`β`, `η`, symmetry, transitivity) are lemmas `sound_*` over an arbitrary well-formed environment.
Each takes the induction hypotheses of its premises and `SubstFacts E M H ν`: weakening,
instantiation and conversion of the last context entry for typed terms. `substFacts_nil` proves
`SubstFacts` for the empty environment from `den_subst`. A generalisation to a non-empty
environment supplies the head rules and `SubstFacts` for it; the rule lemmas are reused.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {M : StructModel.{w}} {H : HeadSem ζ M} {ν : Param ℓ → Nat}

/-! ## Values of types -/

theorem decode_sortVal (l : Level ℓ) :
    M.decode (sortVal M ν l) = ⟨l.eval ν + 1, M.univ (l.eval ν)⟩ := M.decode_tyVal _

theorem mem_sortVal_iff {o : M.Obj} {l : Level ℓ} :
    M.Mem o (M.decode (sortVal M ν l)) ↔ ∃ c, o = M.tyVal ⟨l.eval ν, c⟩ := by
  rw [decode_sortVal]; exact M.mem_univ_iff

theorem decode_of_mem_sortVal {o : M.Obj} {l : Level ℓ} (h : M.Mem o (M.decode (sortVal M ν l))) :
    M.decode o = ⟨l.eval ν, M.decodeAt (l.eval ν) o⟩ := by
  obtain ⟨c, rfl⟩ := mem_sortVal_iff.1 h
  rw [M.decode_tyVal, M.decodeAt_tyVal']

theorem tyVal_mem_sortVal (T : M.Ty) {l : Level ℓ} (h : T.1 = l.eval ν) :
    M.Mem (M.tyVal T) (M.decode (sortVal M ν l)) := by
  obtain ⟨k, c⟩ := T
  dsimp only at h
  subst h
  exact mem_sortVal_iff.2 ⟨c, rfl⟩

/-! ## Context conversion as a substitution -/

theorem substWF_conv {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t₁ t₂ : Expr ζ ℓ n} {l : Level ℓ}
    (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l) (hΓ₂ : E[Γ.snoc t₂] ⊢ ok) :
    E[Γ.snoc t₂] ⊢ Subst.id ⊣ Γ.snoc t₁ := by
  intro v
  cases v using Fin.lastCases with
  | last =>
    change E[Γ.snoc t₂] ⊢ .var (Fin.last n) : ((Γ.snoc t₁).get (Fin.last n)).subst Subst.id
    rw [Ctx.get_last, Expr.subst_id]
    exact .defeqDF (ht.symm.wk t₂) hΓ₂.varLast
  | cast v =>
    have h := hΓ₂.var v.castSucc
    change E[Γ.snoc t₂] ⊢ .var v.castSucc : ((Γ.snoc t₁).get v.castSucc).subst Subst.id
    rw [Γ.get_snoc t₂ v.castSucc (Nat.ne_of_lt v.isLt)] at h
    rw [Expr.subst_id, Γ.get_snoc t₁ v.castSucc (Nat.ne_of_lt v.isLt)]
    exact h

/-! ## The substitution facts used by the rules -/

variable (E M H ν) in
/-- Weakening, instantiation and conversion of the last context entry, for typed terms. -/
structure SubstFacts : Prop where
  wk : ∀ {m : Nat} {Δ : Ctx ζ ℓ 0 m}, E[Δ] ⊢ ok → ∀ {s : Expr ζ ℓ m}, E[Δ] ⊢ s typ →
    ∀ {u T : Expr ζ ℓ m}, E[Δ] ⊢ u : T → ∀ (δ : Fin m → M.Obj) (x : M.Obj),
      den E M H ν (Δ.snoc s) u.wk (Fin.snoc (α := fun _ => M.Obj) δ x) = den E M H ν Δ u δ
  inst : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ {t v : Expr ζ ℓ n}
    {e' t' : Expr ζ ℓ (n + 1)}, E[Γ.snoc t] ⊢ e' : t' → E[Γ] ⊢ v : t → ∀ γ : Fin n → M.Obj,
      den E M H ν Γ (e'.inst v) γ =
        den E M H ν (Γ.snoc t) e' (Fin.snoc (α := fun _ => M.Obj) γ (den E M H ν Γ v γ))
  conv : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ {t₁ t₂ : Expr ζ ℓ n} {l : Level ℓ},
    E[Γ] ⊢ t₁ ≡ t₂ : .sort l → ∀ {e T : Expr ζ ℓ (n + 1)}, E[Γ.snoc t₁] ⊢ e : T →
      ∀ δ : Fin (n + 1) → M.Obj, den E M H ν (Γ.snoc t₂) e δ = den E M H ν (Γ.snoc t₁) e δ

/-- The value of a typed term does not change under conversion of the last type. -/
theorem den_conv (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t₁ t₂ : Expr ζ ℓ n}
    {l : Level ℓ} (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l) {e T : Expr ζ ℓ (n + 1)}
    (he : E[Γ.snoc t₁] ⊢ e : T) (δ : Fin (n + 1) → M.Obj) :
    den E M H ν (Γ.snoc t₂) e δ = den E M H ν (Γ.snoc t₁) e δ := by
  have hΓ₁ : E[Γ.snoc t₁] ⊢ ok := hΓ.snoc ⟨l, ht.left⟩
  have hΓ₂ : E[Γ.snoc t₂] ⊢ ok := hΓ.snoc ⟨l, ht.right⟩
  have h := den_subst (M := M) (H := H) (ν := ν) hE hΓ₁ hΓ₂ (substWF_conv ht hΓ₂) he δ
  rw [Expr.subst_id] at h
  rw [h]
  congr 1
  funext v
  simp [Subst.id]

/-- The substitution facts hold in every well-formed environment. -/
theorem substFacts (hE : EnvWF E) : SubstFacts E M H ν where
  wk hΔ _ hs _ _ hu δ x := den_wk hE hΔ hs hu δ x
  inst hΓ _ _ _ _ he' hv γ := den_inst hE hΓ he' hv γ
  conv hΓ _ _ _ ht _ _ he δ := den_conv hE hΓ ht he δ

/-- The substitution facts hold in the empty environment. -/
theorem substFacts_nil {M : StructModel.{w}} {H : HeadSem .nil M} {ν : Param ℓ → Nat} :
    SubstFacts E₀ M H ν :=
  substFacts envWF_nil

/-! ## Valuations of contexts -/

theorem ctxVal_init {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n} {γ : Fin n → M.Obj}
    {x : M.Obj} :
    CtxVal E M H ν (Γ.snoc t) (Fin.snoc (α := fun _ => M.Obj) γ x) ↔
      CtxVal E M H ν Γ γ ∧ M.Mem x (M.decode (den E M H ν Γ t γ)) := by
  simp [CtxVal]

theorem ctxVal_get (F : SubstFacts E M H ν) : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok →
    ∀ {γ : Fin n → M.Obj}, CtxVal E M H ν Γ γ → ∀ v, M.Mem (γ v) (M.decode (den E M H ν Γ (Γ.get v) γ))
  | 0, _, _, _, _, v => Fin.elim0 v
  | n + 1, .snoc Γ t, hΓ, γ, hγ, v => by
    have hΓ' := hΓ.init
    obtain ⟨u, ht⟩ : E[Γ] ⊢ t typ := by cases hΓ with | snoc _ h => exact h
    rw [← Fin.snoc_init_self γ] at hγ ⊢
    obtain ⟨hγ', hx⟩ := ctxVal_init.1 hγ
    cases v using Fin.lastCases with
    | last =>
      rw [Ctx.get_last, F.wk hΓ' ⟨u, ht⟩ ht, Fin.snoc_last]
      exact hx
    | cast v =>
      obtain ⟨u', hv⟩ := CtxWF.get v hΓ'
      rw [Γ.get_snoc t v.castSucc (Nat.ne_of_lt v.isLt)]
      simp only [Fin.castLT_castSucc]
      rw [F.wk hΓ' ⟨u, ht⟩ hv, Fin.snoc_castSucc]
      exact ctxVal_get F hΓ' hγ' v

theorem ctxVal_snoc {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n} {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν Γ γ) (x : M.Elt (M.decode (den E M H ν Γ t γ))) :
    CtxVal E M H ν (Γ.snoc t)
      (Fin.snoc (α := fun _ => M.Obj) γ (M.enc (M.decode (den E M H ν Γ t γ)) x)) :=
  ctxVal_init.2 ⟨hγ, x, rfl⟩

/-! ## Binders at their levels -/

theorem den_lam_eq (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n}
    {e' t' : Expr ζ ℓ (n + 1)} {l : Level ℓ} (hΓt : E[Γ.snoc t] ⊢ ok)
    (he' : E[Γ.snoc t] ⊢ e' : t') (ht' : E[Γ.snoc t] ⊢ t' : .sort l) (γ : Fin n → M.Obj) :
    den E M H ν Γ (.lam t e') γ =
      M.lam (M.decode (den E M H ν Γ t γ)) (l.eval ν)
        fun x => den E M H ν (Γ.snoc t) e' (Fin.snoc (α := fun _ => M.Obj) γ x) := by
  rw [den_lam, bodyLevel_eq hE hΓt he' ht']

theorem den_forallE_eq (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n}
    {t' : Expr ζ ℓ (n + 1)} {l : Level ℓ} (hΓt : E[Γ.snoc t] ⊢ ok)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l) (γ : Fin n → M.Obj) :
    den E M H ν Γ (.forallE t t') γ =
      M.tyVal (M.piTy (M.decode (den E M H ν Γ t γ)) (l.eval ν) fun x =>
        M.decodeAt _ (den E M H ν (Γ.snoc t) t'
          (Fin.snoc (α := fun _ => M.Obj) γ (M.enc (M.decode (den E M H ν Γ t γ)) x)))) := by
  rw [den_forallE, tyLevel_eq hE hΓt ht']

/-! ## The rules -/

variable (E M H ν) in
/-- The conclusion of soundness for one judgement. -/
def Sound {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e₁ e₂ t : Expr ζ ℓ n) : Prop :=
  ∀ γ, CtxVal E M H ν Γ γ →
    den E M H ν Γ e₁ γ = den E M H ν Γ e₂ γ ∧ M.Mem (den E M H ν Γ e₁ γ) (M.decode (den E M H ν Γ t γ))

theorem body_mem {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n}
    {e₁ e₂ t' : Expr ζ ℓ (n + 1)} {l : Level ℓ} {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν Γ γ) (iht' : Sound E M H ν (Γ.snoc t) t' t' (.sort l))
    (ihe : Sound E M H ν (Γ.snoc t) e₁ e₂ t') (x : M.Elt (M.decode (den E M H ν Γ t γ))) :
    M.Mem (den E M H ν (Γ.snoc t) e₁
        (Fin.snoc (α := fun _ => M.Obj) γ (M.enc (M.decode (den E M H ν Γ t γ)) x)))
      ⟨l.eval ν, M.decodeAt _ (den E M H ν (Γ.snoc t) t'
        (Fin.snoc (α := fun _ => M.Obj) γ (M.enc (M.decode (den E M H ν Γ t γ)) x)))⟩ := by
  have hv := ctxVal_snoc hγ x
  have h1 := (ihe _ hv).2
  have h2 := (iht' _ hv).2
  rw [den_sort] at h2
  rwa [decode_of_mem_sortVal h2] at h1

section rules

variable {n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem sound_var (F : SubstFacts E M H ν) (hΓ : E[Γ] ⊢ ok) (v : Var n) :
    Sound E M H ν Γ (.var v) (.var v) (Γ.get v) :=
  fun γ hγ => ⟨rfl, by rw [den_var]; exact ctxVal_get F hΓ hγ v⟩

theorem sound_symm {e₁ e₂ t : Expr ζ ℓ n} (ih : Sound E M H ν Γ e₁ e₂ t) :
    Sound E M H ν Γ e₂ e₁ t := fun γ hγ => by
  obtain ⟨e, m⟩ := ih γ hγ
  exact ⟨e.symm, e ▸ m⟩

theorem sound_trans {e₁ e₂ e₃ t : Expr ζ ℓ n} (ih₁ : Sound E M H ν Γ e₁ e₂ t)
    (ih₂ : Sound E M H ν Γ e₂ e₃ t) : Sound E M H ν Γ e₁ e₃ t := fun γ hγ =>
  ⟨(ih₁ γ hγ).1.trans (ih₂ γ hγ).1, (ih₁ γ hγ).2⟩

theorem sound_sort (l : Level ℓ) : Sound E M H ν Γ (.sort l) (.sort l) (.sort l.succ) := by
  intro γ hγ
  refine ⟨rfl, ?_⟩
  rw [den_sort, den_sort]
  exact tyVal_mem_sortVal _ (by simp)

theorem sound_app (hE : EnvWF E) (F : SubstFacts E M H ν) (hΓ : E[Γ] ⊢ ok)
    {f₁ f₂ a₁ a₂ t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (ha : E[Γ] ⊢ a₁ ≡ a₂ : t)
    (iht' : Sound E M H ν (Γ.snoc t) t' t' (.sort l₂)) (ihf : Sound E M H ν Γ f₁ f₂ (.forallE t t'))
    (iha : Sound E M H ν Γ a₁ a₂ t) :
    Sound E M H ν Γ (.app f₁ a₁) (.app f₂ a₂) (t'.inst a₁) := by
  intro γ hγ
  have hΓt := hΓ.snoc ⟨_, ht⟩
  obtain ⟨ef, mf⟩ := ihf γ hγ
  obtain ⟨ea, ma⟩ := iha γ hγ
  refine ⟨by rw [den_app, den_app, ef, ea], ?_⟩
  obtain ⟨x, hx⟩ := ma
  rw [den_forallE_eq hE hΓt ht', M.decode_tyVal] at mf
  have hm := M.app_mem x mf
  have h2 := (iht' _ (ctxVal_snoc hγ x)).2
  rw [den_sort] at h2
  rw [den_app, F.inst hΓ ht' ha.left γ, ← hx, decode_of_mem_sortVal h2]
  exact hm

theorem sound_lam (hE : EnvWF E) (F : SubstFacts E M H ν) (hΓ : E[Γ] ⊢ ok)
    {t₁ t₂ : Expr ζ ℓ n} {e₁' e₂' t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁) (ht₁ : E[Γ.snoc t₁] ⊢ t' : .sort l₂)
    (ht₂ : E[Γ.snoc t₂] ⊢ t' : .sort l₂) (he₁ : E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t')
    (he₂ : E[Γ.snoc t₂] ⊢ e₁' ≡ e₂' : t') (iht : Sound E M H ν Γ t₁ t₂ (.sort l₁))
    (iht₁ : Sound E M H ν (Γ.snoc t₁) t' t' (.sort l₂))
    (ihe₁ : Sound E M H ν (Γ.snoc t₁) e₁' e₂' t') :
    Sound E M H ν Γ (.lam t₁ e₁') (.lam t₂ e₂') (.forallE t₁ t') := by
  intro γ hγ
  have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
  have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
  obtain ⟨et, _⟩ := iht γ hγ
  rw [den_lam_eq hE hΓ₁ he₁.left ht₁, den_lam_eq hE hΓ₂ he₂.right ht₂, ← et]
  refine ⟨M.lam_congr _ _ fun x => ?_, ?_⟩
  · rw [F.conv hΓ ht he₁.right]
    exact (ihe₁ _ (ctxVal_snoc hγ x)).1
  · rw [den_forallE_eq hE hΓ₁ ht₁, M.decode_tyVal]
    exact M.lam_mem _ _ (body_mem hγ iht₁ ihe₁)

theorem sound_forallE (hE : EnvWF E) (F : SubstFacts E M H ν) (hΓ : E[Γ] ⊢ ok)
    {t₁ t₂ : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁) (h₁ : E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' : .sort l₂)
    (h₂ : E[Γ.snoc t₂] ⊢ t₁' ≡ t₂' : .sort l₂) (iht : Sound E M H ν Γ t₁ t₂ (.sort l₁))
    (ih₁ : Sound E M H ν (Γ.snoc t₁) t₁' t₂' (.sort l₂)) :
    Sound E M H ν Γ (.forallE t₁ t₁') (.forallE t₂ t₂') (.sort (l₁.imax l₂)) := by
  intro γ hγ
  have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
  have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
  obtain ⟨et, mt⟩ := iht γ hγ
  rw [den_forallE_eq hE hΓ₁ h₁.left, den_forallE_eq hE hΓ₂ h₂.right, ← et]
  refine ⟨?_, ?_⟩
  · congr 1
    apply M.piTy_congr
    intro x
    rw [F.conv hΓ ht h₁.right, (ih₁ _ (ctxVal_snoc hγ x)).1]
  · rw [den_sort] at mt ⊢
    apply tyVal_mem_sortVal
    simp only [ModelCore.piTy, Level.eval_imax]
    rw [decode_of_mem_sortVal mt]

theorem sound_defeq {e₁ e₂ t₁ t₂ : Expr ζ ℓ n} {l : Level ℓ}
    (iht : Sound E M H ν Γ t₁ t₂ (.sort l)) (ihe : Sound E M H ν Γ e₁ e₂ t₁) :
    Sound E M H ν Γ e₁ e₂ t₂ := fun γ hγ => by
  obtain ⟨e, m⟩ := ihe γ hγ
  exact ⟨e, by rw [← (iht γ hγ).1]; exact m⟩

theorem sound_beta (hE : EnvWF E) (F : SubstFacts E M H ν) (hΓ : E[Γ] ⊢ ok)
    {e t : Expr ζ ℓ n} {e' t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (he' : E[Γ.snoc t] ⊢ e' : t') (he : E[Γ] ⊢ e : t)
    (iht' : Sound E M H ν (Γ.snoc t) t' t' (.sort l₂)) (ihe' : Sound E M H ν (Γ.snoc t) e' e' t')
    (ihe : Sound E M H ν Γ e e t) (ihb : Sound E M H ν Γ (e'.inst e) (e'.inst e) (t'.inst e)) :
    Sound E M H ν Γ (.app (.lam t e') e) (e'.inst e) (t'.inst e) := by
  intro γ hγ
  have hΓt := hΓ.snoc ⟨_, ht⟩
  obtain ⟨x, hx⟩ := (ihe γ hγ).2
  have heq : den E M H ν Γ (.app (.lam t e') e) γ = den E M H ν Γ (e'.inst e) γ := by
    rw [den_app, den_lam_eq hE hΓt he' ht', F.inst hΓ he' he γ, ← hx,
      M.beta _ _ x (body_mem hγ iht' ihe')]
  exact ⟨heq, by rw [heq]; exact (ihb γ hγ).2⟩

theorem sound_zeta {t v r : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
    (ihb : Sound E M H ν Γ (e'.inst v) (e'.inst v) r) :
    Sound E M H ν Γ (.letE t v e') (e'.inst v) r := fun γ hγ => by
  rw [den_letE]
  exact ⟨rfl, (ihb γ hγ).2⟩

theorem sound_eta (hE : EnvWF E) (F : SubstFacts E M H ν) (hΓ : E[Γ] ⊢ ok)
    {e t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (htw : E[Γ.snoc t] ⊢ t.wk : .sort l₁)
    (hew : E[Γ.snoc t] ⊢ e.wk : .forallE t.wk (t'.wkFrom n)) (he : E[Γ] ⊢ e : .forallE t t')
    (ihe : Sound E M H ν Γ e e (.forallE t t')) :
    Sound E M H ν Γ (.lam t (.app e.wk (.var (Fin.last n)))) e (.forallE t t') := by
  intro γ hγ
  have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨_, ht⟩
  have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
    have hvar := hΓt.var (Fin.last n)
    rwa [Ctx.get_last] at hvar
  have htwk' := ht'.wkFrom Γ #t[t] t
  have hbody : E[Γ.snoc t] ⊢ .app e.wk (.var (Fin.last n)) : t' := by
    have hb := Defeq.appDF htw htwk' hew hvar (by rw [Expr.inst_wkFrom_last]; exact ht')
    rwa [Expr.inst_wkFrom_last] at hb
  have mf := (ihe γ hγ).2
  have mf' := mf
  rw [den_forallE_eq hE hΓt ht', M.decode_tyVal] at mf'
  have heq : den E M H ν Γ (.lam t (.app e.wk (.var (Fin.last n)))) γ = den E M H ν Γ e γ := by
    rw [den_lam_eq hE hΓt hbody ht']
    have hfun : (fun x => den E M H ν (Γ.snoc t) (.app e.wk (.var (Fin.last n)))
        (Fin.snoc (α := fun _ => M.Obj) γ x)) = M.app (den E M H ν Γ e γ) := by
      funext x
      rw [den_app, den_var, F.wk hΓ ⟨_, ht⟩ he, Fin.snoc_last]
    rw [hfun]
    exact M.eta mf'
  exact ⟨heq, by rw [heq]; exact mf⟩

theorem sound_proofIrrel {p h₁ h₂ : Expr ζ ℓ n} (ihp : Sound E M H ν Γ p p .prop)
    (ih₁ : Sound E M H ν Γ h₁ h₁ p) (ih₂ : Sound E M H ν Γ h₂ h₂ p) : Sound E M H ν Γ h₁ h₂ p := by
  intro γ hγ
  have mp := (ihp γ hγ).2
  rw [Expr.prop, den_sort] at mp
  have hd := decode_of_mem_sortVal mp
  have m₁ := (ih₁ γ hγ).2
  have m₂ := (ih₂ γ hγ).2
  rw [hd] at m₁ m₂
  exact ⟨(M.mem_of_zero (Level.eval_zero ν) m₁).trans
    (M.mem_of_zero (Level.eval_zero ν) m₂).symm, (ih₁ γ hγ).2⟩

end rules

/-! ## The head rules

`HeadSound E M H ν` states, for each rule of `Defeq` whose conclusion has a head, that the rule is
sound when its premises are: the premises are hypotheses, with their typing derivations and their
soundness (`Sound`). It is the only hypothesis on the head semantics `H` in `soundness`. -/

variable (E M H ν) in
/-- The soundness of the head rules, from the soundness of their premises. -/
structure HeadSound : Prop where
  const : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {kind : ConstKind} {nl : Nat}
    {η : Head ζ (.const kind nl)} {ls : Fin nl → Level ℓ} {l : Level ℓ},
    E[Γ] ⊢ ok → E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l →
    Sound E M H ν Γ (E.get η).constType{ls}.wkClosed (E.get η).constType{ls}.wkClosed (.sort l) →
    Sound E M H ν Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed
  ind : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n},
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    (∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ i, Sound E M H ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    Sound E M H ν Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort (E.get η).block.level{ls})
  ctor : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    {fieldLevels : Fin (ι.ctors s c).nfields → Level ℓ}
    {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level ℓ},
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) →
    (∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f)) →
    (∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f :
        .sort (recFieldLevels f)) →
    (∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ f, Sound E M H ν Γ (fds₁ f) (fds₂ f)
      ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
    (∀ f, Sound E M H ν Γ (recFds₁ f) (recFds₂ f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
        (Fin.append ps₁ fds₁))) →
    Sound E M H ν Γ (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
      (.ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂))
      (.sort (E.get η).block.level{ls}) →
    Sound E M H ν Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
  recr : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → (E.get η).block.RecAllowed l →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢ ms₁ t ≡ ms₂ t : (E.get η).block.motiveType η ls ps₁ l t) →
    (∀ t c, E[Γ] ⊢ mins₁ t c ≡ mins₂ t c : (E.get η).block.caseFnType η ls ps₁ ms₁ t c) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ →
    E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ :
      .sort l →
    (∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ t, Sound E M H ν Γ (ms₁ t) (ms₂ t) ((E.get η).block.motiveType η ls ps₁ l t)) →
    (∀ t c, Sound E M H ν Γ (mins₁ t c) (mins₂ t c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ t c)) →
    (∀ i, Sound E M H ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    Sound E M H ν Γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
    Sound E M H ν Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l) →
    Sound E M H ν Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  etaStruct : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
    (h : (E.get η).block.IsStructure s c),
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ maj : .ind η s ls ps is →
    E[Γ] ⊢ h.rebuildTerm η ls ps maj : .ind η s ls ps is →
    (∀ p, Sound E M H ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    Sound E M H ν Γ maj maj (.ind η s ls ps is) →
    Sound E M H ν Γ (h.rebuildTerm η ls ps maj) (h.rebuildTerm η ls ps maj) (.ind η s ls ps is) →
    Sound E M H ν Γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is)
  iota : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n},
    E[Γ] ⊢ ok → (E.get η).block.LargeElim →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t) →
    (∀ t c, E[Γ] ⊢ mins t c : (E.get η).block.caseFnType η ls ps ms t c) →
    (∀ f, E[Γ] ⊢ fds f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢ recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds)) →
    E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c fds recFds : .sort u →
    E[Γ] ⊢ (E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds →
    E[Γ] ⊢ (E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds →
    (∀ p, Sound E M H ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    (∀ t, Sound E M H ν Γ (ms t) (ms t) ((E.get η).block.motiveType η ls ps u t)) →
    (∀ t c, Sound E M H ν Γ (mins t c) (mins t c) ((E.get η).block.caseFnType η ls ps ms t c)) →
    (∀ f, Sound E M H ν Γ (fds f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, Sound E M H ν Γ (recFds f) (recFds f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    Sound E M H ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) →
    Sound E M H ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) →
    Sound E M H ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds)
  quot : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l : Level ℓ} {α₁ α₂ r₁ r₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    Sound E M H ν Γ α₁ α₂ (.sort l) → Sound E M H ν Γ r₁ r₂ (Quot.relType α₁) →
    Sound E M H ν Γ (.quot η l α₁ r₁) (.quot η l α₂ r₂) (.sort (.max .one l))
  quotMk : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l : Level ℓ}
    {α₁ α₂ r₁ r₂ a₁ a₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : α₁ →
    Sound E M H ν Γ α₁ α₂ (.sort l) → Sound E M H ν Γ r₁ r₂ (Quot.relType α₁) →
    Sound E M H ν Γ a₁ a₂ α₁ →
    Sound E M H ν Γ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) (.quot η l α₁ r₁)
  quotLift : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l₁ l₂ : Level ℓ}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁ → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂ → E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk →
    E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
    Sound E M H ν Γ α₁ α₂ (.sort l₁) → Sound E M H ν Γ r₁ r₂ (Quot.relType α₁) →
    Sound E M H ν Γ β₁ β₂ (.sort l₂) → Sound E M H ν Γ f₁ f₂ (.forallE α₁ β₁.wk) →
    Sound E M H ν Γ h₁ h₂ (Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁) →
    Sound E M H ν Γ a₁ a₂ (.quot η l₁ α₁ r₁) →
    Sound E M H ν Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) β₁
  quotInd : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l : Level ℓ}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ → E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁ → E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop →
    Sound E M H ν Γ α₁ α₂ (.sort l) → Sound E M H ν Γ r₁ r₂ (Quot.relType α₁) →
    Sound E M H ν Γ β₁ β₂ (Quot.motiveType η l α₁ r₁) →
    Sound E M H ν Γ f₁ f₂ (Quot.minorType η l α₁ r₁ β₁) →
    Sound E M H ν Γ a₁ a₂ (.quot η l α₁ r₁) → Sound E M H ν Γ (.app β₁ a₁) (.app β₂ a₂) .prop →
    Sound E M H ν Γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂) (.app β₁ a₁)
  quotIota : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l₁ l₂ : Level ℓ}
    {α r β f h a : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α : .sort l₁ → E[Γ] ⊢ r : Quot.relType α → E[Γ] ⊢ β : .sort l₂ →
    E[Γ] ⊢ f : .forallE α β.wk → E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f →
    E[Γ] ⊢ a : α →
    Sound E M H ν Γ α α (.sort l₁) → Sound E M H ν Γ r r (Quot.relType α) →
    Sound E M H ν Γ β β (.sort l₂) → Sound E M H ν Γ f f (.forallE α β.wk) →
    Sound E M H ν Γ h h (Quot.compatType (E.get η).eqHead l₂ α r β f) →
    Sound E M H ν Γ a a α →
    Sound E M H ν Γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) β →
    Sound E M H ν Γ (.app f a) (.app f a) β →
    Sound E M H ν Γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) (.app f a) β
  delta : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {nl : Nat} {η : Head ζ (.const .def nl)}
    {ls : Fin nl → Level ℓ} {u : Level ℓ},
    E[Γ] ⊢ ok → E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u →
    E[Γ] ⊢ (E.get η).defValue{ls}.wkClosed : (E.get η).constType{ls}.wkClosed →
    Sound E M H ν Γ (E.get η).constType{ls}.wkClosed (E.get η).constType{ls}.wkClosed (.sort u) →
    Sound E M H ν Γ (E.get η).defValue{ls}.wkClosed (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed →
    Sound E M H ν Γ (.const η ls) (E.get η).defValue{ls}.wkClosed (E.get η).constType{ls}.wkClosed

/-- In the empty signature the head rules hold vacuously. -/
theorem headSound_nil (M : StructModel.{w}) (H : HeadSem .nil M) (ν : Param ℓ → Nat) :
    HeadSound E₀ M H ν where
  const := fun {_ _ _ _ η} => nomatch η
  ind := fun {_ _ _ η} => nomatch η
  ctor := fun {_ _ _ η} => nomatch η
  recr := fun {_ _ _ η} => nomatch η
  etaStruct := fun {_ _ _ η} => nomatch η
  iota := fun {_ _ _ η} => nomatch η
  quot := fun {_ _ η} => nomatch η
  quotMk := fun {_ _ η} => nomatch η
  quotLift := fun {_ _ η} => nomatch η
  quotInd := fun {_ _ η} => nomatch η
  quotIota := fun {_ _ η} => nomatch η
  delta := fun {_ _ _ η} => nomatch η

/-! ## The induction, in any well-formed environment -/

theorem sound_aux (hE : EnvWF E) (HS : HeadSound E M H ν) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {e₁ e₂ t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) : E[Γ] ⊢ ok → Sound E M H ν Γ e₁ e₂ t := by
  have F : SubstFacts E M H ν := substFacts hE
  induction h with
  | @var n Γ v l _ _ => exact fun hΓ => sound_var F hΓ v
  | symm _ ih => exact fun hΓ => sound_symm (ih hΓ)
  | trans _ _ ih₁ ih₂ => exact fun hΓ => sound_trans (ih₁ hΓ) (ih₂ hΓ)
  | sortDF => exact fun _ => sound_sort _
  | constDF ht iht => exact fun hΓ => HS.const hΓ ht (iht hΓ)
  | indDF hps his ihps ihis => exact fun hΓ => HS.ind hΓ hps his (ihps · hΓ) (ihis · hΓ)
  | ctorDF hps hfds hrec hfl hrl htg ihps ihfds ihrec _ _ ihtg =>
    exact fun hΓ => HS.ctor hΓ hps hfds hrec hfl hrl (ihps · hΓ) (ihfds · hΓ) (ihrec · hΓ)
      (ihtg hΓ)
  | recrDF hra hps hms hmins his hmaj hmr ihps ihms ihmins ihis ihmaj ihmr =>
    exact fun hΓ => HS.recr hΓ hra hps hms hmins his hmaj hmr (ihps · hΓ) (ihms · hΓ)
      (fun t c => ihmins t c hΓ) (ihis · hΓ) (ihmaj hΓ) (ihmr hΓ)
  | appDF ht ht' _ ha _ _ iht' ihf iha _ =>
    intro hΓ
    exact sound_app hE F hΓ ht ht' ha (iht' (hΓ.snoc ⟨_, ht⟩)) (ihf hΓ) (iha hΓ)
  | lamDF ht ht₁ ht₂ he₁ he₂ iht iht₁ _ ihe₁ _ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    exact sound_lam hE F hΓ ht ht₁ ht₂ he₁ he₂ (iht hΓ) (iht₁ hΓ₁) (ihe₁ hΓ₁)
  | forallEDF ht h₁ h₂ iht ih₁ _ =>
    intro hΓ
    exact sound_forallE hE F hΓ ht h₁ h₂ (iht hΓ) (ih₁ (hΓ.snoc ⟨_, ht.left⟩))
  | defeqDF _ _ iht ihe => exact fun hΓ => sound_defeq (iht hΓ) (ihe hΓ)
  | beta ht ht' he' he _ _ _ iht' ihe' ihe _ ihb =>
    intro hΓ
    have hΓt := hΓ.snoc ⟨_, ht⟩
    exact sound_beta hE F hΓ ht ht' he' he (iht' hΓt) (ihe' hΓt) (ihe hΓ) (ihb hΓ)
  | zeta _ _ _ _ _ _ _ ihb => exact fun hΓ => sound_zeta (ihb hΓ)
  | eta ht ht' htw hew he _ _ _ _ ihe =>
    exact fun hΓ => sound_eta hE F hΓ ht ht' htw hew he (ihe hΓ)
  | etaStruct hs hps hmaj hr ihps ihmaj ihr =>
    exact fun hΓ => HS.etaStruct hs hΓ hps hmaj hr (ihps · hΓ) (ihmaj hΓ) (ihr hΓ)
  | proofIrrel _ _ _ ihp ih₁ ih₂ =>
    exact fun hΓ => sound_proofIrrel (ihp hΓ) (ih₁ hΓ) (ih₂ hΓ)
  | iota hra hps hms hmins hfds hrec hty hl hr ihps ihms ihmins ihfds ihrec _ ihl ihr =>
    exact fun hΓ => HS.iota hΓ hra hps hms hmins hfds hrec hty hl hr (ihps · hΓ) (ihms · hΓ)
      (fun t c => ihmins t c hΓ) (ihfds · hΓ) (ihrec · hΓ) (ihl hΓ) (ihr hΓ)
  | quotDF hα hr ihα ihr => exact fun hΓ => HS.quot hΓ hα hr (ihα hΓ) (ihr hΓ)
  | quotMkDF hα hr ha ihα ihr iha =>
    exact fun hΓ => HS.quotMk hΓ hα hr ha (ihα hΓ) (ihr hΓ) (iha hΓ)
  | quotLiftDF hα hr hβ hf hh ha ihα ihr ihβ ihf ihh iha =>
    exact fun hΓ => HS.quotLift hΓ hα hr hβ hf hh ha (ihα hΓ) (ihr hΓ) (ihβ hΓ) (ihf hΓ)
      (ihh hΓ) (iha hΓ)
  | quotIndDF hα hr hβ hf ha hβa ihα ihr ihβ ihf iha ihβa =>
    exact fun hΓ => HS.quotInd hΓ hα hr hβ hf ha hβa (ihα hΓ) (ihr hΓ) (ihβ hΓ) (ihf hΓ)
      (iha hΓ) (ihβa hΓ)
  | quotIota hα hr hβ hf hh ha _ _ ihα ihr ihβ ihf ihh iha ihl ihr' =>
    exact fun hΓ => HS.quotIota hΓ hα hr hβ hf hh ha (ihα hΓ) (ihr hΓ) (ihβ hΓ) (ihf hΓ)
      (ihh hΓ) (iha hΓ) (ihl hΓ) (ihr' hΓ)
  | delta ht hv iht ihv => exact fun hΓ => HS.delta hΓ ht hv (iht hΓ) (ihv hΓ)

variable (M H ν) in
/-- **Soundness** of the typing judgement in a well-formed environment whose head rules are sound
(`HeadSound`), for every valuation of the level parameters and of the context. -/
theorem soundness_env (hE : EnvWF E) (HS : HeadSound E M H ν) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {e₁ e₂ t : Expr ζ ℓ n} (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E[Γ] ⊢ ok) (γ : Fin n → M.Obj)
    (hγ : CtxVal E M H ν Γ γ) :
    den E M H ν Γ e₁ γ = den E M H ν Γ e₂ γ ∧
      M.Mem (den E M H ν Γ e₁ γ) (M.decode (den E M H ν Γ t γ)) :=
  sound_aux hE HS h hΓ γ hγ

/-- **Soundness** of the typing judgement in the empty environment. -/
theorem soundness (M : StructModel.{w}) (H : HeadSem .nil M) (ν : Param ℓ → Nat) {n : Nat} {Γ : Ctx .nil ℓ 0 n} {e₁ e₂ t : Expr .nil ℓ n}
    (h : E₀[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E₀[Γ] ⊢ ok) (γ : Fin n → M.Obj)
    (hγ : CtxVal E₀ M H ν Γ γ) :
    den E₀ M H ν Γ e₁ γ = den E₀ M H ν Γ e₂ γ ∧
      M.Mem (den E₀ M H ν Γ e₁ γ) (M.decode (den E₀ M H ν Γ t γ)) :=
  soundness_env M H ν envWF_nil (headSound_nil M H ν) h hΓ γ hγ

end Metalean.StructSemantics
