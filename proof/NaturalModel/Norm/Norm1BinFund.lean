import NaturalModel.Norm.Norm1BinTy
import NaturalModel.Norm.Norm1Defs

/-!
# The fundamental lemma of the binary relation

Over environments of definitions and opaque constants (`CoreSigs`), both sides of a derivable
`≡` are related by the binary relation `TyB` at every pair of related substitutions (`fundB`,
by induction on Metalean's `Defeq`, for derivations in a prefix of the environment mapped into
it, so that definitions are handled by recursion over the prefixes as in `Norm1Defs.lean`).

* `VOut E Δ T T' e e'`: `T` and `T'` are reducible with one element relation, which relates
  `e` and `e'`.
* `SemSubEq E Δ Γ σ σ'`: the substitutions send every variable to related elements of related
  types (`≡` and related at every renaming as elements of a universe).
* `pi_pair`: two Π-types with related domains and codomains are reducible with one relation;
  `TyB.app_rel`: application of related functions to related arguments.
* `fundE`: at the identity substitution of a well-formed context, `≡` terms are related.
-/

namespace NaturalModel.Norm

open Metalean Relation CategoryTheory

variable {ζ₀ ζ : Sigs}

/-! ## Related elements of related types -/

/-- `e` and `e'` are related elements of `T` and `T'`, which have one element relation. -/
def VOut (E : Env ζ) {m : Nat} (Δ : Ctx ζ 0 0 m) (T T' e e' : Expr ζ 0 m) : Prop :=
  ∃ K P, TyB E K Δ T P ∧ TyB E K Δ T' P ∧ P e e'

section
variable {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC
variable {m : Nat} {Δ : Ctx ζ 0 0 m}

theorem VOut.symm (hΔ : E[Δ] ⊢ ok) {T T' e e' : Expr ζ 0 m} (h : VOut E Δ T T' e e') :
    VOut E Δ T' T e' e := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  exact ⟨K, P, h2, h1, TyB.symm hE hC h1 hΔ h3⟩

theorem VOut.trans (hΔ : E[Δ] ⊢ ok) {T T' T'' e e' e'' : Expr ζ 0 m} (h : VOut E Δ T T' e e')
    (h' : VOut E Δ T' T'' e' e'') : VOut E Δ T T'' e e'' := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  obtain ⟨K', Q, g1, g2, g3⟩ := h'
  have := TyB.det_eq hE hC g1 h2 hΔ
  subst this
  exact ⟨max K K', Q, TyB.cumul (le_max_left _ _) h1, TyB.cumul (le_max_right _ _) g2,
    TyB.trans hE hC h1 hΔ h3 g3⟩

/-- From `e₁ ~ e₂` and `e₁' ~ e₂` (at the right type) follows `e₁ ~ e₁'`. -/
theorem VOut.left_refl (hΔ : E[Δ] ⊢ ok) {T T' e₁ e₂ e₁' : Expr ζ 0 m} (h : VOut E Δ T T' e₁ e₂)
    (h' : VOut E Δ T' T' e₁' e₂) : VOut E Δ T T' e₁ e₁' :=
  VOut.trans hE hC hΔ h (VOut.symm hE hC hΔ h')

omit hE hC in
theorem UnivB.at_id {l : Level 0} {A A' : Expr ζ 0 m} (h : UnivB E l Δ A A')
    (hΔ : E[Δ] ⊢ ok) : ∃ P, TyB E (lev l) Δ A P ∧ TyB E (lev l) Δ A' P := by
  have := h Δ Ren.id (TRen.id hΔ)
  simpa using this

theorem VOut.sort_inv (hΔ : E[Δ] ⊢ ok) {l : Level 0} {A A' : Expr ζ 0 m}
    (h : VOut E Δ (.sort l) (.sort l) A A') :
    E[Δ] ⊢ A ≡ A' : .sort l ∧ UnivB E l Δ A A' ∧ NeCompat E Δ A A' := by
  obtain ⟨K, P, h1, _, h3⟩ := h
  exact (TyB.sort_inv hE hC h1 hΔ A A').1 h3

/-- Related elements of a type that is related to another in a universe. -/
theorem VOut.of_univ (hΔ : E[Δ] ⊢ ok) {l : Level 0} {T T' e e' : Expr ζ 0 m}
    (hU : UnivB E l Δ T T') {K : Nat} {P : Expr ζ 0 m → Expr ζ 0 m → Prop} (h : TyB E K Δ T P)
    (he : P e e') : VOut E Δ T T' e e' := by
  obtain ⟨Q, h1, h2⟩ := hU.at_id hΔ
  have := TyB.det_eq hE hC h h1 hΔ
  subst this
  exact ⟨_, P, h1, h2, he⟩

theorem VOut.mono {T T' e e' : Expr ζ 0 m} {l : Level 0} (hU : UnivB E l Δ T T')
    (h : VOut E Δ T T' e e') {k : Nat} {Θ : Ctx ζ 0 0 k} {ρ : Ren m k} (hρ : TRen E Θ Δ ρ) :
    VOut E Θ (ren ρ T) (ren ρ T') (ren ρ e) (ren ρ e') := by
  obtain ⟨K, P, h1, _, h3⟩ := h
  obtain ⟨P', g1, g2⟩ := TyB.mono hC h1 hρ
  exact VOut.of_univ hE hC hρ.wf (hU.mono hρ) g1 (g2 _ _ h3)

theorem VOut.refl_left (hΔ : E[Δ] ⊢ ok) {T T' e e' : Expr ζ 0 m} (h : VOut E Δ T T' e e') :
    VOut E Δ T T' e e := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  exact ⟨K, P, h1, h2, TyB.trans hE hC h1 hΔ h3 (TyB.symm hE hC h1 hΔ h3)⟩

theorem VOut.refl_right (hΔ : E[Δ] ⊢ ok) {T T' e e' : Expr ζ 0 m} (h : VOut E Δ T T' e e') :
    VOut E Δ T T' e' e' := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  exact ⟨K, P, h1, h2, TyB.trans hE hC h1 hΔ (TyB.symm hE hC h1 hΔ h3) h3⟩

/-- Weak-head expansion of related elements on the left. -/
theorem VOut.head_left (hΔ : E[Δ] ⊢ ok) {T T' t s s' : Expr ζ 0 m} (h : VOut E Δ T T' s s')
    (hred : E ⊢ t ⤳* s) (ht : E[Δ] ⊢ t : T) : VOut E Δ T T' t s' := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  exact ⟨K, P, h1, h2, TyB.head hE hC h1 hΔ hred ht h3⟩

/-- Weak-head expansion of related elements on both sides. -/
theorem VOut.head2 (hΔ : E[Δ] ⊢ ok) {T T' t t' s s' : Expr ζ 0 m} (h : VOut E Δ T T' s s')
    (hred : E ⊢ t ⤳* s) (ht : E[Δ] ⊢ t : T) (hred' : E ⊢ t' ⤳* s') (ht' : E[Δ] ⊢ t' : T') :
    VOut E Δ T T' t t' := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  have g1 := TyB.head hE hC h1 hΔ hred ht h3
  have g2 := TyB.head hE hC h2 hΔ hred' ht' (TyB.symm hE hC h1 hΔ g1)
  exact ⟨K, P, h1, h2, TyB.symm hE hC h1 hΔ g2⟩

end

/-! ## Related substitutions -/

/-- Related substitutions: every variable goes to related elements of related types. -/
def SemSubEq (E : Env ζ) {n m : Nat} (Δ : Ctx ζ 0 0 m) (Γ : Ctx ζ 0 0 n)
    (σ σ' : Subst ζ 0 n m) : Prop :=
  E[Δ] ⊢ ok ∧ ∀ v, ∃ l, E[Δ] ⊢ (Γ.get v).subst σ ≡ (Γ.get v).subst σ' : .sort l ∧
    UnivB E l Δ ((Γ.get v).subst σ) ((Γ.get v).subst σ') ∧
    VOut E Δ ((Γ.get v).subst σ) ((Γ.get v).subst σ') (σ v) (σ' v)

section
variable {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC
variable {n m : Nat} {Δ : Ctx ζ 0 0 m} {Γ : Ctx ζ 0 0 n} {σ σ' : Subst ζ 0 n m}

omit hE hC in
theorem SemSubEq.substWF (h : SemSubEq E Δ Γ σ σ') : E[Δ] ⊢ σ ⊣ Γ := fun v => by
  obtain ⟨_, _, _, K, P, h1, _, h3⟩ := h.2 v
  exact (TyBU.typed (by rw [TyB_eq] at h1; exact h1) h3).left

omit hE hC in
theorem SemSubEq.substWF' (h : SemSubEq E Δ Γ σ σ') : E[Δ] ⊢ σ' ⊣ Γ := fun v => by
  obtain ⟨_, _, _, K, P, _, h2, h3⟩ := h.2 v
  exact (TyBU.typed (by rw [TyB_eq] at h2; exact h2) h3).right

theorem SemSubEq.symm (h : SemSubEq E Δ Γ σ σ') : SemSubEq E Δ Γ σ' σ := by
  refine ⟨h.1, fun v => ?_⟩
  obtain ⟨l, d, u, o⟩ := h.2 v
  exact ⟨l, d.symm, u.symm, o.symm hE hC h.1⟩

theorem SemSubEq.trans {σ'' : Subst ζ 0 n m} (h : SemSubEq E Δ Γ σ σ')
    (h' : SemSubEq E Δ Γ σ' σ'') : SemSubEq E Δ Γ σ σ'' := by
  refine ⟨h.1, fun v => ?_⟩
  obtain ⟨l, d, u, o⟩ := h.2 v
  obtain ⟨l', d', u', o'⟩ := h'.2 v
  have hl := sort_uniq hE h.1 d.right d'.left
  subst hl
  exact ⟨l, d.trans d', u.trans hE hC u', o.trans hE hC h.1 o'⟩

theorem SemSubEq.refl' (h : SemSubEq E Δ Γ σ σ') : SemSubEq E Δ Γ σ' σ' :=
  (h.symm hE hC).trans hE hC h

theorem SemSubEq.refl (h : SemSubEq E Δ Γ σ σ') : SemSubEq E Δ Γ σ σ :=
  h.trans hE hC (h.symm hE hC)

theorem SemSubEq.mono (h : SemSubEq E Δ Γ σ σ') {k : Nat} {Θ : Ctx ζ 0 0 k} {ρ : Ren m k}
    (hρ : TRen E Θ Δ ρ) : SemSubEq E Θ Γ (σ.comp (renS ρ)) (σ'.comp (renS ρ)) := by
  refine ⟨hρ.wf, fun v => ?_⟩
  obtain ⟨l, d, u, o⟩ := h.2 v
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [← ren_subst, ← ren_subst]; exact hρ.defeq d
  · rw [← ren_subst, ← ren_subst]; exact u.mono hρ
  · rw [← ren_subst, ← ren_subst]; exact VOut.mono hE hC u o hρ

omit hE hC in
theorem SemSubEq.extend (h : SemSubEq E Δ Γ σ σ') {A : Expr ζ 0 n} {l : Level 0}
    (hA : E[Δ] ⊢ A.subst σ ≡ A.subst σ' : .sort l) (hU : UnivB E l Δ (A.subst σ) (A.subst σ'))
    {a a' : Expr ζ 0 m} (ha : VOut E Δ (A.subst σ) (A.subst σ') a a') :
    SemSubEq E Δ (Γ.snoc A) (σ.extend a) (σ'.extend a') := by
  refine ⟨h.1, fun v => ?_⟩
  cases v using Fin.lastCases with
  | last =>
    refine ⟨l, ?_, ?_, ?_⟩ <;> simpa [Expr.wk_subst_extend]
  | cast v =>
    rw [Γ.get_snoc A v.castSucc (Nat.ne_of_lt v.isLt), Subst.extend_castSucc,
      Subst.extend_castSucc]
    simpa [Expr.wk_subst_extend] using h.2 v

omit hE hC in
theorem subst_lift_eq {n m : Nat} (σ : Subst ζ 0 n m) :
    σ.lift = (σ.comp (renS (Ren.wkFrom m))).extend (.var (Fin.last m)) := by
  funext v
  cases v using Fin.lastCases with
  | last => simp
  | cast v =>
    simp only [Subst.extend_castSucc]
    show (σ.lift v.castSucc) = ren (Ren.wkFrom m) (σ v)
    rw [ren_wkFrom]
    simp

/-- Lifting related substitutions under a binder. -/
theorem SemSubEq.lift (h : SemSubEq E Δ Γ σ σ') {A : Expr ζ 0 n} {l : Level 0}
    (hA : E[Δ] ⊢ A.subst σ ≡ A.subst σ' : .sort l) (hU : UnivB E l Δ (A.subst σ) (A.subst σ')) :
    SemSubEq E (Δ.snoc (A.subst σ)) (Γ.snoc A) σ.lift σ'.lift := by
  have hok : E[Δ.snoc (A.subst σ)] ⊢ ok := h.1.snoc ⟨_, hA.left⟩
  have hw := TRen.wk (E := E) hok
  have hs := h.mono hE hC hw
  rw [subst_lift_eq σ, subst_lift_eq σ']
  have e1 : A.subst (σ.comp (renS (Ren.wkFrom m))) = (A.subst σ).wk := by
    rw [← ren_subst, ren_wkFrom]
  have e2 : A.subst (σ'.comp (renS (Ren.wkFrom m))) = (A.subst σ').wk := by
    rw [← ren_subst, ren_wkFrom]
  have hU' := hU.mono hw
  rw [ren_wkFrom, ren_wkFrom] at hU'
  have hA' := hw.defeq hA
  rw [ren_wkFrom, ren_wkFrom] at hA'
  simp only [ren_sort] at hA'
  refine hs.extend (l := l) (by rw [e1, e2]; exact hA') (by rw [e1, e2]; exact hU') ?_
  rw [e1, e2]
  obtain ⟨P, h1, h2⟩ := hU'.at_id hok
  have hx : E[Δ.snoc (A.subst σ)] ⊢ .var (Fin.last m) : (A.subst σ).wk := by
    have := hok.var (Fin.last m)
    rwa [Ctx.get_last] at this
  exact ⟨_, P, h1, h2, TyB.reflect hE hC h1 hok hx ⟨_, _, .refl, .refl, .var _⟩⟩

omit hE hC in
theorem SemSubEq.var_out (h : SemSubEq E Δ Γ σ σ') (v : Var n) :
    VOut E Δ ((Γ.get v).subst σ) ((Γ.get v).subst σ') (σ v) (σ' v) := by
  obtain ⟨_, _, _, o⟩ := h.2 v
  exact o

end

/-! ## Universes, Π-types and application -/

section
variable {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC
variable {m : Nat} {Δ : Ctx ζ 0 0 m}

omit hE hC in
theorem lev_succ (l : Level 0) : lev (.succ l) = lev l + 1 := by
  simp [lev]

omit hE hC in
/-- A sort is reducible above its level. -/
theorem tyB_sort (l : Level 0) {K : Nat} (hK : lev l < K) :
    TyB E K Δ (.sort l) fun A A' => E[Δ] ⊢ A ≡ A' : .sort l ∧ UnivB E l Δ A A' ∧
      NeCompat E Δ A A' := by
  rw [TyB_eq]; exact .univ l hK .sortDF .refl fun _ _ => Iff.rfl

omit hE hC in
theorem univB_sort (l : Level 0) : UnivB E (.succ l) Δ (.sort l) (.sort l) := by
  intro k Θ ρ _
  exact ⟨_, tyB_sort l (by rw [lev_succ]; omega), tyB_sort l (by rw [lev_succ]; omega)⟩

omit hE hC in
theorem neCompat_whnf {A A' : Expr ζ 0 m} (hA : Whnf A) (hA' : Whnf A') (hn : ¬ IsNe A)
    (hn' : ¬ IsNe A') : NeCompat E Δ A A' :=
  ⟨A, A', .refl, hA, .refl, hA', fun h => (h.elim hn hn').elim⟩

omit hE hC in
theorem level_imax_zero (u : Level 0) : Level.imax u .zero = .zero := by
  apply Level.ext
  intro ν
  simp [Level.eval_imax]

omit hE hC in
theorem TyB.congr {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P Q : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ T P) (hPQ : ∀ t t', P t t' ↔ Q t t') :
    TyB E K Γ T Q := by
  have : P = Q := funext fun t => funext fun t' => propext (hPQ t t')
  subst this; exact h

omit hE hC in
theorem cod_id {n : Nat} (B : Expr ζ 0 (n + 1)) (a : Expr ζ 0 n) : cod B Ren.id a = B.inst a := by
  simp [cod, renS_id]

/-- Two Π-types with related domains and related codomains are reducible with one relation. -/
theorem pi_pair {A A₂ : Expr ζ 0 m} {B B₂ : Expr ζ 0 (m + 1)}
    {l₁ l₂ : Level 0} (hAA : E[Δ] ⊢ A ≡ A₂ : .sort l₁) (hUA : UnivB E l₁ Δ A A₂)
    (hBB : E[Δ.snoc A] ⊢ B ≡ B₂ : .sort l₂)
    (hcod : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k), TRen E Θ Δ ρ →
      VOut E Θ (ren ρ A) (ren ρ A₂) a a' →
        E[Θ] ⊢ cod B ρ a ≡ cod B₂ ρ a' : .sort l₂ ∧ UnivB E l₂ Θ (cod B ρ a) (cod B₂ ρ a')) :
    ∃ P, TyB E (lev (.imax l₁ l₂)) Δ (.forallE A B) P ∧
      TyB E (lev (.imax l₁ l₂)) Δ (.forallE A₂ B₂) P ∧
      ∀ f f', P f f' ↔ E[Δ] ⊢ f ≡ f' : .forallE A B ∧ (l₂ ≠ .zero → ∀ {k : Nat}
        (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k), TRen E Θ Δ ρ →
          VOut E Θ (ren ρ A) (ren ρ A₂) a a' →
            VOut E Θ (cod B ρ a) (cod B₂ ρ a') (.app (ren ρ f) a) (.app (ren ρ f') a')) := by
  have hB₂ : E[Δ.snoc A₂] ⊢ B ≡ B₂ : .sort l₂ := Defeq.snocConv hAA hBB
  have hpi : E[Δ] ⊢ .forallE A B ≡ .forallE A₂ B₂ : .sort (.imax l₁ l₂) :=
    .forallEDF hAA hBB hB₂
  have hTT : E[Δ] ⊢ .forallE A B ≡ .forallE A₂ B₂ typ := .ofDefEq hpi
  by_cases hl : l₂ = .zero
  · subst hl
    rw [level_imax_zero] at hpi
    refine ⟨fun f f' => E[Δ] ⊢ f ≡ f' : .forallE A B, ?_, ?_, fun f f' => ?_⟩
    · rw [TyB_eq]; exact .prop hpi.left fun _ _ => Iff.rfl
    · rw [TyB_eq]; exact .prop hpi.right fun _ _ => ⟨hTT.conv, hTT.symm.conv⟩
    · exact ⟨fun h => ⟨h, fun h => (h rfl).elim⟩, fun h => h.1⟩
  -- the relations of the domain and of the codomain
  let PA : KRel ζ m := fun Θ ρ a a' => VOut E Θ (ren ρ A) (ren ρ A₂) a a'
  let PB : KRel2 ζ m := fun Θ ρ a t t' => ∃ K R, TyB E K Θ (cod B ρ a) R ∧ R t t'
  have hle := lev_imax_ge (l₁ := l₁) hl
  -- the domain at every renaming
  have hdomB : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k), TRen E Θ Δ ρ →
      TyB E (lev l₁) Θ (ren ρ A) (PA Θ ρ) ∧ TyB E (lev l₁) Θ (ren ρ A₂) (PA Θ ρ) := by
    intro k Θ ρ hρ
    obtain ⟨R, h1, h2⟩ := hUA Θ ρ hρ
    have hR : ∀ a a', R a a' ↔ PA Θ ρ a a' := fun a a' =>
      ⟨fun h => ⟨_, R, h1, h2, h⟩, fun ⟨K, Q, g1, _, g3⟩ =>
        (TyB.det hE hC g1 h1 hρ.wf a a').1 g3⟩
    exact ⟨h1.congr hR, h2.congr hR⟩
  have hPA_refl : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k),
      TRen E Θ Δ ρ → PA Θ ρ a a' → PA Θ ρ a a ∧ PA Θ ρ a' a' := by
    intro k Θ ρ a a' hρ ha
    exact ⟨VOut.refl_left hE hC hρ.wf ha, VOut.refl_right hE hC hρ.wf ha⟩
  -- the codomain of `B` at related arguments has one relation, which is that of `B₂`
  have hcodB : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k),
      TRen E Θ Δ ρ → PA Θ ρ a a' →
        TyB E (lev l₂) Θ (cod B ρ a) (PB Θ ρ a) ∧ TyB E (lev l₂) Θ (cod B₂ ρ a') (PB Θ ρ a) := by
    intro k Θ ρ a a' hρ ha
    obtain ⟨R, h1, h2⟩ := (hcod Θ ρ a a' hρ ha).2.at_id hρ.wf
    have hR : ∀ t t', R t t' ↔ PB Θ ρ a t t' := fun t t' =>
      ⟨fun h => ⟨_, R, h1, h⟩, fun ⟨K, Q, g1, g2⟩ => (TyB.det hE hC g1 h1 hρ.wf t t').1 g2⟩
    exact ⟨h1.congr hR, h2.congr hR⟩
  have hresp : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k),
      TRen E Θ Δ ρ → PA Θ ρ a a' → ∀ t t', PB Θ ρ a t t' ↔ PB Θ ρ a' t t' := by
    intro k Θ ρ a a' hρ ha t t'
    have g1 := hcodB Θ ρ a a' hρ ha
    have g2 := hcodB Θ ρ a' a' hρ (hPA_refl Θ ρ a a' hρ ha).2
    exact TyB.det hE hC g1.2 g2.2 hρ.wf t t'
  refine ⟨fun f f' => E[Δ] ⊢ f ≡ f' : .forallE A B ∧ ∀ {k : Nat} (Θ : Ctx ζ 0 0 k)
      (ρ : Ren m k) (a a' : Expr ζ 0 k), TRen E Θ Δ ρ → PA Θ ρ a a' →
        PB Θ ρ a (.app (ren ρ f) a) (.app (ren ρ f') a'), ?_, ?_, fun f f' => ?_⟩
  · rw [TyB_eq]
    refine .pi PA PB hl hpi.left .refl hAA.left hBB.left (fun Θ ρ hρ => ?_)
      (fun Θ ρ a a' hρ ha => ?_) hresp fun _ _ => Iff.rfl
    · have := TyB.cumul hle.1 (hdomB Θ ρ hρ).1; rwa [TyB_eq] at this
    · have := TyB.cumul hle.2 (hcodB Θ ρ a a' hρ ha).1; rwa [TyB_eq] at this
  · rw [TyB_eq]
    refine .pi PA PB hl hpi.right .refl hAA.right hB₂.right (fun Θ ρ hρ => ?_)
      (fun Θ ρ a a' hρ ha => ?_) hresp fun _ _ => and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl
    · have := TyB.cumul hle.1 (hdomB Θ ρ hρ).2; rwa [TyB_eq] at this
    · have := TyB.cumul hle.2 (hcodB Θ ρ a a hρ (hPA_refl Θ ρ a a' hρ ha).1).2
      rwa [TyB_eq] at this
  · refine and_congr Iff.rfl ⟨fun H _ => fun Θ ρ a a' hρ ha => ?_, fun H _ Θ ρ a a' hρ ha => ?_⟩
    · obtain ⟨K, R, g1, g2⟩ := H Θ ρ a a' hρ ha
      exact VOut.of_univ hE hC hρ.wf (hcod Θ ρ a a' hρ ha).2 g1 g2
    · obtain ⟨K, R, g1, _, g3⟩ := H hl Θ ρ a a' hρ ha
      exact ⟨K, R, g1, g3⟩

/-- Application of related functions to related arguments. -/
theorem TyB.app_rel (hΔ : E[Δ] ⊢ ok) {K K' K'' : Nat} {A f f' a a' : Expr ζ 0 m}
    {B : Expr ζ 0 (m + 1)} {P Q R : Expr ζ 0 m → Expr ζ 0 m → Prop}
    (h : TyB E K Δ (.forallE A B) P) (hf : P f f') (hA : TyB E K' Δ A Q) (ha : Q a a')
    (hB : TyB E K'' Δ (B.inst a) R) : R (.app f a) (.app f' a') := by
  have haa : E[Δ] ⊢ a ≡ a' : A := TyBU.typed (by rw [TyB_eq] at hA; exact hA) ha
  rw [TyB_eq] at h
  cases h with
  | prop hT hP =>
    obtain ⟨_, hu⟩ := (hP f f').1 hf |>.regular
    obtain ⟨l₁, l₂, hA1, hB2, _⟩ := Defeq.forallE_ty_inv hT
    have hs := sort_uniq hE hΔ (.forallEDF hA1 hB2 hB2) hT
    have h2 := level_imax_eq_zero hs
    subst h2
    have hBa : E[Δ] ⊢ B.inst a : .prop := hB2.substitution (SubstWF.inst hΔ haa.left)
    rw [TyB.prop_inv hE hC hB hΔ hBa]
    exact app_congr ((hP f f').1 hf) haa
  | ne _ _ hT he _ =>
    have := WhNf.det hC (.forallE _ _) (.ne he) .refl hT
    subst this; cases he
  | univ l' hl' _ hT _ =>
    have := WhNf.det hC (.forallE _ _) (.sort l') .refl hT
    cases this
  | pi PA PB hl hT hTp hA' hB' hdom hcod hresp hP =>
    have := WhNf.det hC (.forallE _ _) (.forallE _ _) .refl hTp
    simp only [Expr.forallE.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    have hdA : TyB E K Δ A (PA Δ Ren.id) := by
      have := hdom Δ Ren.id (TRen.id hΔ); rw [ren_id_eq] at this; rw [TyB_eq]; exact this
    have ha' : PA Δ Ren.id a a' := (TyB.det hE hC hA hdA hΔ a a').1 ha
    have hc : TyB E K Δ (B.inst a) (PB Δ Ren.id a) := by
      have := hcod Δ Ren.id a a' (TRen.id hΔ) ha'; rw [cod_id] at this; rw [TyB_eq]; exact this
    have r := ((hP f f').1 hf).2 Δ Ren.id a a' (TRen.id hΔ) ha'
    rw [ren_id_eq, ren_id_eq] at r
    exact (TyB.det hE hC hc hB hΔ _ _).1 r

/-- Extensionality: a function whose applications reduce to those of a related function is
related. -/
theorem TyB.ext {K : Nat} {A L f f' : Expr ζ 0 m} {B : Expr ζ 0 (m + 1)}
    {P : Expr ζ 0 m → Expr ζ 0 m → Prop} (h : TyB E K Δ (.forallE A B) P)
    (hL : E[Δ] ⊢ L ≡ f : .forallE A B)
    (hred : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a : Expr ζ 0 k), TRen E Θ Δ ρ →
      E ⊢ .app (ren ρ L) a ⤳* .app (ren ρ f) a) (hf : P f f') : P L f' := by
  rw [TyB_eq] at h
  cases h with
  | prop hT hP => rw [hP] at hf ⊢; exact hL.trans hf
  | ne _ _ hT he _ =>
    have := WhNf.det hC (.forallE _ _) (.ne he) .refl hT
    subst this; cases he
  | univ l' hl' _ hT _ =>
    have := WhNf.det hC (.forallE _ _) (.sort l') .refl hT
    cases this
  | pi PA PB hl hT hTp hA' hB' hdom hcod hresp hP =>
    have := WhNf.det hC (.forallE _ _) (.forallE _ _) .refl hTp
    simp only [Expr.forallE.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [hP] at hf ⊢
    refine ⟨hL.trans hf.1, fun Θ ρ a a' hρ ha => ?_⟩
    have hc := hcod Θ ρ a a' hρ ha
    have haA : E[Θ] ⊢ a : ren ρ A := ((hdom Θ ρ hρ).typed ha).left
    have hLρ : E[Θ] ⊢ ren ρ L : .forallE (ren ρ A) (B.subst (renS ρ).lift) := hρ.defeq hL.left
    exact TyBU.head hE hC (U := fun l _ {_} Γ A A' => UnivB E l Γ A A')
      (fun _ _ _ _ _ _ _ h hred ht => UnivB.head hE hC h hred ht) hc hρ.wf (hred Θ ρ a hρ)
      (app_congr hLρ haA) (hf.2 Θ ρ a a' hρ ha)

end

/-! ## Reduction and typing helpers -/

section
variable {E : Env ζ} {m : Nat} {Δ : Ctx ζ 0 0 m}

theorem VOut.typed_left {T T' e e' : Expr ζ 0 m} (h : VOut E Δ T T' e e') :
    E[Δ] ⊢ e ≡ e' : T := by
  obtain ⟨K, P, h1, _, h3⟩ := h
  exact TyBU.typed (by rw [TyB_eq] at h1; exact h1) h3

theorem VOut.typed_right {T T' e e' : Expr ζ 0 m} (h : VOut E Δ T T' e e') :
    E[Δ] ⊢ e ≡ e' : T' := by
  obtain ⟨K, P, _, h2, h3⟩ := h
  exact TyBU.typed (by rw [TyB_eq] at h2; exact h2) h3

theorem red_beta_ren {k : Nat} (ρ : Ren m k) (X : Expr ζ 0 m) (Y : Expr ζ 0 (m + 1))
    (a : Expr ζ 0 k) : E ⊢ .app (ren ρ (.lam X Y)) a ⤳* cod Y ρ a :=
  .single .beta

theorem eta_red {k : Nat} (ρ : Ren m k) (X f : Expr ζ 0 m) (a : Expr ζ 0 k) :
    E ⊢ .app (ren ρ (.lam X (.app f.wk (.var (Fin.last m))))) a ⤳* .app (ren ρ f) a := by
  have h : cod (.app f.wk (.var (Fin.last m))) ρ a = .app (ren ρ f) a := by
    simp [cod, Expr.inst, Expr.wk_subst_extend]
  rw [← h]
  exact .single .beta

theorem ren_forallE_subst {n k : Nat} (ρ : Ren m k) (σ : Subst ζ 0 n m) (A : Expr ζ 0 n)
    (B : Expr ζ 0 (n + 1)) :
    ren ρ (.forallE (A.subst σ) (B.subst σ.lift)) =
      .forallE (A.subst (σ.comp (renS ρ))) (B.subst (σ.comp (renS ρ)).lift) := by
  rw [ren_forallE, ren_subst, Expr.subst_subst, Subst.lift_comp]

end

/-! ## The fundamental lemma -/

/-- The definitions of the prefix `E₀`, mapped into `E`, are related to themselves at their
types. -/
def DefRelP (E : Env ζ) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as) : Prop :=
  ∀ {k : Nat} (η : Head ζ₀ (.const .def k)) (ls : Fin k → Level 0) {n : Nat}
    (Δ : Ctx ζ 0 0 n), E[Δ] ⊢ ok →
    VOut E Δ ((E.get (η.map p.sigs)).constType{ls}.wkClosed)
      ((E.get (η.map p.sigs)).constType{ls}.wkClosed)
      ((E.get (η.map p.sigs)).defValue{ls}.wkClosed) ((E.get (η.map p.sigs)).defValue{ls}.wkClosed)

section
variable {E₀ : Env ζ₀} {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ) (p : E₀.as ⟶ E.as)
  (hDP : DefRelP E p)
include hE hC hDP

/-- **The fundamental lemma** of the binary relation, for derivations in a prefix of `E`. -/
theorem fundB {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {e₁ e₂ t : Expr ζ₀ 0 n} (d : E₀[Γ] ⊢ e₁ ≡ e₂ : t) :
    ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (σ σ' : Subst ζ 0 n m), SemSubEq E Δ (Γ.map p.sigs) σ σ' →
      VOut E Δ ((t.map p.sigs).subst σ) ((t.map p.sigs).subst σ') ((e₁.map p.sigs).subst σ)
        ((e₂.map p.sigs).subst σ') := by
  induction d with
  | @var n Γ v l _ =>
    intro m Δ σ σ' hs
    have h := hs.var_out v
    rw [Ctx.get_map] at h
    simpa using h
  | symm _ ih =>
    intro m Δ σ σ' hs
    exact (ih Δ σ' σ (hs.symm hE hC)).symm hE hC hs.1
  | trans _ _ ih₁ ih₂ =>
    intro m Δ σ σ' hs
    exact (ih₁ Δ σ σ' hs).trans hE hC hs.1 (ih₂ Δ σ' σ' (hs.refl' hE hC))
  | @sortDF n Γ l =>
    intro m Δ σ σ' hs
    simp only [Expr.map, Expr.subst]
    exact ⟨_, _, tyB_sort (.succ l) (Nat.lt_succ_self _), tyB_sort (.succ l) (Nat.lt_succ_self _),
      .sortDF, univB_sort l, neCompat_whnf (.sort l) (.sort l) (fun h => by cases h)
        (fun h => by cases h)⟩
  | @constDF n nlevels kind Γ η ls l htype ih =>
    intro m Δ σ σ' hs
    have hT := ih Δ σ σ' hs
    rw [map_constType] at hT ⊢
    simp only [Expr.map, Expr.subst, Expr.wkClosed_subst] at hT ⊢
    obtain ⟨hTT, hU, _⟩ := VOut.sort_inv hE hC hs.1 hT
    obtain ⟨P, hP, _⟩ := hU.at_id hs.1
    have hc : E[Δ] ⊢ .const (η.map p.sigs) ls : (E.get (η.map p.sigs)).constType{ls}.wkClosed :=
      .constDF hTT.left
    cases kind with
    | «axiom» => exact (hC.not_axiom (η.map p.sigs)).elim
    | «opaque» =>
      exact ⟨_, P, hP, hP, TyB.reflect hE hC hP hs.1 hc ⟨_, _, .refl, .refl, .opaque _ _⟩⟩
    | «def» =>
      have hv := hDP η ls Δ hs.1
      exact VOut.head2 hE hC hs.1 hv (.single .delta) hc (.single .delta) hc
  | indDF => exact (hC.not_ind (‹Head ζ₀ (.inductive _)›.map p.sigs)).elim
  | ctorDF => exact (hC.not_ind (‹Head ζ₀ (.inductive _)›.map p.sigs)).elim
  | recrDF => exact (hC.not_ind (‹Head ζ₀ (.inductive _)›.map p.sigs)).elim
  | etaStruct => exact (hC.not_ind (‹Head ζ₀ (.inductive _)›.map p.sigs)).elim
  | iota => exact (hC.not_ind (‹Head ζ₀ (.inductive _)›.map p.sigs)).elim
  | quotDF => exact (hC.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotMkDF => exact (hC.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotLiftDF => exact (hC.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotIndDF => exact (hC.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotIota => exact (hC.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | appDF ht ht' hf ha hres iht iht' ihf iha ihres =>
    intro m Δ σ σ' hs
    have hf' := ihf Δ σ σ' hs
    have ha' := iha Δ σ σ' hs
    have hr := VOut.left_refl hE hC hs.1 (ihres Δ σ σ' hs) (ihres Δ σ' σ' (hs.refl' hE hC))
    simp only [Expr.map, Expr.subst, Expr.map_inst, Expr.inst_subst] at hf' ha' hr ⊢
    obtain ⟨_, hU, _⟩ := VOut.sort_inv hE hC hs.1 hr
    obtain ⟨R, hR, hR'⟩ := hU.at_id hs.1
    obtain ⟨K, P, hP, _, hfP⟩ := hf'
    obtain ⟨K', Q, hQ, _, haQ⟩ := ha'
    exact ⟨_, R, hR, hR', TyB.app_rel hE hC hs.1 hP hfP hQ haQ hR⟩
  | @lamDF n Γ l₁ l₂ t₁ t₂ e₁' e₂' t' ht ht'₁ ht'₂ he₁ he₂ iht iht'₁ _ ihe₁ _ =>
    intro m Δ σ σ' hs
    have hd := iht Δ σ σ' hs
    have hdd := VOut.left_refl hE hC hs.1 hd (iht Δ σ' σ' (hs.refl' hE hC))
    simp only [Expr.map, Expr.subst] at hd hdd
    obtain ⟨hd1, _, _⟩ := VOut.sort_inv hE hC hs.1 hd
    obtain ⟨hdd1, hddU, _⟩ := VOut.sort_inv hE hC hs.1 hdd
    have hsl := hs.lift hE hC hdd1 hddU
    have hB := iht'₁ _ _ _ hsl
    simp only [Expr.map, Expr.subst] at hB
    obtain ⟨hB1, _, _⟩ := VOut.sort_inv hE hC hsl.1 hB
    have he := ihe₁ _ _ _ hsl
    -- the extension of the renamed substitutions by related arguments
    have hext : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k),
        TRen E Θ Δ ρ → VOut E Θ (ren ρ ((t₁.map p.sigs).subst σ))
          (ren ρ ((t₁.map p.sigs).subst σ')) a a' →
        SemSubEq E Θ ((Γ.map p.sigs).snoc (t₁.map p.sigs)) ((σ.comp (renS ρ)).extend a)
          ((σ'.comp (renS ρ)).extend a') := by
      intro k Θ ρ a a' hρ ha
      have hA := hρ.defeq hdd1
      have hU := hddU.mono hρ
      rw [ren_subst, ren_subst] at hA hU ha
      simp only [ren_sort] at hA
      exact (hs.mono hE hC hρ).extend hA hU ha
    have hcod : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k),
        TRen E Θ Δ ρ → VOut E Θ (ren ρ ((t₁.map p.sigs).subst σ))
          (ren ρ ((t₁.map p.sigs).subst σ')) a a' →
        E[Θ] ⊢ cod ((t'.map p.sigs).subst σ.lift) ρ a ≡
          cod ((t'.map p.sigs).subst σ'.lift) ρ a' : .sort l₂ ∧
        UnivB E l₂ Θ (cod ((t'.map p.sigs).subst σ.lift) ρ a)
          (cod ((t'.map p.sigs).subst σ'.lift) ρ a') := by
      intro k Θ ρ a a' hρ ha
      have h := iht'₁ _ _ _ (hext Θ ρ a a' hρ ha)
      simp only [Expr.map, Expr.subst] at h
      rw [cod_subst, cod_subst]
      obtain ⟨h1, h2, _⟩ := VOut.sort_inv hE hC hρ.wf h
      exact ⟨h1, h2⟩
    obtain ⟨P, hP1, hP2, hPiff⟩ := pi_pair hE hC hdd1 hddU hB1 hcod
    have D := ((Defeq.lamDF ht ht'₁ ht'₂ he₁ he₂).map p).substitution hs.substWF
    have D' := ((Defeq.lamDF ht ht'₁ ht'₂ he₁ he₂).map p).substitution hs.substWF'
    simp only [Expr.map, Expr.subst] at D D' ⊢
    refine ⟨_, P, hP1, hP2, (hPiff _ _).2 ⟨?_, fun _ _ Θ ρ a a' hρ ha => ?_⟩⟩
    · have he1 := he.typed_left
      exact Defeq.lamDF hd1 hB1.left (Defeq.snocConv hd1 hB1.left) he1 (Defeq.snocConv hd1 he1)
    · have hee := ihe₁ _ _ _ (hext Θ ρ a a' hρ ha)
      simp only [← cod_subst] at hee
      refine VOut.head2 hE hC hρ.wf hee (red_beta_ren ρ _ _ a) ?_ (red_beta_ren ρ _ _ a') ?_
      · exact app_congr (hρ.defeq D.left) ha.typed_left.left
      · exact app_congr (hρ.defeq D'.right) ha.typed_right.right
  | @forallEDF n Γ l₁ l₂ t₁ t₂ t₁' t₂' ht ht'₁ ht'₂ iht iht'₁ _ =>
    intro m Δ σ σ' hs
    -- a pair of Π-types at every pair of related substitutions
    have piAt : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (τ τ' : Subst ζ 0 n k),
        SemSubEq E Θ (Γ.map p.sigs) τ τ' →
        E[Θ] ⊢ .forallE ((t₁.map p.sigs).subst τ) ((t₁'.map p.sigs).subst τ.lift) ≡
          .forallE ((t₂.map p.sigs).subst τ') ((t₂'.map p.sigs).subst τ'.lift) :
            .sort (.imax l₁ l₂) ∧
        ∃ P, TyB E (lev (.imax l₁ l₂)) Θ
            (.forallE ((t₁.map p.sigs).subst τ) ((t₁'.map p.sigs).subst τ.lift)) P ∧
          TyB E (lev (.imax l₁ l₂)) Θ
            (.forallE ((t₂.map p.sigs).subst τ') ((t₂'.map p.sigs).subst τ'.lift)) P := by
      intro k Θ τ τ' ht
      have hd := iht Θ τ τ' ht
      have hdd := VOut.left_refl hE hC ht.1 hd (iht Θ τ' τ' (ht.refl' hE hC))
      simp only [Expr.map, Expr.subst] at hd hdd
      obtain ⟨hd1, hdU, _⟩ := VOut.sort_inv hE hC ht.1 hd
      obtain ⟨hdd1, hddU, _⟩ := VOut.sort_inv hE hC ht.1 hdd
      have hsl := ht.lift hE hC hdd1 hddU
      have hB := iht'₁ _ _ _ hsl
      simp only [Expr.map, Expr.subst] at hB
      obtain ⟨hB1, _, _⟩ := VOut.sort_inv hE hC hsl.1 hB
      have hcod : ∀ {j : Nat} (Ξ : Ctx ζ 0 0 j) (ρ : Ren k j) (a a' : Expr ζ 0 j),
          TRen E Ξ Θ ρ → VOut E Ξ (ren ρ ((t₁.map p.sigs).subst τ))
            (ren ρ ((t₂.map p.sigs).subst τ')) a a' →
          E[Ξ] ⊢ cod ((t₁'.map p.sigs).subst τ.lift) ρ a ≡
            cod ((t₂'.map p.sigs).subst τ'.lift) ρ a' : .sort l₂ ∧
          UnivB E l₂ Ξ (cod ((t₁'.map p.sigs).subst τ.lift) ρ a)
            (cod ((t₂'.map p.sigs).subst τ'.lift) ρ a') := by
        intro j Ξ ρ a a' hρ ha
        obtain ⟨K, Q, q1, _, q3⟩ := ha
        have ha' := VOut.of_univ hE hC hρ.wf (hddU.mono hρ) q1 q3
        have hA := hρ.defeq hdd1
        have hU := hddU.mono hρ
        rw [ren_subst, ren_subst] at hA hU ha'
        simp only [ren_sort] at hA
        have h := iht'₁ _ _ _ ((ht.mono hE hC hρ).extend hA hU ha')
        simp only [Expr.map, Expr.subst] at h
        rw [cod_subst, cod_subst]
        obtain ⟨h1, h2, _⟩ := VOut.sort_inv hE hC hρ.wf h
        exact ⟨h1, h2⟩
      obtain ⟨P, hP1, hP2, _⟩ := pi_pair hE hC hd1 hdU hB1 hcod
      exact ⟨.forallEDF hd1 hB1 (Defeq.snocConv hd1 hB1), P, hP1, hP2⟩
    simp only [Expr.map, Expr.subst]
    refine ⟨_, _, tyB_sort (.imax l₁ l₂) (Nat.lt_succ_self _),
      tyB_sort (.imax l₁ l₂) (Nat.lt_succ_self _), (piAt Δ σ σ' hs).1, fun k Θ ρ hρ => ?_,
      neCompat_whnf (.forallE _ _) (.forallE _ _) (fun h => by cases h) (fun h => by cases h)⟩
    rw [ren_forallE_subst, ren_forallE_subst]
    exact (piAt Θ _ _ (hs.mono hE hC hρ)).2
  | defeqDF ht _ iht ihe =>
    intro m Δ σ σ' hs
    have h1 := iht Δ σ σ' hs
    have h2 := iht Δ σ σ (hs.refl hE hC)
    have he := ihe Δ σ σ' hs
    simp only [Expr.map, Expr.subst] at h1 h2
    obtain ⟨_, hU1, _⟩ := VOut.sort_inv hE hC hs.1 h1
    obtain ⟨_, hU2, _⟩ := VOut.sort_inv hE hC hs.1 h2
    obtain ⟨R, g1, g2⟩ := hU1.at_id hs.1
    obtain ⟨R', f1, f2⟩ := hU2.at_id hs.1
    obtain ⟨K, Q, q1, _, q3⟩ := he
    have e1 := TyB.det_eq hE hC f1 g1 hs.1
    have e2 := TyB.det_eq hE hC q1 g1 hs.1
    subst e1 e2
    exact ⟨_, Q, f2, g2, q3⟩
  | beta ht ht' he' he htype hbody _ _ _ _ _ ihbody =>
    intro m Δ σ σ' hs
    have hb := ihbody Δ σ σ' hs
    have D := ((Defeq.beta ht ht' he' he htype hbody).map p).substitution hs.substWF
    refine VOut.head_left hE hC hs.1 hb ?_ D.left
    simp only [Expr.map, Expr.subst, Expr.map_inst, Expr.inst_subst]
    exact .single .beta
  | zeta ht hv hr hbody _ _ _ ihbody =>
    intro m Δ σ σ' hs
    have hb := ihbody Δ σ σ' hs
    have D := ((Defeq.zeta ht hv hr hbody).map p).substitution hs.substWF
    refine VOut.head_left hE hC hs.1 hb ?_ D.left
    simp only [Expr.map, Expr.subst, Expr.map_inst, Expr.inst_subst]
    exact .single .zeta
  | eta ht ht' htw hew he _ _ _ _ ihe =>
    intro m Δ σ σ' hs
    have h := ihe Δ σ σ' hs
    have D := ((Defeq.eta ht ht' htw hew he).map p).substitution hs.substWF
    simp only [Expr.map, Expr.subst, Expr.map_wk, Expr.wk_subst_lift, Subst.lift_last] at h D ⊢
    obtain ⟨K, P, h1, h2, h3⟩ := h
    exact ⟨K, P, h1, h2, TyB.ext hE hC h1 D (fun Θ ρ a _ => eta_red ρ _ _ a) h3⟩
  | proofIrrel hp h₁ h₂ ihp _ _ =>
    intro m Δ σ σ' hs
    have hpp := ihp Δ σ σ' hs
    simp only [Expr.map, Expr.subst] at hpp
    obtain ⟨hpd, hU, _⟩ := VOut.sort_inv hE hC hs.1 hpp
    obtain ⟨R, g1, g2⟩ := hU.at_id hs.1
    have k1 := (h₁.map p).substitution hs.substWF
    have k2 := (h₂.map p).substitution hs.substWF'
    have k2' := (TypeEq.ofDefEq hpd).symm.conv k2
    refine ⟨_, R, g1, g2, (TyB.prop_inv hE hC g1 hs.1 hpd.left _ _).2 ?_⟩
    exact .proofIrrel hpd.left k1 k2'
  | delta htype hval _ _ =>
    intro m Δ σ σ' hs
    have D := ((Defeq.delta htype hval).map p).substitution hs.substWF
    rw [map_constType, map_defValue] at D ⊢
    simp only [Expr.map, Expr.subst, Expr.wkClosed_subst] at D ⊢
    exact VOut.head_left hE hC hs.1 (hDP _ _ Δ hs.1) (.single .delta) D.left

end

/-! ## Definitions, the identity substitution -/

section
variable {E : Env ζ}

/-- Every definition of every prefix, mapped into `E`, is related to itself at its type: by
strong induction on the length of the prefix (`EnvWF.def_spec` types the value in a shorter
prefix). -/
theorem defRelP (hE : EnvWF E) (hC : CoreSigs ζ) (N : Nat) :
    ∀ {ζ₀ : Sigs} (E₀ : Env ζ₀) (pre : E₀.as ⟶ E.as), ζ₀.length ≤ N → DefRelP E pre := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ζ₀ E₀ pre hN k η ls n Δ hΔ
    obtain ⟨ζ₂, E₂, pre₂, t, e, hlen, he, hget⟩ := EnvWF.def_spec (hE.comap pre) pre η
    have ih' : DefRelP E (pre₂ ≫ pre) := ih ζ₂.length (by omega) E₂ (pre₂ ≫ pre) le_rfl
    have h := fundB hE hC (pre₂ ≫ pre) ih' (he.instLevel ls) Δ (fun v => v.elim0)
      (fun v => v.elim0) ⟨hΔ, fun v => v.elim0⟩
    rw [hget]
    simp only [closed_subst, Expr.map_instL] at h
    exact h

theorem defRel (hE : EnvWF E) (hC : CoreSigs ζ) : DefRelP E (𝟙 E.as) :=
  defRelP hE hC ζ.length E (𝟙 E.as) le_rfl

theorem expr_map_refl {n : Nat} (e : Expr ζ 0 n) : e.map (𝟙 ζ) = e :=
  (Expr.functor 0 n).map_id_apply ζ e

theorem ctx_map_refl {n : Nat} (Γ : Ctx ζ 0 0 n) : Γ.map (𝟙 ζ) = Γ :=
  (Ctx.functor 0 0 n).map_id_apply ζ Γ

/-- The fundamental lemma over `E`. -/
theorem fundE (hE : EnvWF E) (hC : CoreSigs ζ) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {e₁ e₂ t : Expr ζ 0 n} (d : E[Γ] ⊢ e₁ ≡ e₂ : t) {m : Nat} (Δ : Ctx ζ 0 0 m)
    (σ σ' : Subst ζ 0 n m) (hs : SemSubEq E Δ Γ σ σ') :
    VOut E Δ (t.subst σ) (t.subst σ') (e₁.subst σ) (e₂.subst σ') := by
  have hid : (𝟙 E.as : E.as ⟶ E.as).sigs = 𝟙 ζ := rfl
  have h := fundB hE hC (𝟙 E.as) (defRel hE hC) d Δ σ σ' (by rw [hid, ctx_map_refl]; exact hs)
  simpa only [hid, expr_map_refl] using h

/-- The identity substitution of a well-formed context is related to itself. -/
theorem SemSubEq.id (hE : EnvWF E) (hC : CoreSigs ζ) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) : SemSubEq E Γ Γ Subst.id Subst.id := by
  induction hΓ with
  | nil => exact ⟨.nil, fun v => v.elim0⟩
  | @snoc n Γ A hΓ' hA ih =>
    obtain ⟨u, hu⟩ := hA
    have hT := fundE hE hC hu Γ _ _ ih
    simp only [Expr.subst] at hT
    obtain ⟨hd, hU, _⟩ := VOut.sort_inv hE hC ih.1 hT
    have hl := ih.lift hE hC hd hU
    simpa using hl

/-- At the identity substitution: `≡` terms of a well-formed context are related. -/
theorem fundId (hE : EnvWF E) (hC : CoreSigs ζ) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {e₁ e₂ t : Expr ζ 0 n} (d : E[Γ] ⊢ e₁ ≡ e₂ : t) : VOut E Γ t t e₁ e₂ := by
  simpa using fundE hE hC d Γ _ _ (SemSubEq.id hE hC hΓ)

end

end NaturalModel.Norm
