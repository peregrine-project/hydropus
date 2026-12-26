import NaturalModel.Norm.Norm2Closure
import MetaleanExt.Compat.Typing.Inversion
import NaturalModel.Norm.Norm2Eta

/-!
# Transfer of the relation along co-reducible terms

`y` co-reduces with `x` (`CoRed`) when every weak-head normal form of `x` is reached by `y`, or
both reach neutrals and a self-comparable neutral of `x` is comparable to that of `y`. The
relations of `TyB2U` only look at elements through their weak-head normal forms (constructors,
neutral spines) and, at Π-types and structures, through applications and projections. So for a
Kripke family of co-reducible pairs closed under renamings, applications and projections
(`CoRedFam`), `P z x` and `x ≡ y` give `P z y` (`TyB2U.coRed`, by induction on the relation; the
universe case through the type-level version `TyB2U.coRedTy`). This is the transfer that
projections taken with convertible parameters, or a stuck recursor with a selector minor and the
corresponding projection, need: both members of such a pair reduce in
lockstep.
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs} {E : Env ζ}

/-- `y` co-reduces with `x`: every weak-head normal form of `x` is one of `y`, or both reach
neutrals, comparable when the neutral of `x` is comparable to itself. -/
def CoRed (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (x y : Expr ζ 0 n) : Prop :=
  ∀ w, E ⊢ x ⤳ₓ* w → WhnfX E w → ∃ w', E ⊢ y ⤳ₓ* w' ∧
    (w' = w ∨ IsNeX E w ∧ IsNeX E w' ∧ (NeEqX E Γ w w → NeEqX E Γ w w'))

/-- A Kripke family of co-reducible pairs, closed under typed renamings, applications and the
projections of structures of blocks of level other than `0`. -/
structure CoRedFam (E : Env ζ)
    (R : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop) : Prop where
  coRed : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {x y : Expr ζ 0 n}, E[Γ] ⊢ ok → R Γ x y →
    CoRed E Γ x y
  rename : ∀ {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m} {x y : Expr ζ 0 n},
    TRen E Δ Γ ρ → R Γ x y → R Δ (ren ρ x) (ren ρ y)
  app : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {x y a A : Expr ζ 0 n}, R Γ x y →
    E[Γ] ⊢ .app x a ≡ .app y a : A → R Γ (.app x a) (.app y a)
  proj : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : (E.get η).block.IsStructure s c)
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    (f : Fin (ι.ctors s c).nfields) {x y : Expr ζ 0 n}, (E.get η).block.level{ls} ≠ .zero →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ x ≡ y : .ind η s ls ps h.indices →
    R Γ x y → R Γ (h.projTerm η ls ps f x) (h.projTerm η ls ps f y)

section
variable {n : Nat} {Γ : Ctx ζ 0 0 n}

/-- A comparable pair of neutrals makes its right side comparable to itself. -/
theorem NeEqX.self_right (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e e' : Expr ζ 0 n}
    (h : NeEqX E Γ e e') : NeEqX E Γ e' e' :=
  h.symm.trans hE hΓ h

/-- Co-reduction at a weak-head normal form that is not neutral: the same normal form. -/
theorem CoRed.whnf {x y w : Expr ζ 0 n} (h : CoRed E Γ x y) (hx : E ⊢ x ⤳ₓ* w)
    (hw : WhnfX E w) (hn : ¬ IsNeX E w) : E ⊢ y ⤳ₓ* w := by
  obtain ⟨w', hy, rfl | ⟨hne, -, -⟩⟩ := h w hx hw
  · exact hy
  · exact (hn hne).elim

/-- Co-reduction at a comparable neutral. -/
theorem CoRed.neEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {x y e e' : Expr ζ 0 n} (h : CoRed E Γ x y)
    (hx : E ⊢ x ⤳ₓ* e') (hne : NeEqX E Γ e e') : ∃ w', E ⊢ y ⤳ₓ* w' ∧ NeEqX E Γ e w' := by
  obtain ⟨w', hy, rfl | ⟨-, -, himp⟩⟩ := h e' hx (.ne hne.isNe.2)
  · exact ⟨_, hy, hne⟩
  · exact ⟨w', hy, hne.trans hE hΓ (himp (hne.self_right hE hΓ))⟩

theorem NeRX.coRed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {z x y : Expr ζ 0 n} (h : NeRX E Γ z x)
    (hc : CoRed E Γ x y) : NeRX E Γ z y := by
  obtain ⟨e, e', hz, hx, hne⟩ := h
  obtain ⟨w', hy, hne'⟩ := hc.neEq hE hΓ hx hne
  exact ⟨e, w', hz, hy, hne'⟩

theorem NeCompat2.coRed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {A x y : Expr ζ 0 n}
    (h : NeCompat2 E Γ A x) (hc : CoRed E Γ x y) : NeCompat2 E Γ A y := by
  obtain ⟨w, wx, hA, hwA, hx, hwx, himp⟩ := h
  obtain ⟨w', hy, rfl | ⟨hn, hn', hself⟩⟩ := hc wx hx hwx
  · exact ⟨w, w', hA, hwA, hy, hwx, himp⟩
  · have e1 : NeEqX E Γ w wx := himp (.inr hn)
    have e2 := hself (e1.self_right hE hΓ)
    exact ⟨w, w', hA, hwA, hy, .ne hn', fun _ => e1.trans hE hΓ e2⟩

end

/-! ## Reduction under application and projection frames -/

section
variable {n : Nat}

/-- A step of an application whose head is not a weak-head normal form is a step of the head. -/
theorem WHRedX.app_of_not_whnf {f a u : Expr ζ 0 n} (h : E ⊢ .app f a ⤳ₓ u)
    (hf : ¬ WhnfX E f) : ∃ f', E ⊢ f ⤳ₓ f' ∧ u = .app f' a := by
  rcases WHRedX.app_inv h with h | ⟨t, b, rfl, rfl⟩
  · exact h
  · exact (hf (.lam _ _)).elim

/-- A step of a recursor that η does not reduce, whose major is not a weak-head normal form, is a
step of the major. -/
theorem WHRedX.recr_of_not_whnf {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj u : Expr ζ 0 n}
    (hst : StuckMin E η s ls mins) (h : E ⊢ .recr η s ls l ps ms mins is maj ⤳ₓ u)
    (hm : ¬ WhnfX E maj) : ∃ maj', E ⊢ maj ⤳ₓ maj' ∧ u = .recr η s ls l ps ms mins is maj' := by
  rcases WHRedX.recr_inv h with ⟨maj', -, hm', rfl⟩ | ⟨c, ls₂, ps₂, fds, recFds, rfl, -⟩ |
      ⟨c, hs, hsel, -, -⟩
  · exact ⟨maj', hm', rfl⟩
  · exact (hm (.ctor _ _ _ _ _ _ _)).elim
  · exact (hsel (hst c hs)).elim

/-- **A weak-head normal form of an application is reached through one of its head.** -/
theorem WHRedXS.app_whnf {f a W : Expr ζ 0 n} (h : E ⊢ .app f a ⤳ₓ* W) (hW : WhnfX E W) :
    ∃ w, E ⊢ f ⤳ₓ* w ∧ WhnfX E w ∧ E ⊢ .app w a ⤳ₓ* W := by
  generalize hx : Expr.app f a = x at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing f with
  | refl =>
    subst hx
    cases hW with
    | ne hn => cases hn with | app _ hf => exact ⟨f, .refl, .ne hf, .refl⟩
  | head hstep hrest ih =>
    subst hx
    by_cases hf : WhnfX E f
    · exact ⟨f, .refl, hf, .head hstep hrest⟩
    · obtain ⟨f', hf', rfl⟩ := WHRedX.app_of_not_whnf hstep hf
      obtain ⟨w, h1, h2, h3⟩ := ih rfl
      exact ⟨w, .head hf' h1, h2, h3⟩

/-- **A weak-head normal form of a recursor that η does not reduce is reached through one of its
major.** -/
theorem WHRedXS.recr_whnf {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj W : Expr ζ 0 n}
    (hst : StuckMin E η s ls mins) (hc : 0 < ι.nctors s)
    (h : E ⊢ .recr η s ls l ps ms mins is maj ⤳ₓ* W) (hW : WhnfX E W) :
    ∃ w, E ⊢ maj ⤳ₓ* w ∧ WhnfX E w ∧ E ⊢ .recr η s ls l ps ms mins is w ⤳ₓ* W := by
  generalize hx : Expr.recr η s ls l ps ms mins is maj = x at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing maj with
  | refl =>
    subst hx
    cases hW with
    | ne hn =>
      cases hn with
      | recr _ _ _ _ _ _ _ _ hm => exact ⟨maj, .refl, .ne hm, .refl⟩
      | recrE _ _ _ _ _ _ _ _ _ h0 => exact absurd hc (by omega)
  | head hstep hrest ih =>
    subst hx
    by_cases hm : WhnfX E maj
    · exact ⟨maj, .refl, hm, .head hstep hrest⟩
    · obtain ⟨maj', hm', rfl⟩ := WHRedX.recr_of_not_whnf hst hstep hm
      obtain ⟨w, h1, h2, h3⟩ := ih rfl
      exact ⟨w, .head hm' h1, h2, h3⟩

end

/-! ## The components of projections taken with convertible parameters -/

/-- The motives and minors of a projection under a substitution. -/
theorem projection_components_subst {ζ : Sigs} {ℓ n m : Nat} {ι : IndSig} {I : Inductive ζ ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : I.IsStructure s c) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin (ι.ctors s c).nfields) (σ : Subst ζ ℓ n m) :
    (∀ o, (h.projectionMotives η ls ps f o).subst σ =
      h.projectionMotives η ls (fun p => (ps p).subst σ) f o) ∧
    ∀ o c', (h.projectionCases η ls ps f (h.projectionMotives η ls ps f) o c').subst σ =
      h.projectionCases η ls (fun p => (ps p).subst σ) f
        (h.projectionMotives η ls (fun p => (ps p).subst σ) f) o c' := by
  have he := h.projTerm_subst η ls ps f (.sort .zero) σ
  rw [Inductive.IsStructure.projTerm_eq_recr, Inductive.IsStructure.projTerm_eq_recr] at he
  injection he with _ _ _ _ _ _ _ hms hmins
  exact ⟨fun o => congrFun hms o, fun o c' => congrFun (congrFun hmins o) c'⟩

/-- **The motives and minors of projections taken with convertible substitution instances of
parameters are convertible** (as Metalean's `projTerm_substCongr` for the projections). -/
theorem projection_components_substCongr (hE : EnvWF E) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (h : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0} {n : Nat}
    {Γ : Ctx ζ 0 0 n} {ps : Fin ι.nparams → Expr ζ 0 n} (f : Fin (ι.ctors s c).nfields)
    {m : Nat} {Δ : Ctx ζ 0 0 m} {β₁ β₂ : Subst ζ 0 n m} {maj : Expr ζ 0 m}
    (hΓ : E[Γ] ⊢ ok) (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hβ : E[Δ] ⊢ β₁ ≡ β₂ ⊣ Γ)
    (hmaj : E[Δ] ⊢ maj : .ind η s ls (fun p => (ps p).subst β₁) h.indices) :
    (∀ o, ∃ A, E[Δ] ⊢ h.projectionMotives η ls (fun p => (ps p).subst β₁) f o ≡
      h.projectionMotives η ls (fun p => (ps p).subst β₂) f o : A) ∧
    ∀ o c', ∃ A, E[Δ] ⊢
      h.projectionCases η ls (fun p => (ps p).subst β₁) f
        (h.projectionMotives η ls (fun p => (ps p).subst β₁) f) o c' ≡
      h.projectionCases η ls (fun p => (ps p).subst β₂) f
        (h.projectionMotives η ls (fun p => (ps p).subst β₂) f) o c' : A := by
  have hB := (hE.entryWF η).block
  have hΓ' : E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ ok := hΓ.snoc ⟨_, h.indType hps⟩
  have hξ : E[Δ] ⊢ β₁.extend maj ≡ β₂.extend maj ⊣ Γ.snoc (.ind η s ls ps h.indices) := by
    refine hβ.extend ?_
    rw [Expr.subst, h.indices_eq fun i => Expr.subst β₁ (h.indices i)]
    exact hmaj
  have hgen := h.projTerm_generic hB f hΓ hps
  rw [Inductive.IsStructure.projTerm_eq_recr] at hgen
  obtain ⟨_, _, _, _, _, _, _, hms, hmins, _, _, _, _⟩ := Defeq.recr_inv hgen
  have e₁ := projection_components_subst h η ls (fun p => (ps p).wk) f (β₁.extend maj)
  have e₂ := projection_components_subst h η ls (fun p => (ps p).wk) f (β₂.extend maj)
  have hw : ∀ β : Subst ζ 0 n m, (fun p => ((ps p).wk).subst (β.extend maj)) =
      fun p => (ps p).subst β := fun β => funext fun p => Expr.wk_subst_extend β (ps p) maj
  refine ⟨fun o => ?_, fun o c' => ?_⟩
  · have := Defeq.substitution_congr hΓ' hξ (hms o).right
    rw [e₁.1 o, e₂.1 o, hw, hw] at this
    exact ⟨_, this⟩
  · have := Defeq.substitution_congr hΓ' hξ (hmins o c').right
    rw [e₁.2 o c', e₂.2 o c', hw, hw] at this
    exact ⟨_, this⟩

/-- **The motives and minors of projections taken with convertible parameters are
convertible.** -/
theorem projection_components_congr (hE : EnvWF E) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (h : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0} {n : Nat}
    {Γ : Ctx ζ 0 0 n} {ps₁ ps₂ : Fin ι.nparams → Expr ζ 0 n} (f : Fin (ι.ctors s c).nfields)
    {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps₁ h.indices) :
    (∀ o, ∃ A, E[Γ] ⊢ h.projectionMotives η ls ps₁ f o ≡ h.projectionMotives η ls ps₂ f o : A) ∧
    ∀ o c', ∃ A, E[Γ] ⊢ h.projectionCases η ls ps₁ f (h.projectionMotives η ls ps₁ f) o c' ≡
      h.projectionCases η ls ps₂ f (h.projectionMotives η ls ps₂ f) o c' : A := by
  have hB := (hE.entryWF η).block
  have hparams := hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓ₀ : E[(E.get η).block.params{ls}] ⊢ ok := by
    simpa using hparams.appendCtxWF (Γ := .nil) .nil
  have hgeneric : ∀ p : Fin ι.nparams,
      E[(E.get η).block.params{ls}] ⊢ Expr.var p :
        (E.get η).block.paramType ls (Subst.id : Subst ζ 0 ι.nparams ι.nparams) p := by
    intro p
    have hvar := hΓ₀.var p
    rw [← Ctx.get_instL] at hvar
    rw [← Inductive.paramType_eq_get_subst, Expr.subst_id]
    exact hvar
  have hid : ∀ β : Subst ζ 0 ι.nparams n,
      (fun p => ((Subst.id : Subst ζ 0 ι.nparams ι.nparams) p).subst β) = β :=
    fun β => funext fun p => by simp [Subst.id, Expr.subst]
  have H := projection_components_substCongr hE h (ps := Subst.id) f (β₁ := ps₁) (β₂ := ps₂)
    hΓ₀ hgeneric (Inductive.paramSubstEq hps) (by rw [hid]; exact hmaj)
  rw [hid, hid] at H
  exact H

/-! ## Projections taken with convertible parameters -/

/-- **Pairs that reduce in lockstep**: the projections of one major taken with convertible
parameters, under applications and projections. -/
inductive ProjPair (E : Env ζ) : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop
  | base {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {c : Fin (ι.nctors s)} (h : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0}
      {ps₁ ps₂ : Fin ι.nparams → Expr ζ 0 n} (f : Fin (ι.ctors s c).nfields) {t : Expr ζ 0 n} :
      (E.get η).block.level{ls} ≠ .zero →
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
      E[Γ] ⊢ t : .ind η s ls ps₁ h.indices →
      ProjPair E Γ (h.projTerm η ls ps₁ f t) (h.projTerm η ls ps₂ f t)
  | app {n : Nat} {Γ : Ctx ζ 0 0 n} {x y a A : Expr ζ 0 n} : ProjPair E Γ x y →
      E[Γ] ⊢ .app x a ≡ .app y a : A → ProjPair E Γ (.app x a) (.app y a)
  | proj {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : (E.get η).block.IsStructure s c)
      {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
      (f : Fin (ι.ctors s c).nfields) {x y : Expr ζ 0 n} : (E.get η).block.level{ls} ≠ .zero →
      (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
      E[Γ] ⊢ x ≡ y : .ind η s ls ps h.indices →
      ProjPair E Γ x y → ProjPair E Γ (h.projTerm η ls ps f x) (h.projTerm η ls ps f y)

variable (hE : EnvWF E)
include hE

/-- **The relation at a type is the relation at a co-reducible type.** -/
theorem TyB2U.coRedTy {K : Nat} {U : URel ζ K} {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {T T' : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyB2U E K U Γ T P) (hc : CoRed E Γ T T') {u : Level 0}
    (hD : E[Γ] ⊢ T ≡ T' : .sort u) : TyB2U E K U Γ T' P := by
  have hTT : E[Γ] ⊢ T ≡ T' typ := .ofDefEq hD
  cases h with
  | prop hT hP =>
    exact .prop (Defeq.retype hE hΓ hD hT).right fun t t' =>
      (hP t t').trans ⟨hTT.conv, hTT.symm.conv⟩
  | ne hl hT hTe he hP =>
    obtain ⟨w', hy, hor⟩ := hc _ hTe (.ne he)
    have hw' : IsNeX E w' := by
      rcases hor with rfl | ⟨-, hn, -⟩
      · exact he
      · exact hn
    exact .ne hl (Defeq.retype hE hΓ hD hT).right hy hw' fun t t' =>
      (hP t t').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | univ l hl hT hTs hP =>
    exact .univ l hl (Defeq.retype hE hΓ hD hT).right (hc.whnf hTs (.sort _) (fun h => by cases h))
      fun A A' => (hP A A').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | pi PA PB hl hT hTp hA hB hdom hcod hresp hP =>
    exact .pi PA PB hl (Defeq.retype hE hΓ hD hT).right
      (hc.whnf hTp (.forallE _ _) (fun h => by cases h)) hA hB hdom hcod hresp
      fun f f' => (hP f f').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | ind PF hns hl hT hTi hF hresp hP =>
    exact .ind PF hns hl (Defeq.retype hE hΓ hD hT).right
      (hc.whnf hTi (.ind _ _ _ _ _) (fun h => by cases h)) hF hresp
      fun t t' => (hP t t').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | struct hs PF hps hl hT hTi hF hresp hP =>
    exact .struct hs PF hps hl (Defeq.retype hE hΓ hD hT).right
      (hc.whnf hTi (.ind _ _ _ _ _) (fun h => by cases h)) hF hresp
      fun t t' => (hP t t').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)

theorem TyB2.coRedTy {K n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {T T' : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hc : CoRed E Γ T T')
    {u : Level 0} (hD : E[Γ] ⊢ T ≡ T' : .sort u) : TyB2 E K Γ T' P := by
  rw [TyB2_eq] at h ⊢
  exact TyB2U.coRedTy hE hΓ h hc hD

variable {R : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop} (hR : CoRedFam E R)
include hR

/-- The universe relation along a co-reducible pair. -/
theorem UnivB2.coRed {l : Level 0} {n : Nat} {Γ : Ctx ζ 0 0 n} {A x y : Expr ζ 0 n}
    (h : UnivB2 E l Γ A x) (hxy : R Γ x y) (hD : E[Γ] ⊢ x ≡ y : .sort l) : UnivB2 E l Γ A y := by
  intro m Δ ρ hρ
  obtain ⟨P, h1, h2⟩ := h Δ ρ hρ
  exact ⟨P, h1, TyB2.coRedTy hE hρ.wf h2 (hR.coRed hρ.wf (hR.rename hρ hxy)) (hρ.defeq hD)⟩

/-- **The relation along co-reducible pairs**: `P z x`, `x ≡ y`, and `x`, `y` in a family of
co-reducible pairs closed under renamings, applications and projections give `P z y`. -/
theorem TyB2U.coRed {K : Nat} {U : URel ζ K}
    (hUc : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A x y : Expr ζ 0 n),
      U l hl Γ A x → R Γ x y → E[Γ] ⊢ x ≡ y : .sort l → U l hl Γ A y)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyB2U E K U Γ T P) : E[Γ] ⊢ ok → ∀ {z x y : Expr ζ 0 n}, P z x → R Γ x y →
      (∃ A, E[Γ] ⊢ x ≡ y : A) → P z y := by
  induction h with
  | prop hT hP =>
    intro hΓ z x y hz hxy hD
    rw [hP] at hz ⊢
    obtain ⟨A, hA⟩ := hD
    exact hz.trans (Defeq.retype hE hΓ hA hz.right)
  | ne hl hT hTe he hP =>
    intro hΓ z x y hz hxy hD
    rw [hP] at hz ⊢
    obtain ⟨A, hA⟩ := hD
    exact ⟨hz.1.trans (Defeq.retype hE hΓ hA hz.1.right), hz.2.coRed hE hΓ (hR.coRed hΓ hxy)⟩
  | @univ n Γ T l hl P hT hTs hP =>
    intro hΓ z x y hz hxy hD
    rw [hP] at hz ⊢
    obtain ⟨A, hA⟩ := hD
    have hxT := Defeq.retype hE hΓ hA hz.1.right
    have hxs : E[Γ] ⊢ x ≡ y : .sort l :=
      (TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTs)).conv hxT
    exact ⟨hz.1.trans hxT, hUc l hl Γ z x y hz.2.1 hxy hxs,
      hz.2.2.coRed hE hΓ (hR.coRed hΓ hxy)⟩
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB hdom hcod hresp hP _ ihB =>
    intro hΓ z x y hz hxy hD
    rw [hP] at hz ⊢
    obtain ⟨A₀, hA₀⟩ := hD
    have hxT := Defeq.retype hE hΓ hA₀ hz.1.right
    have hTpi := TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTp)
    refine ⟨hz.1.trans hxT, fun Δ ρ a a' hρ ha => ?_⟩
    have hxy' : E[Δ] ⊢ Norm.ren ρ x ≡ Norm.ren ρ y :
        .forallE (Norm.ren ρ A) (B.subst (renS ρ).lift) := hρ.defeq (hTpi.conv hxT)
    have haA : E[Δ] ⊢ a' : Norm.ren ρ A := ((hdom Δ ρ hρ).typed ha).right
    exact ihB Δ ρ a a' hρ ha hρ.wf (hz.2 Δ ρ a a' hρ ha)
      (hR.app (hR.rename hρ hxy) (app_congr hxy' haA)) ⟨_, app_congr hxy' haA⟩
  | @ind n Γ T ι η s ls ps is P PF hns hl hT hTi hF hresp hP ih =>
    intro hΓ z x y hz hxy hD
    rw [hP] at hz ⊢
    obtain ⟨A₀, hA₀⟩ := hD
    refine ⟨hz.1.trans (Defeq.retype hE hΓ hA₀ hz.1.right), ?_⟩
    cases hz.2 with
    | ctor h1 h2 hself hrel hcv hr =>
      exact .ctor h1 ((hR.coRed hΓ hxy).whnf h2 (.ctor _ _ _ _ _ _ _) (fun h => by cases h))
        hself hrel hcv hr
    | ne h => exact .ne (h.coRed hE hΓ (hR.coRed hΓ hxy))
  | @struct n Γ T ι η s c ls ps is P hs PF hps hl hT hTi hF hresp hP ih =>
    intro hΓ z x y hz hxy hD
    rw [hP] at hz ⊢
    obtain ⟨A₀, hA₀⟩ := hD
    have hxT := Defeq.retype hE hΓ hA₀ hz.1.right
    have hxI : E[Γ] ⊢ x ≡ y : .ind η s ls ps hs.indices := by
      have := (TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTi)).conv hxT
      rwa [hs.indices_eq is] at this
    refine ⟨hz.1.trans hxT, hz.2.1, fun f => ?_⟩
    have pzz : PreRel (PF Γ Ren.id) s c (fun g => hs.projTerm η ls ps g z)
        (fun g => hs.projTerm η ls ps g z) f := fun g _ => hz.2.1 g
    have h := ih Γ Ren.id (TRen.id hΓ) f _ pzz hΓ (z := hs.projTerm η ls ps f z)
      (x := hs.projTerm η ls ps f x) (y := hs.projTerm η ls ps f y)
    exact h (hz.2.2 f) (hR.proj hs f hl hps hxI hxy)
      ⟨_, hs.projTerm_congr (hE.entryWF η).block f (fun p => hps p) hxI⟩

theorem TyB2.coRed {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hΓ : E[Γ] ⊢ ok)
    {z x y : Expr ζ 0 n} (hz : P z x) (hxy : R Γ x y) (hD : ∃ A, E[Γ] ⊢ x ≡ y : A) : P z y := by
  rw [TyB2_eq] at h
  exact TyB2U.coRed hE hR (U := fun l _ {_} Γ A A' => UnivB2 E l Γ A A')
    (fun _ _ _ _ _ _ _ hU hxy hD => UnivB2.coRed hE hR hU hxy hD) h hΓ hz hxy hD

/-! ## Projection pairs are co-reducible -/

omit hR in
/-- **Projections of one major taken with convertible parameters, under applications and
projections, reduce in lockstep.** -/
theorem ProjPair.coRed {n : Nat} {Γ : Ctx ζ 0 0 n} {x y : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok)
    (hp : ProjPair E Γ x y) : CoRed E Γ x y := by
  induction hp with
  | @base ι η s c h ls ps₁ ps₂ f t hl hps ht =>
    intro W hW hWw
    rw [Inductive.IsStructure.projTerm_eq_recr] at hW
    obtain ⟨w, ht', hw, hrW⟩ := WHRedXS.recr_whnf (StuckMin.projection h ls ps₁ f hl) c.pos hW hWw
    have hwt : E[Γ] ⊢ w : .ind η s ls ps₁ h.indices := (WHRedXS.defeq hE hΓ ht' ht).right
    have hy : E ⊢ h.projTerm η ls ps₂ f t ⤳ₓ* h.projTerm η ls ps₂ f w := proj_red h hl ht' f
    by_cases hct : CtorOf η s w
    · obtain ⟨c', ls', ps', fds, rfs, rfl⟩ := hct
      obtain rfl : c' = c := h.ctor_unique c'
      have hrfs : rfs = h.recursive := funext fun f => h.no_recursive.elim f
      subst hrfs
      have e1 := projTerm_ctor_red (E := E) h (ls := ls) (ls₂ := ls') (ps := ps₁) (ps₂ := ps') fds f
      have e2 := projTerm_ctor_red (E := E) h (ls := ls) (ls₂ := ls') (ps := ps₂) (ps₂ := ps') fds f
      rw [Inductive.IsStructure.projTerm_eq_recr] at e1
      have hW' : E ⊢ fds f ⤳ₓ* W := WHRedXS.to_whnf hWw hrW e1
      exact ⟨W, hy.trans (e2.trans hW'), .inl rfl⟩
    · by_cases hn : IsNeX E w
      · have hneu₁ := IsNeX.proj h ls ps₁ f hl hn
        have hneu₂ := IsNeX.proj h ls ps₂ f hl hn
        rw [Inductive.IsStructure.projTerm_eq_recr] at hneu₁
        have hWe := WhNfX.det (.ne hneu₁) hWw .refl hrW
        subst hWe
        refine ⟨_, hy, .inr ⟨hneu₁, hneu₂, fun hself => ?_⟩⟩
        obtain ⟨hcm, hcc⟩ := projection_components_congr hE h f hps hwt
        rw [Inductive.IsStructure.projTerm_eq_recr]
        cases hself with
        | recr hs1 _ _ _ _ _ _ hne =>
          exact .recr hs1 (StuckMin.projection h ls ps₂ f hl) (fun p => ⟨_, hps p⟩) hcm hcc
            (fun i => h.no_indices.elim i) ⟨_, hwt⟩ hne
        | recrP hs1 _ _ _ _ _ hn1 _ hP hwP =>
          exact .recrP hs1 (StuckMin.projection h ls ps₂ f hl) (fun p => ⟨_, hps p⟩) hcm hcc
            (fun i => h.no_indices.elim i) hn1 hn1 hP hwP
        | recrE h0 => exact absurd c.pos (by omega)
      · exfalso
        cases hrW.cases_head with
        | inl he =>
          subst he
          cases hWw with
          | ne hne =>
            cases hne with
            | recr _ _ _ _ _ _ _ _ hm => exact hn hm
            | recrE _ _ _ _ _ _ _ _ _ h0 => exact absurd c.pos (by omega)
        | inr hst =>
          obtain ⟨u, hu, -⟩ := hst
          rcases WHRedX.recr_inv hu with ⟨w', -, hw', -⟩ | ⟨c', _, _, _, _, hc', -⟩ |
              ⟨c', hs', hsel, -, -⟩
          · exact hw.irred hw'
          · exact hct ⟨c', _, _, _, _, hc'⟩
          · exact hsel (StuckMin.projection h ls ps₁ f hl c' hs')
  | @app x y a A _ hA ih =>
    intro W hW hWw
    obtain ⟨w, hx0, hw, hrW⟩ := WHRedXS.app_whnf hW hWw
    obtain ⟨w', hy0, hor⟩ := ih w hx0 hw
    rcases hor with rfl | ⟨hn, hn', himp⟩
    · exact ⟨W, (WHRedXS.app hy0).trans hrW, .inl rfl⟩
    · have hWe := WhNfX.det (.ne (.app a hn)) hWw .refl hrW
      subst hWe
      refine ⟨.app w' a, WHRedXS.app hy0, .inr ⟨.app a hn, .app a hn', fun hself => ?_⟩⟩
      cases hself with
      | app hff haa => exact .app (himp hff) haa
  | @proj ι η s c h ls ps f x y hl hps hxy _ ih =>
    intro W hW hWw
    rw [Inductive.IsStructure.projTerm_eq_recr] at hW
    obtain ⟨w, hx0, hw, hrW⟩ := WHRedXS.recr_whnf (StuckMin.projection h ls ps f hl) c.pos hW hWw
    obtain ⟨w', hy0, hor⟩ := ih w hx0 hw
    have hyred : E ⊢ h.projTerm η ls ps f y ⤳ₓ* h.projTerm η ls ps f w' := proj_red h hl hy0 f
    rcases hor with rfl | ⟨hn, hn', himp⟩
    · refine ⟨W, hyred.trans ?_, .inl rfl⟩
      rw [Inductive.IsStructure.projTerm_eq_recr]
      exact hrW
    · have hneu₁ := IsNeX.proj h ls ps f hl hn
      have hneu₂ := IsNeX.proj h ls ps f hl hn'
      rw [Inductive.IsStructure.projTerm_eq_recr] at hneu₁
      have hWe := WhNfX.det (.ne hneu₁) hWw .refl hrW
      subst hWe
      have hww : E[Γ] ⊢ w ≡ w' : .ind η s ls ps h.indices :=
        (WHRedXS.defeq hE hΓ hx0 hxy.left).symm.trans (hxy.trans (WHRedXS.defeq hE hΓ hy0 hxy.right))
      refine ⟨_, hyred, .inr ⟨hneu₁, hneu₂, fun hself => ?_⟩⟩
      rw [Inductive.IsStructure.projTerm_eq_recr]
      cases hself with
      | recr hs1 _ hps' hms' hmins' his' _ hne =>
        exact .recr hs1 hs1 hps' hms' hmins' his' ⟨_, hww⟩ (himp hne)
      | recrP hs1 _ hps' hms' hmins' his' _ _ hP hwP =>
        exact .recrP hs1 hs1 hps' hms' hmins' his' hn hn' hP (Defeq.retype hE hΓ hww hwP.left)
      | recrE h0 => exact absurd c.pos (by omega)

omit hE hR in
/-- Projection pairs are stable under typed renamings. -/
theorem ProjPair.rename {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m}
    {x y : Expr ζ 0 n} (hρ : TRen E Δ Γ ρ) (hp : ProjPair E Γ x y) :
    ProjPair E Δ (Norm.ren ρ x) (Norm.ren ρ y) := by
  induction hp generalizing m with
  | @base ι η s c h ls ps₁ ps₂ f t hl hps ht =>
    simp only [Norm.ren, Inductive.IsStructure.projTerm_subst]
    refine .base h f hl (fun p => ?_) ?_
    · have := hρ.defeq (hps p)
      simpa only [Norm.ren, Inductive.paramType_subst] using this
    · have := hρ.defeq ht
      simp only [Norm.ren, Expr.subst] at this
      rwa [h.indices_eq (fun i => Expr.subst (renS ρ) (h.indices i))] at this
  | @app x y a A _ hA ih =>
    simp only [Norm.ren, Expr.subst]
    exact .app (ih hρ) (by simpa only [Norm.ren, Expr.subst] using hρ.defeq hA)
  | @proj ι η s c h ls ps f x y hl hps hxy _ ih =>
    simp only [Norm.ren, Inductive.IsStructure.projTerm_subst]
    refine .proj h f hl (fun p => ?_) ?_ (ih hρ)
    · have := hρ.defeq (hps p)
      simpa only [Norm.ren, Inductive.paramType_subst] using this
    · have := hρ.defeq hxy
      simp only [Norm.ren, Expr.subst] at this
      rwa [h.indices_eq (fun i => Expr.subst (renS ρ) (h.indices i))] at this

omit hR in
/-- Projection pairs form a co-reducible family. -/
theorem projPair_coRedFam : CoRedFam E (fun Γ x y => ProjPair E Γ x y) :=
  ⟨fun hΓ hp => hp.coRed hE hΓ, fun hρ hp => hp.rename hρ, fun hp hA => .app hp hA,
    @fun _ _ _ _ _ _ h _ _ f _ _ hl hps hxy hp => .proj h f hl hps hxy hp⟩

omit hR in
/-- **Projections of one element taken with convertible parameters are related to the same
terms**: at any relation of `TyB2`, `P z (proj ps₁ f t)` gives
`P z (proj ps₂ f t)`. -/
theorem TyB2.proj_params {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (hT : TyB2 E K Γ T P) (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (h : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ 0 n} (f : Fin (ι.ctors s c).nfields) {z t : Expr ζ 0 n}
    (hl : (E.get η).block.level{ls} ≠ .zero)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (ht : E[Γ] ⊢ t : .ind η s ls ps₁ h.indices)
    (hz : P z (h.projTerm η ls ps₁ f t)) : P z (h.projTerm η ls ps₂ f t) :=
  TyB2.coRed hE (projPair_coRedFam hE) hT hΓ hz (.base h f hl hps ht)
    ⟨_, h.projTerm_congr (hE.entryWF η).block f hps ht⟩

end NaturalModel.Norm
