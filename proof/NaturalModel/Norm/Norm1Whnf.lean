import NaturalModel.Norm.Norm1Fund

/-!
# Weak-head normal forms of the core and the spine comparison of neutrals

The deterministic layer of the binary glued relation (`Norm1BinTy.lean`):

* `IsNe e`: `e` is a variable or an opaque constant applied to arbitrary arguments (a
  weak-head neutral); `Whnf e`: a sort, a Π-type, a λ or a weak-head neutral.
* Weak-head reduction of Metalean (`WHRed`) is deterministic on the core (`WHRed.det`), and
  a weak-head normal form is irreducible (`Whnf.irred`), so the weak-head normal form of a
  term is unique (`WhNf.det`). Reduction commutes with substitution (`WHRed.subst`).
* `NeEq E Γ e e'`: the spines of `e` and `e'` have the same head and the same length, and the
  arguments are pairwise `≡`. `NeR E Γ t t'`: `t` and `t'` reduce to weak-head neutrals with
  `NeEq` spines. `NeCompat E Γ A A'`: `A` and `A'` have weak-head normal forms, which are
  `NeEq` when one of them is neutral.

These relations are not closed under `≡`; they carry the syntactic information that the
uniqueness of normal forms needs (LogRel-Coq, CPP 2024: the neutral case of the logical
relation compares neutral spines).
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs} {E : Env ζ}

/-! ## Weak-head neutrals and normal forms -/

/-- Weak-head neutrals: a variable or an opaque constant applied to arguments. -/
inductive IsNe : {n : Nat} → Expr ζ 0 n → Prop
  | var {n : Nat} (v : Var n) : IsNe (.var v)
  | opaque {n k : Nat} (η : Head ζ (.const .opaque k)) (ls : Fin k → Level 0) :
      IsNe (.const η ls : Expr ζ 0 n)
  | app {n : Nat} {f : Expr ζ 0 n} (a : Expr ζ 0 n) : IsNe f → IsNe (.app f a)

/-- Weak-head normal forms of the core. -/
inductive Whnf : {n : Nat} → Expr ζ 0 n → Prop
  | sort {n : Nat} (l : Level 0) : Whnf (.sort l : Expr ζ 0 n)
  | forallE {n : Nat} (A : Expr ζ 0 n) (B : Expr ζ 0 (n + 1)) : Whnf (.forallE A B)
  | lam {n : Nat} (A : Expr ζ 0 n) (b : Expr ζ 0 (n + 1)) : Whnf (.lam A b)
  | ne {n : Nat} {e : Expr ζ 0 n} : IsNe e → Whnf e

theorem IsNe.rename {m n : Nat} (ρ : Ren m n) : ∀ {e : Expr ζ 0 m}, IsNe e → IsNe (ren ρ e)
  | _, .var v => .var (ρ v)
  | _, .opaque η ls => .opaque η ls
  | _, .app a h => .app _ (h.rename ρ)

theorem IsNe.of_ren {m n : Nat} (ρ : Ren m n) : ∀ (e : Expr ζ 0 m), IsNe (ren ρ e) → IsNe e
  | .var v, _ => .var v
  | .const η ls, h => by
    simp only [ren, Expr.subst] at h
    cases h
    exact .opaque _ _
  | .app f a, h => by
    simp only [ren, Expr.subst] at h
    cases h with
    | app _ hf => exact .app _ (IsNe.of_ren ρ _ hf)
  | .sort _, h => by simp only [ren, Expr.subst] at h; cases h
  | .ind .., h => by simp only [ren, Expr.subst] at h; cases h
  | .ctor .., h => by simp only [ren, Expr.subst] at h; cases h
  | .recr .., h => by simp only [ren, Expr.subst] at h; cases h
  | .quot .., h => by simp only [ren, Expr.subst] at h; cases h
  | .quotMk .., h => by simp only [ren, Expr.subst] at h; cases h
  | .quotLift .., h => by simp only [ren, Expr.subst] at h; cases h
  | .quotInd .., h => by simp only [ren, Expr.subst] at h; cases h
  | .lam .., h => by simp only [ren, Expr.subst] at h; cases h
  | .forallE .., h => by simp only [ren, Expr.subst] at h; cases h
  | .letE .., h => by simp only [ren, Expr.subst] at h; cases h

theorem Whnf.rename {m n : Nat} (ρ : Ren m n) {e : Expr ζ 0 m} (h : Whnf e) : Whnf (ren ρ e) := by
  cases h with
  | sort l => exact .sort l
  | forallE A B => exact .forallE _ _
  | lam A b => exact .lam _ _
  | ne h => exact .ne (h.rename ρ)

/-! ## Inversion of weak-head reduction on the core -/

section
variable (hC : CoreSigs ζ)
include hC

theorem WHRed.app_inv {n : Nat} {f a y : Expr ζ 0 n} (h : E ⊢ .app f a ⤳ y) :
    (∃ f', E ⊢ f ⤳ f' ∧ y = .app f' a) ∨
      ∃ (t : Expr ζ 0 n) (b : Expr ζ 0 (n + 1)), f = .lam t b ∧ y = b.inst a := by
  generalize hx : Expr.app f a = x at h
  cases h with
  | frame h' =>
    rename_i K
    cases K with
    | app a' =>
      simp only [Frame.plug, Expr.app.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact .inl ⟨_, h', rfl⟩
    | recr η _ _ _ _ _ _ _ => exact (hC.not_ind η).elim
    | quotLift η _ _ _ _ _ _ _ => exact (hC.not_quot η).elim
    | quotInd η _ _ _ _ _ => exact (hC.not_quot η).elim
  | beta =>
    simp only [Expr.app.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact .inr ⟨_, _, rfl, rfl⟩
  | zeta => cases hx
  | delta => cases hx
  | iota => cases hx
  | quotIota => cases hx
  | quotIndIota => cases hx

theorem WHRed.lam_inv {n : Nat} {t y : Expr ζ 0 n} {b : Expr ζ 0 (n + 1)}
    (h : E ⊢ .lam t b ⤳ y) : False := by
  generalize hx : Expr.lam t b = x at h
  cases h with
  | frame h' =>
    rename_i K
    cases K with
    | app a' => simp only [Frame.plug] at hx; cases hx
    | recr η _ _ _ _ _ _ _ => exact (hC.not_ind η).elim
    | quotLift η _ _ _ _ _ _ _ => exact (hC.not_quot η).elim
    | quotInd η _ _ _ _ _ => exact (hC.not_quot η).elim
  | beta => cases hx
  | zeta => cases hx
  | delta => cases hx
  | iota => cases hx
  | quotIota => cases hx
  | quotIndIota => cases hx

/-- Weak-head normal forms are irreducible. -/
theorem Whnf.irred : ∀ {n : Nat} {e y : Expr ζ 0 n}, Whnf e → ¬ E ⊢ e ⤳ y := by
  intro n e y hw h
  induction h with
  | @frame _ _ K _ ih =>
    cases K with
    | app a' =>
      cases hw with
      | ne hn => cases hn with | app _ hf => exact ih (.ne hf)
    | recr η _ _ _ _ _ _ _ => exact (hC.not_ind η).elim
    | quotLift η _ _ _ _ _ _ _ => exact (hC.not_quot η).elim
    | quotInd η _ _ _ _ _ => exact (hC.not_quot η).elim
  | beta =>
    cases hw with
    | ne hn => cases hn with | app _ hf => cases hf
  | zeta => cases hw with | ne hn => cases hn
  | delta => cases hw with | ne hn => cases hn
  | iota => cases hw with | ne hn => cases hn
  | quotIota => cases hw with | ne hn => cases hn
  | quotIndIota => cases hw with | ne hn => cases hn

/-- Weak-head reduction is deterministic on the core. -/
theorem WHRed.det : ∀ {n : Nat} {e x y : Expr ζ 0 n}, E ⊢ e ⤳ x → E ⊢ e ⤳ y → x = y := by
  intro n e x y h₁ h₂
  induction h₁ generalizing y with
  | @frame _ _ K h ih =>
    cases K with
    | app a =>
      rcases WHRed.app_inv hC h₂ with ⟨f', hf, rfl⟩ | ⟨t, b, rfl, rfl⟩
      · simp only [Frame.plug, ih hf]
      · exact (WHRed.lam_inv hC h).elim
    | recr η _ _ _ _ _ _ _ => exact (hC.not_ind η).elim
    | quotLift η _ _ _ _ _ _ _ => exact (hC.not_quot η).elim
    | quotInd η _ _ _ _ _ => exact (hC.not_quot η).elim
  | beta =>
    rcases WHRed.app_inv hC h₂ with ⟨f', hf, rfl⟩ | ⟨t, b, h, rfl⟩
    · exact (WHRed.lam_inv hC hf).elim
    · simp only [Expr.lam.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | zeta =>
    generalize hx : Expr.letE _ _ _ = x at h₂
    cases h₂ with
    | frame h' =>
      rename_i K
      cases K with
      | app a' => simp only [Frame.plug] at hx; cases hx
      | recr η _ _ _ _ _ _ _ => exact (hC.not_ind η).elim
      | quotLift η _ _ _ _ _ _ _ => exact (hC.not_quot η).elim
      | quotInd η _ _ _ _ _ => exact (hC.not_quot η).elim
    | zeta =>
      simp only [Expr.letE.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      rfl
    | beta => cases hx
    | delta => cases hx
    | iota => cases hx
    | quotIota => cases hx
    | quotIndIota => cases hx
  | delta =>
    generalize hx : Expr.const _ _ = x at h₂
    cases h₂ with
    | frame h' =>
      rename_i K
      cases K with
      | app a' => simp only [Frame.plug] at hx; cases hx
      | recr η _ _ _ _ _ _ _ => exact (hC.not_ind η).elim
      | quotLift η _ _ _ _ _ _ _ => exact (hC.not_quot η).elim
      | quotInd η _ _ _ _ _ => exact (hC.not_quot η).elim
    | delta => cases hx; rfl
    | zeta => cases hx
    | beta => cases hx
    | iota => cases hx
    | quotIota => cases hx
    | quotIndIota => cases hx
  | iota => exact (hC.not_ind ‹Head ζ (.inductive _)›).elim
  | quotIota => exact (hC.not_quot ‹Head ζ .quot›).elim
  | quotIndIota => exact (hC.not_quot ‹Head ζ .quot›).elim

/-- A reduction sequence to a weak-head normal form passes through every reduct. -/
theorem WHRedS.to_whnf {n : Nat} {t s w : Expr ζ 0 n} (hw : Whnf w) (htw : E ⊢ t ⤳* w)
    (hts : E ⊢ t ⤳* s) : E ⊢ s ⤳* w := by
  induction hts using ReflTransGen.head_induction_on generalizing w with
  | refl => exact htw
  | head h _ ih =>
    rcases ReflTransGen.cases_head htw with rfl | ⟨c, hc, hcw⟩
    · exact (Whnf.irred hC hw h).elim
    · rw [← WHRed.det hC h hc] at hcw; exact ih hw hcw

/-- The weak-head normal form of a term is unique. -/
theorem WhNf.det {n : Nat} {t w w' : Expr ζ 0 n} (hw : Whnf w) (hw' : Whnf w')
    (h : E ⊢ t ⤳* w) (h' : E ⊢ t ⤳* w') : w = w' := by
  have h2 := WHRedS.to_whnf hC hw h h'
  rcases ReflTransGen.cases_head h2 with h3 | ⟨c, hc, _⟩
  · exact h3.symm
  · exact (Whnf.irred hC hw' hc).elim

/-! ## Reduction under substitution -/

theorem WHRed.subst : ∀ {n m : Nat} {e e' : Expr ζ 0 n} (σ : Subst ζ 0 n m), E ⊢ e ⤳ e' →
    E ⊢ e.subst σ ⤳ e'.subst σ := by
  intro n m e e' σ h
  induction h generalizing m with
  | @frame _ _ K _ ih =>
    cases K with
    | app a => exact WHRed.frame (K := .app (a.subst σ)) (ih σ)
    | recr η _ _ _ _ _ _ _ => exact (hC.not_ind η).elim
    | quotLift η _ _ _ _ _ _ _ => exact (hC.not_quot η).elim
    | quotInd η _ _ _ _ _ => exact (hC.not_quot η).elim
  | beta =>
    simp only [Expr.subst, Expr.inst_subst]
    exact .beta
  | zeta =>
    simp only [Expr.subst, Expr.inst_subst]
    exact .zeta
  | delta =>
    simp only [Expr.subst, Expr.wkClosed_subst]
    exact .delta
  | iota => exact (hC.not_ind ‹Head ζ (.inductive _)›).elim
  | quotIota => exact (hC.not_quot ‹Head ζ .quot›).elim
  | quotIndIota => exact (hC.not_quot ‹Head ζ .quot›).elim

theorem WHRedS.subst {n m : Nat} {e e' : Expr ζ 0 n} (σ : Subst ζ 0 n m) (h : E ⊢ e ⤳* e') :
    E ⊢ e.subst σ ⤳* e'.subst σ := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (WHRed.subst hC σ h)

theorem WHRedS.ren {n m : Nat} {e e' : Expr ζ 0 n} (ρ : Ren n m) (h : E ⊢ e ⤳* e') :
    E ⊢ ren ρ e ⤳* ren ρ e' :=
  WHRedS.subst hC (renS ρ) h

end

theorem WHRedS.app {n : Nat} {f f' a : Expr ζ 0 n} (h : E ⊢ f ⤳* f') :
    E ⊢ .app f a ⤳* .app f' a :=
  WHRedS.frame (K := .app a) h

/-! ## Spine comparison of neutrals -/

/-- Neutral spines with the same head and pairwise `≡` arguments. -/
inductive NeEq (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) : Expr ζ 0 n → Expr ζ 0 n → Prop
  | var (v : Var n) : NeEq E Γ (.var v) (.var v)
  | opaque {k : Nat} (η : Head ζ (.const .opaque k)) (ls : Fin k → Level 0) :
      NeEq E Γ (.const η ls) (.const η ls)
  | app {f f' a a' A : Expr ζ 0 n} : NeEq E Γ f f' → E[Γ] ⊢ a ≡ a' : A →
      NeEq E Γ (.app f a) (.app f' a')

section
variable {n : Nat} {Γ : Ctx ζ 0 0 n}

theorem NeEq.isNe {e e' : Expr ζ 0 n} (h : NeEq E Γ e e') : IsNe e ∧ IsNe e' := by
  induction h with
  | var v => exact ⟨.var v, .var v⟩
  | «opaque» η ls => exact ⟨.opaque η ls, .opaque η ls⟩
  | app _ _ ih => exact ⟨.app _ ih.1, .app _ ih.2⟩

theorem NeEq.symm {e e' : Expr ζ 0 n} (h : NeEq E Γ e e') : NeEq E Γ e' e := by
  induction h with
  | var v => exact .var v
  | «opaque» η ls => exact .opaque η ls
  | app _ ha ih => exact .app ih ha.symm

theorem NeEq.trans (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e e' e'' : Expr ζ 0 n} (h : NeEq E Γ e e')
    (h' : NeEq E Γ e' e'') : NeEq E Γ e e'' := by
  induction h generalizing e'' with
  | var v => exact h'
  | «opaque» η ls => exact h'
  | app _ ha ih =>
    cases h' with
    | app hf' ha' =>
      exact .app (ih hf') (ha.trans ((Defeq.uniqTy hE hΓ ha'.left ha.right).conv ha'))

theorem NeEq.ren {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m} (hρ : TRen E Δ Γ ρ)
    {e e' : Expr ζ 0 n} (h : NeEq E Γ e e') : NeEq E Δ (ren ρ e) (ren ρ e') := by
  induction h with
  | var v => exact .var (ρ v)
  | «opaque» η ls => exact .opaque η ls
  | app _ ha ih => exact .app ih (hρ.defeq ha)

end

/-- Both terms reduce to weak-head neutrals with comparable spines. -/
def NeR (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (t t' : Expr ζ 0 n) : Prop :=
  ∃ e e', E ⊢ t ⤳* e ∧ E ⊢ t' ⤳* e' ∧ NeEq E Γ e e'

/-- The weak-head normal forms of two types exist and, when one is neutral, have comparable
spines. -/
def NeCompat (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n) : Prop :=
  ∃ w w', E ⊢ A ⤳* w ∧ Whnf w ∧ E ⊢ A' ⤳* w' ∧ Whnf w' ∧ (IsNe w ∨ IsNe w' → NeEq E Γ w w')

section
variable {n : Nat} {Γ : Ctx ζ 0 0 n}

theorem NeR.symm {t t' : Expr ζ 0 n} (h : NeR E Γ t t') : NeR E Γ t' t := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨e', e, h2, h1, h3.symm⟩

theorem NeR.trans (hE : EnvWF E) (hC : CoreSigs ζ) (hΓ : E[Γ] ⊢ ok) {t t' t'' : Expr ζ 0 n}
    (h : NeR E Γ t t') (h' : NeR E Γ t' t'') : NeR E Γ t t'' := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  obtain ⟨f, f', g1, g2, g3⟩ := h'
  have := WhNf.det hC (.ne h3.isNe.2) (.ne g3.isNe.1) h2 g1
  subst this
  exact ⟨e, f', h1, g2, h3.trans hE hΓ g3⟩

theorem NeR.ren (hC : CoreSigs ζ) {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m} (hρ : TRen E Δ Γ ρ)
    {t t' : Expr ζ 0 n} (h : NeR E Γ t t') : NeR E Δ (ren ρ t) (ren ρ t') := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨_, _, WHRedS.ren hC ρ h1, WHRedS.ren hC ρ h2, h3.ren hρ⟩

theorem NeR.head {t s t' : Expr ζ 0 n} (hts : E ⊢ t ⤳* s) (h : NeR E Γ s t') : NeR E Γ t t' := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨e, e', hts.trans h1, h2, h3⟩

theorem NeR.app {f f' a a' A : Expr ζ 0 n} (h : NeR E Γ f f') (ha : E[Γ] ⊢ a ≡ a' : A) :
    NeR E Γ (.app f a) (.app f' a') := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨_, _, WHRedS.app h1, WHRedS.app h2, .app h3 ha⟩

theorem NeCompat.symm {A A' : Expr ζ 0 n} (h : NeCompat E Γ A A') : NeCompat E Γ A' A := by
  obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := h
  exact ⟨w', w, h3, h4, h1, h2, fun h => (h5 h.symm).symm⟩

theorem NeCompat.trans (hE : EnvWF E) (hC : CoreSigs ζ) (hΓ : E[Γ] ⊢ ok) {A A' A'' : Expr ζ 0 n}
    (h : NeCompat E Γ A A') (h' : NeCompat E Γ A' A'') : NeCompat E Γ A A'' := by
  obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := h
  obtain ⟨u, u', g1, g2, g3, g4, g5⟩ := h'
  have := WhNf.det hC h4 g2 h3 g1
  subst this
  refine ⟨w, u', h1, h2, g3, g4, fun hn => ?_⟩
  rcases hn with hn | hn
  · have e1 := h5 (.inl hn)
    exact e1.trans hE hΓ (g5 (.inl e1.isNe.2))
  · have e2 := g5 (.inr hn)
    exact (h5 (.inr e2.isNe.1)).trans hE hΓ e2

theorem NeCompat.ren (hC : CoreSigs ζ) {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m}
    (hρ : TRen E Δ Γ ρ) {A A' : Expr ζ 0 n} (h : NeCompat E Γ A A') :
    NeCompat E Δ (ren ρ A) (ren ρ A') := by
  obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := h
  refine ⟨_, _, WHRedS.ren hC ρ h1, h2.rename ρ, WHRedS.ren hC ρ h3, h4.rename ρ, fun hn => ?_⟩
  rcases hn with hn | hn
  · exact (h5 (.inl (IsNe.of_ren ρ _ hn))).ren hρ
  · exact (h5 (.inr (IsNe.of_ren ρ _ hn))).ren hρ

theorem NeCompat.head {A B A' : Expr ζ 0 n} (hAB : E ⊢ A ⤳* B) (h : NeCompat E Γ B A') :
    NeCompat E Γ A A' := by
  obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := h
  exact ⟨w, w', hAB.trans h1, h2, h3, h4, h5⟩

/-- Two terms that reduce to neutrals with comparable spines have compatible weak-head normal
forms. -/
theorem NeCompat.of_neR {A A' : Expr ζ 0 n} (h : NeR E Γ A A') :
    NeCompat E Γ A A' := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨e, e', h1, .ne h3.isNe.1, h2, .ne h3.isNe.2, fun _ => h3⟩

/-- A term in weak-head normal form is compatible with itself when it is not neutral. -/
theorem NeCompat.refl_whnf {A : Expr ζ 0 n} (hA : Whnf A) (hn : ¬ IsNe A) :
    NeCompat E Γ A A :=
  ⟨A, A, .refl, hA, .refl, hA, fun h => (h.elim hn hn).elim⟩

end

end NaturalModel.Norm
