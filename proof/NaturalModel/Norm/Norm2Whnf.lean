import NaturalModel.Norm.Norm1Whnf
import MetaleanExt.Compat.Typing.Inversion

/-!
# Weak-head reduction with recursors

Metalean's weak-head reduction `WHRed` has, besides β, ζ and δ, the ι-rule (a recursor applied
to a constructor major reduces to its minor premise applied to the fields and the induction
hypotheses, `WHRed.iota`), the recursor frame (`WHRed.frame` at `Frame.recr`, which reduces the
major) and the quotient rules. `Norm1Whnf.lean` proves determinism on
the core (`CoreSigs`); here:

* `WHRed.det'`: weak-head reduction is deterministic at every level and over every environment.
  There is no critical pair: ι fires only on a constructor major, which does not reduce.
* `IsNe2`: weak-head neutrals with recursor (and quotient eliminator) heads on a neutral major
  (`IsNe2.recr`); `Whnf2`: weak-head normal forms (sorts, Π-types, λ's, inductive types,
  constructors, quotient types and their constructors, neutrals). A weak-head normal form is
  irreducible (`Whnf2.irred`) and the weak-head normal form of a term is unique (`WhNf2.det`).
* `NeEq2`: the spine comparison of the core with recursor heads: the same block, sort and levels,
  pairwise `≡` parameters, motives, minors and indices, and majors with comparable spines
  (`NeEq2.recr`) or, at a proposition, `≡` majors (`NeEq2.recrP`, proof irrelevance of the
  major).
* Witnesses: ι on `Nat.rec` at `Nat.succ Nat.zero` (`iota_nat_succ_zero`) and a `Nat.rec` on a
  variable, which is a weak-head neutral and irreducible (`stuck_nat_rec`).
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs} {E : Env ζ}

/-! ## Inversion of weak-head reduction -/

section
variable {ℓ : Nat}

theorem WHRed.lam_irred' {n : Nat} {t y : Expr ζ ℓ n} {b : Expr ζ ℓ (n + 1)}
    (h : E ⊢ .lam t b ⤳ y) : False := by
  generalize hx : Expr.lam t b = x at h
  cases h with
  | frame h' => rename_i K; cases K <;> simp only [Frame.plug] at hx <;> cases hx
  | beta => cases hx
  | zeta => cases hx
  | delta => cases hx
  | iota => cases hx
  | quotIota => cases hx
  | quotIndIota => cases hx

theorem WHRed.ctor_irred {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} {y : Expr ζ ℓ n}
    (h : E ⊢ .ctor η s c ls ps fds recFds ⤳ y) : False := by
  generalize hx : Expr.ctor η s c ls ps fds recFds = x at h
  cases h with
  | frame h' => rename_i K; cases K <;> simp only [Frame.plug] at hx <;> cases hx
  | beta => cases hx
  | zeta => cases hx
  | delta => cases hx
  | iota => cases hx
  | quotIota => cases hx
  | quotIndIota => cases hx

theorem WHRed.quotMk_irred {n : Nat} {η : Head ζ .quot} {l : Level ℓ} {α r a y : Expr ζ ℓ n}
    (h : E ⊢ .quotMk η l α r a ⤳ y) : False := by
  generalize hx : Expr.quotMk η l α r a = x at h
  cases h with
  | frame h' => rename_i K; cases K <;> simp only [Frame.plug] at hx <;> cases hx
  | beta => cases hx
  | zeta => cases hx
  | delta => cases hx
  | iota => cases hx
  | quotIota => cases hx
  | quotIndIota => cases hx

theorem WHRed.app_inv' {n : Nat} {f a y : Expr ζ ℓ n} (h : E ⊢ .app f a ⤳ y) :
    (∃ f', E ⊢ f ⤳ f' ∧ y = .app f' a) ∨
      ∃ (t : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)), f = .lam t b ∧ y = b.inst a := by
  generalize hx : Expr.app f a = x at h
  cases h with
  | frame h' =>
    rename_i K
    cases K with
    | app a' =>
      simp only [Frame.plug, Expr.app.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact .inl ⟨_, h', rfl⟩
    | recr => simp only [Frame.plug] at hx; cases hx
    | quotLift => simp only [Frame.plug] at hx; cases hx
    | quotInd => simp only [Frame.plug] at hx; cases hx
  | beta =>
    simp only [Expr.app.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact .inr ⟨_, _, rfl, rfl⟩
  | zeta => cases hx
  | delta => cases hx
  | iota => cases hx
  | quotIota => cases hx
  | quotIndIota => cases hx

/-- The reducts of a recursor: a step of the major, or ι at a constructor major. -/
theorem WHRed.recr_inv {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {ms : Fin ι.nsorts → Expr ζ ℓ n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj y : Expr ζ ℓ n}
    (h : E ⊢ .recr η s ls l ps ms mins is maj ⤳ y) :
    (∃ maj', E ⊢ maj ⤳ maj' ∧ y = .recr η s ls l ps ms mins is maj') ∨
      ∃ (c : Fin (ι.nctors s)) (ls₂ : Fin ι.nlevels → Level ℓ) (ps₂ : Fin ι.nparams → Expr ζ ℓ n)
        (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
        (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n),
        maj = .ctor η s c ls₂ ps₂ fds recFds ∧
          y = (E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds := by
  generalize hx : Expr.recr η s ls l ps ms mins is maj = x at h
  cases h with
  | frame h' =>
    rename_i K
    cases K with
    | app => simp only [Frame.plug] at hx; cases hx
    | recr =>
      simp only [Frame.plug] at hx
      cases hx
      exact .inl ⟨_, h', rfl⟩
    | quotLift => simp only [Frame.plug] at hx; cases hx
    | quotInd => simp only [Frame.plug] at hx; cases hx
  | iota =>
    cases hx
    exact .inr ⟨_, _, _, _, _, rfl, rfl⟩
  | beta => cases hx
  | zeta => cases hx
  | delta => cases hx
  | quotIota => cases hx
  | quotIndIota => cases hx

theorem WHRed.quotLift_inv {n : Nat} {η : Head ζ .quot} {l₁ l₂ : Level ℓ}
    {α r β f h a y : Expr ζ ℓ n} (hr : E ⊢ .quotLift η l₁ l₂ α r β f h a ⤳ y) :
    (∃ a', E ⊢ a ⤳ a' ∧ y = .quotLift η l₁ l₂ α r β f h a') ∨
      ∃ (l' : Level ℓ) (α' r' b : Expr ζ ℓ n), a = .quotMk η l' α' r' b ∧ y = f.app b := by
  generalize hx : Expr.quotLift η l₁ l₂ α r β f h a = x at hr
  cases hr with
  | frame h' =>
    rename_i K
    cases K with
    | app => simp only [Frame.plug] at hx; cases hx
    | recr => simp only [Frame.plug] at hx; cases hx
    | quotLift =>
      simp only [Frame.plug] at hx
      cases hx
      exact .inl ⟨_, h', rfl⟩
    | quotInd => simp only [Frame.plug] at hx; cases hx
  | quotIota =>
    cases hx
    exact .inr ⟨_, _, _, _, rfl, rfl⟩
  | beta => cases hx
  | zeta => cases hx
  | delta => cases hx
  | iota => cases hx
  | quotIndIota => cases hx

theorem WHRed.quotInd_inv {n : Nat} {η : Head ζ .quot} {l : Level ℓ}
    {α r β f a y : Expr ζ ℓ n} (hr : E ⊢ .quotInd η l α r β f a ⤳ y) :
    (∃ a', E ⊢ a ⤳ a' ∧ y = .quotInd η l α r β f a') ∨
      ∃ (l' : Level ℓ) (α' r' b : Expr ζ ℓ n), a = .quotMk η l' α' r' b ∧ y = f.app b := by
  generalize hx : Expr.quotInd η l α r β f a = x at hr
  cases hr with
  | frame h' =>
    rename_i K
    cases K with
    | app => simp only [Frame.plug] at hx; cases hx
    | recr => simp only [Frame.plug] at hx; cases hx
    | quotLift => simp only [Frame.plug] at hx; cases hx
    | quotInd =>
      simp only [Frame.plug] at hx
      cases hx
      exact .inl ⟨_, h', rfl⟩
  | quotIndIota =>
    cases hx
    exact .inr ⟨_, _, _, _, rfl, rfl⟩
  | beta => cases hx
  | zeta => cases hx
  | delta => cases hx
  | iota => cases hx
  | quotIota => cases hx

/-! ## Determinism -/

/-- **Weak-head reduction is deterministic** at every level and over every environment. -/
theorem WHRed.det' : ∀ {n : Nat} {e x y : Expr ζ ℓ n}, E ⊢ e ⤳ x → E ⊢ e ⤳ y → x = y := by
  intro n e x y h₁ h₂
  induction h₁ generalizing y with
  | @frame _ _ K h ih =>
    cases K with
    | app a =>
      rcases WHRed.app_inv' h₂ with ⟨f', hf, rfl⟩ | ⟨t, b, rfl, rfl⟩
      · simp only [Frame.plug, ih hf]
      · exact (WHRed.lam_irred' h).elim
    | recr η s ls l ps ms mins is =>
      rcases WHRed.recr_inv h₂ with ⟨m', hm, rfl⟩ | ⟨c, ls₂, ps₂, fds, recFds, rfl, rfl⟩
      · simp only [Frame.plug, ih hm]
      · exact (WHRed.ctor_irred h).elim
    | quotLift η l₁ l₂ α r β f hh =>
      rcases WHRed.quotLift_inv h₂ with ⟨a', ha, rfl⟩ | ⟨l', α', r', b, rfl, rfl⟩
      · simp only [Frame.plug, ih ha]
      · exact (WHRed.quotMk_irred h).elim
    | quotInd η l α r β f =>
      rcases WHRed.quotInd_inv h₂ with ⟨a', ha, rfl⟩ | ⟨l', α', r', b, rfl, rfl⟩
      · simp only [Frame.plug, ih ha]
      · exact (WHRed.quotMk_irred h).elim
  | beta =>
    rcases WHRed.app_inv' h₂ with ⟨f', hf, rfl⟩ | ⟨t, b, h, rfl⟩
    · exact (WHRed.lam_irred' hf).elim
    · simp only [Expr.lam.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | zeta =>
    generalize hx : Expr.letE _ _ _ = x at h₂
    cases h₂ with
    | frame h' => rename_i K; cases K <;> simp only [Frame.plug] at hx <;> cases hx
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
    | frame h' => rename_i K; cases K <;> simp only [Frame.plug] at hx <;> cases hx
    | delta => cases hx; rfl
    | zeta => cases hx
    | beta => cases hx
    | iota => cases hx
    | quotIota => cases hx
    | quotIndIota => cases hx
  | iota =>
    rcases WHRed.recr_inv h₂ with ⟨m', hm, rfl⟩ | ⟨c, ls₂, ps₂, fds, recFds, hc, rfl⟩
    · exact (WHRed.ctor_irred hm).elim
    · cases hc
      rfl
  | quotIota =>
    rcases WHRed.quotLift_inv h₂ with ⟨a', ha, rfl⟩ | ⟨l', α', r', b, hb, rfl⟩
    · exact (WHRed.quotMk_irred ha).elim
    · cases hb
      rfl
  | quotIndIota =>
    rcases WHRed.quotInd_inv h₂ with ⟨a', ha, rfl⟩ | ⟨l', α', r', b, hb, rfl⟩
    · exact (WHRed.quotMk_irred ha).elim
    · cases hb
      rfl

end

/-! ## Weak-head neutrals and normal forms with recursors -/

/-- Weak-head neutrals: a variable or an opaque constant applied to arguments, or a recursor
or quotient eliminator on a weak-head neutral major. -/
inductive IsNe2 {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Prop
  | var {n : Nat} (v : Var n) : IsNe2 (.var v)
  | opaque {n k : Nat} (η : Head ζ (.const .opaque k)) (ls : Fin k → Level ℓ) :
      IsNe2 (.const η ls : Expr ζ ℓ n)
  | app {n : Nat} {f : Expr ζ ℓ n} (a : Expr ζ ℓ n) : IsNe2 f → IsNe2 (.app f a)
  | recr {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
      (ms : Fin ι.nsorts → Expr ζ ℓ n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n)
      (is : Fin (ι.nindices s) → Expr ζ ℓ n) {maj : Expr ζ ℓ n} :
      IsNe2 maj → IsNe2 (.recr η s ls l ps ms mins is maj)
  | quotLift {n : Nat} (η : Head ζ .quot) (l₁ l₂ : Level ℓ) (α r β f h : Expr ζ ℓ n)
      {a : Expr ζ ℓ n} : IsNe2 a → IsNe2 (.quotLift η l₁ l₂ α r β f h a)
  | quotInd {n : Nat} (η : Head ζ .quot) (l : Level ℓ) (α r β f : Expr ζ ℓ n) {a : Expr ζ ℓ n} :
      IsNe2 a → IsNe2 (.quotInd η l α r β f a)

/-- Weak-head normal forms. -/
inductive Whnf2 {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Prop
  | sort {n : Nat} (l : Level ℓ) : Whnf2 (.sort l : Expr ζ ℓ n)
  | forallE {n : Nat} (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) : Whnf2 (.forallE A B)
  | lam {n : Nat} (A : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)) : Whnf2 (.lam A b)
  | ind {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
      (is : Fin (ι.nindices s) → Expr ζ ℓ n) : Whnf2 (.ind η s ls ps is)
  | ctor {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
      (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
      (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) :
      Whnf2 (.ctor η s c ls ps fds recFds)
  | quot {n : Nat} (η : Head ζ .quot) (l : Level ℓ) (α r : Expr ζ ℓ n) :
      Whnf2 (.quot η l α r)
  | quotMk {n : Nat} (η : Head ζ .quot) (l : Level ℓ) (α r a : Expr ζ ℓ n) :
      Whnf2 (.quotMk η l α r a)
  | ne {n : Nat} {e : Expr ζ ℓ n} : IsNe2 e → Whnf2 e

/-- The weak-head neutrals of `Norm1Whnf.lean` are weak-head neutrals. -/
theorem IsNe.toIsNe2 {n : Nat} {e : Expr ζ 0 n} (h : IsNe e) : IsNe2 e := by
  induction h with
  | var v => exact .var v
  | «opaque» η ls => exact .opaque η ls
  | app a _ ih => exact .app a ih

theorem Whnf.toWhnf2 {n : Nat} {e : Expr ζ 0 n} (h : Whnf e) : Whnf2 e := by
  cases h with
  | sort l => exact .sort l
  | forallE A B => exact .forallE A B
  | lam A b => exact .lam A b
  | ne h => exact .ne h.toIsNe2

section
variable {ℓ : Nat}

theorem IsNe2.irred {n : Nat} {e y : Expr ζ ℓ n} (hn : IsNe2 e) : ¬ E ⊢ e ⤳ y := by
  intro h
  induction hn generalizing y with
  | var v =>
    generalize hx : Expr.var v = x at h
    cases h with
    | frame h' => rename_i K; cases K <;> simp only [Frame.plug] at hx <;> cases hx
    | beta => cases hx
    | zeta => cases hx
    | delta => cases hx
    | iota => cases hx
    | quotIota => cases hx
    | quotIndIota => cases hx
  | «opaque» η ls =>
    generalize hx : Expr.const η ls = x at h
    cases h with
    | frame h' => rename_i K; cases K <;> simp only [Frame.plug] at hx <;> cases hx
    | beta => cases hx
    | zeta => cases hx
    | delta => cases hx
    | iota => cases hx
    | quotIota => cases hx
    | quotIndIota => cases hx
  | app a hf ih =>
    rcases WHRed.app_inv' h with ⟨f', hf', rfl⟩ | ⟨t, b, rfl, rfl⟩
    · exact ih hf'
    · cases hf
  | recr η s ls l ps ms mins is hm ih =>
    rcases WHRed.recr_inv h with ⟨m', hm', rfl⟩ | ⟨c, ls₂, ps₂, fds, recFds, rfl, rfl⟩
    · exact ih hm'
    · cases hm
  | quotLift η l₁ l₂ α r β f hh ha ih =>
    rcases WHRed.quotLift_inv h with ⟨a', ha', rfl⟩ | ⟨l', α', r', b, rfl, rfl⟩
    · exact ih ha'
    · cases ha
  | quotInd η l α r β f ha ih =>
    rcases WHRed.quotInd_inv h with ⟨a', ha', rfl⟩ | ⟨l', α', r', b, rfl, rfl⟩
    · exact ih ha'
    · cases ha

/-- Weak-head normal forms are irreducible. -/
theorem Whnf2.irred {n : Nat} {e y : Expr ζ ℓ n} (hw : Whnf2 e) : ¬ E ⊢ e ⤳ y := by
  intro h
  cases hw with
  | ne hn => exact hn.irred h
  | lam A b => exact WHRed.lam_irred' h
  | ctor => exact WHRed.ctor_irred h
  | quotMk => exact WHRed.quotMk_irred h
  | sort l =>
    generalize hx : Expr.sort l = x at h
    cases h with
    | frame h' => rename_i K; cases K <;> simp only [Frame.plug] at hx <;> cases hx
    | beta => cases hx
    | zeta => cases hx
    | delta => cases hx
    | iota => cases hx
    | quotIota => cases hx
    | quotIndIota => cases hx
  | forallE A B =>
    generalize hx : Expr.forallE A B = x at h
    cases h with
    | frame h' => rename_i K; cases K <;> simp only [Frame.plug] at hx <;> cases hx
    | beta => cases hx
    | zeta => cases hx
    | delta => cases hx
    | iota => cases hx
    | quotIota => cases hx
    | quotIndIota => cases hx
  | ind η s ls ps is =>
    generalize hx : Expr.ind η s ls ps is = x at h
    cases h with
    | frame h' => rename_i K; cases K <;> simp only [Frame.plug] at hx <;> cases hx
    | beta => cases hx
    | zeta => cases hx
    | delta => cases hx
    | iota => cases hx
    | quotIota => cases hx
    | quotIndIota => cases hx
  | quot η l α r =>
    generalize hx : Expr.quot η l α r = x at h
    cases h with
    | frame h' => rename_i K; cases K <;> simp only [Frame.plug] at hx <;> cases hx
    | beta => cases hx
    | zeta => cases hx
    | delta => cases hx
    | iota => cases hx
    | quotIota => cases hx
    | quotIndIota => cases hx

/-- A reduction sequence to a weak-head normal form passes through every reduct. -/
theorem WHRedS.to_whnf2 {n : Nat} {t s w : Expr ζ ℓ n} (hw : Whnf2 w) (htw : E ⊢ t ⤳* w)
    (hts : E ⊢ t ⤳* s) : E ⊢ s ⤳* w := by
  induction hts using ReflTransGen.head_induction_on generalizing w with
  | refl => exact htw
  | head h _ ih =>
    rcases ReflTransGen.cases_head htw with rfl | ⟨c, hc, hcw⟩
    · exact (hw.irred h).elim
    · rw [← WHRed.det' h hc] at hcw; exact ih hw hcw

/-- **The weak-head normal form of a term is unique.** -/
theorem WhNf2.det {n : Nat} {t w w' : Expr ζ ℓ n} (hw : Whnf2 w) (hw' : Whnf2 w')
    (h : E ⊢ t ⤳* w) (h' : E ⊢ t ⤳* w') : w = w' := by
  have h2 := WHRedS.to_whnf2 hw h h'
  rcases ReflTransGen.cases_head h2 with h3 | ⟨c, hc, _⟩
  · exact h3.symm
  · exact (hw'.irred hc).elim

end

/-! ## Reduction under substitution -/

section
variable {ℓ : Nat}

theorem WHRed.subst' : ∀ {n m : Nat} {e e' : Expr ζ ℓ n} (σ : Subst ζ ℓ n m), E ⊢ e ⤳ e' →
    E ⊢ e.subst σ ⤳ e'.subst σ := by
  intro n m e e' σ h
  induction h generalizing m with
  | @frame _ _ K _ ih =>
    cases K with
    | app a => exact WHRed.frame (K := .app (a.subst σ)) (ih σ)
    | recr η s ls l ps ms mins is =>
      exact WHRed.frame (K := .recr η s ls l (fun p => (ps p).subst σ) (fun s => (ms s).subst σ)
        (fun s c => (mins s c).subst σ) (fun i => (is i).subst σ)) (ih σ)
    | quotLift η l₁ l₂ α r β f hh =>
      exact WHRed.frame (K := .quotLift η l₁ l₂ (α.subst σ) (r.subst σ) (β.subst σ) (f.subst σ)
        (hh.subst σ)) (ih σ)
    | quotInd η l α r β f =>
      exact WHRed.frame (K := .quotInd η l (α.subst σ) (r.subst σ) (β.subst σ) (f.subst σ))
        (ih σ)
  | beta =>
    simp only [Expr.subst, Expr.inst_subst]
    exact .beta
  | zeta =>
    simp only [Expr.subst, Expr.inst_subst]
    exact .zeta
  | delta =>
    simp only [Expr.subst, Expr.wkClosed_subst]
    exact .delta
  | iota =>
    simp only [Expr.subst, Inductive.iotaRhs_subst]
    exact .iota
  | quotIota =>
    simp only [Expr.subst]
    exact .quotIota
  | quotIndIota =>
    simp only [Expr.subst]
    exact .quotIndIota

theorem WHRedS.subst' {n m : Nat} {e e' : Expr ζ ℓ n} (σ : Subst ζ ℓ n m) (h : E ⊢ e ⤳* e') :
    E ⊢ e.subst σ ⤳* e'.subst σ := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (WHRed.subst' σ h)

end

theorem WHRedS.ren' {n m : Nat} {e e' : Expr ζ 0 n} (ρ : Ren n m) (h : E ⊢ e ⤳* e') :
    E ⊢ Norm.ren ρ e ⤳* Norm.ren ρ e' :=
  WHRedS.subst' (renS ρ) h

theorem WHRedS.recr {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' : Expr ζ 0 n} (h : E ⊢ maj ⤳* maj') :
    E ⊢ .recr η s ls l ps ms mins is maj ⤳* .recr η s ls l ps ms mins is maj' :=
  WHRedS.frame (K := .recr η s ls l ps ms mins is) h

theorem IsNe2.rename {m n : Nat} (ρ : Ren m n) : ∀ {e : Expr ζ 0 m}, IsNe2 e → IsNe2 (ren ρ e)
  | _, .var v => .var (ρ v)
  | _, .opaque η ls => .opaque η ls
  | _, .app a h => .app _ (h.rename ρ)
  | _, .recr η s ls l ps ms mins is h => .recr _ _ _ _ _ _ _ _ (h.rename ρ)
  | _, .quotLift η l₁ l₂ α r β f hh h => .quotLift _ _ _ _ _ _ _ _ (h.rename ρ)
  | _, .quotInd η l α r β f h => .quotInd _ _ _ _ _ _ (h.rename ρ)

/-! ## Spine comparison of neutrals with recursor heads -/

/-- Neutral spines with the same head and pairwise `≡` arguments; a recursor head compares its
block, sort and levels syntactically, its parameters, motives, minors and indices by `≡`, and its
major by the spine comparison or, when the major is a proof, by `≡` (proof irrelevance). -/
inductive NeEq2 (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) : Expr ζ 0 n → Expr ζ 0 n → Prop
  | var (v : Var n) : NeEq2 E Γ (.var v) (.var v)
  | opaque {k : Nat} (η : Head ζ (.const .opaque k)) (ls : Fin k → Level 0) :
      NeEq2 E Γ (.const η ls) (.const η ls)
  | app {f f' a a' A : Expr ζ 0 n} : NeEq2 E Γ f f' → E[Γ] ⊢ a ≡ a' : A →
      NeEq2 E Γ (.app f a) (.app f' a')
  | recr {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
      {ms ms' : Fin ι.nsorts → Expr ζ 0 n}
      {mins mins' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
      {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' : Expr ζ 0 n} :
      (∀ p, ∃ A, E[Γ] ⊢ ps p ≡ ps' p : A) → (∀ s, ∃ A, E[Γ] ⊢ ms s ≡ ms' s : A) →
      (∀ s c, ∃ A, E[Γ] ⊢ mins s c ≡ mins' s c : A) → (∀ i, ∃ A, E[Γ] ⊢ is i ≡ is' i : A) →
      (∃ T, E[Γ] ⊢ maj ≡ maj' : T) → NeEq2 E Γ maj maj' →
      NeEq2 E Γ (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps' ms' mins' is' maj')
  | recrP {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
      {ms ms' : Fin ι.nsorts → Expr ζ 0 n}
      {mins mins' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
      {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' P : Expr ζ 0 n} :
      (∀ p, ∃ A, E[Γ] ⊢ ps p ≡ ps' p : A) → (∀ s, ∃ A, E[Γ] ⊢ ms s ≡ ms' s : A) →
      (∀ s c, ∃ A, E[Γ] ⊢ mins s c ≡ mins' s c : A) → (∀ i, ∃ A, E[Γ] ⊢ is i ≡ is' i : A) →
      IsNe2 maj → IsNe2 maj' → E[Γ] ⊢ P : .prop → E[Γ] ⊢ maj ≡ maj' : P →
      NeEq2 E Γ (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps' ms' mins' is' maj')

section
variable {n : Nat} {Γ : Ctx ζ 0 0 n}

theorem NeEq.toNeEq2 {e e' : Expr ζ 0 n} (h : NeEq E Γ e e') : NeEq2 E Γ e e' := by
  induction h with
  | var v => exact .var v
  | «opaque» η ls => exact .opaque η ls
  | app _ ha ih => exact .app ih ha

theorem NeEq2.isNe2 {e e' : Expr ζ 0 n} (h : NeEq2 E Γ e e') : IsNe2 e ∧ IsNe2 e' := by
  induction h with
  | var v => exact ⟨.var v, .var v⟩
  | «opaque» η ls => exact ⟨.opaque η ls, .opaque η ls⟩
  | app _ _ ih => exact ⟨.app _ ih.1, .app _ ih.2⟩
  | recr _ _ _ _ _ _ ih => exact ⟨.recr _ _ _ _ _ _ _ _ ih.1, .recr _ _ _ _ _ _ _ _ ih.2⟩
  | recrP _ _ _ _ h1 h2 => exact ⟨.recr _ _ _ _ _ _ _ _ h1, .recr _ _ _ _ _ _ _ _ h2⟩

private theorem symmEx {α : Type} {x x' : α → Expr ζ 0 n}
    (h : ∀ a, ∃ A, E[Γ] ⊢ x a ≡ x' a : A) : ∀ a, ∃ A, E[Γ] ⊢ x' a ≡ x a : A :=
  fun a => let ⟨A, h⟩ := h a; ⟨A, h.symm⟩

theorem NeEq2.symm {e e' : Expr ζ 0 n} (h : NeEq2 E Γ e e') : NeEq2 E Γ e' e := by
  induction h with
  | var v => exact .var v
  | «opaque» η ls => exact .opaque η ls
  | app _ ha ih => exact .app ih ha.symm
  | recr hp hm hmin hi hT _ ih =>
    exact .recr (symmEx hp) (symmEx hm) (fun s => symmEx (hmin s)) (symmEx hi)
      (let ⟨T, h⟩ := hT; ⟨T, h.symm⟩) ih
  | recrP hp hm hmin hi h1 h2 hP hmaj =>
    exact .recrP (symmEx hp) (symmEx hm) (fun s => symmEx (hmin s)) (symmEx hi) h2 h1 hP hmaj.symm

private theorem transEx (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {α : Type} {x x' x'' : α → Expr ζ 0 n}
    (h : ∀ a, ∃ A, E[Γ] ⊢ x a ≡ x' a : A) (h' : ∀ a, ∃ A, E[Γ] ⊢ x' a ≡ x'' a : A) :
    ∀ a, ∃ A, E[Γ] ⊢ x a ≡ x'' a : A := fun a =>
  let ⟨A, h⟩ := h a
  let ⟨_, h'⟩ := h' a
  ⟨A, h.trans ((Defeq.uniqTy hE hΓ h'.left h.right).conv h')⟩

/-- The majors of two comparable recursor spines that are both proofs are `≡`. -/
theorem NeEq2.trans (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e e' e'' : Expr ζ 0 n}
    (h : NeEq2 E Γ e e') (h' : NeEq2 E Γ e' e'') : NeEq2 E Γ e e'' := by
  induction h generalizing e'' with
  | var v => exact h'
  | «opaque» η ls => exact h'
  | app _ ha ih =>
    cases h' with
    | app hf' ha' =>
      exact .app (ih hf') (ha.trans ((Defeq.uniqTy hE hΓ ha'.left ha.right).conv ha'))
  | recr hp hm hmin hi hT hmaj ih =>
    obtain ⟨T, hT⟩ := hT
    cases h' with
    | recr hp' hm' hmin' hi' hT' hmaj' =>
      obtain ⟨T', hT'⟩ := hT'
      exact .recr (transEx hE hΓ hp hp') (transEx hE hΓ hm hm')
        (fun s => transEx hE hΓ (hmin s) (hmin' s)) (transEx hE hΓ hi hi')
        ⟨T, hT.trans ((Defeq.uniqTy hE hΓ hT'.left hT.right).conv hT')⟩ (ih hmaj')
    | recrP hp' hm' hmin' hi' h1 h2 hP hmaj' =>
      exact .recrP (transEx hE hΓ hp hp') (transEx hE hΓ hm hm')
        (fun s => transEx hE hΓ (hmin s) (hmin' s)) (transEx hE hΓ hi hi') hmaj.isNe2.1 h2 hP
        (((Defeq.uniqTy hE hΓ hT.right hmaj'.left).conv hT).trans hmaj')
  | recrP hp hm hmin hi h1 h2 hP hmaj =>
    cases h' with
    | recr hp' hm' hmin' hi' hT' hmaj' =>
      obtain ⟨T', hT'⟩ := hT'
      exact .recrP (transEx hE hΓ hp hp') (transEx hE hΓ hm hm')
        (fun s => transEx hE hΓ (hmin s) (hmin' s)) (transEx hE hΓ hi hi') h1 hmaj'.isNe2.2 hP
        (hmaj.trans ((Defeq.uniqTy hE hΓ hT'.left hmaj.right).conv hT'))
    | recrP hp' hm' hmin' hi' h1' h2' hP' hmaj' =>
      exact .recrP (transEx hE hΓ hp hp') (transEx hE hΓ hm hm')
        (fun s => transEx hE hΓ (hmin s) (hmin' s)) (transEx hE hΓ hi hi') h1 h2' hP
        (hmaj.trans ((Defeq.uniqTy hE hΓ hmaj'.left hmaj.right).conv hmaj'))
end

section
variable {n : Nat} {Γ : Ctx ζ 0 0 n}

private theorem renEx {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m} (hρ : TRen E Δ Γ ρ) {α : Type}
    {x x' : α → Expr ζ 0 n} (h : ∀ a, ∃ A, E[Γ] ⊢ x a ≡ x' a : A) :
    ∀ a, ∃ A, E[Δ] ⊢ ren ρ (x a) ≡ ren ρ (x' a) : A :=
  fun a => let ⟨_, h⟩ := h a; ⟨_, hρ.defeq h⟩

theorem NeEq2.ren {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m} (hρ : TRen E Δ Γ ρ)
    {e e' : Expr ζ 0 n} (h : NeEq2 E Γ e e') : NeEq2 E Δ (ren ρ e) (ren ρ e') := by
  induction h with
  | var v => exact .var (ρ v)
  | «opaque» η ls => exact .opaque η ls
  | app _ ha ih => exact .app ih (hρ.defeq ha)
  | recr hp hm hmin hi hT _ ih =>
    obtain ⟨T, hT⟩ := hT
    exact .recr (renEx hρ hp) (renEx hρ hm) (fun s => renEx hρ (hmin s)) (renEx hρ hi)
      ⟨_, hρ.defeq hT⟩ ih
  | recrP hp hm hmin hi h1 h2 hP hmaj =>
    exact .recrP (renEx hρ hp) (renEx hρ hm) (fun s => renEx hρ (hmin s)) (renEx hρ hi)
      (h1.rename ρ) (h2.rename ρ) (hρ.defeq hP) (hρ.defeq hmaj)

end

/-- Both terms reduce to weak-head neutrals with comparable spines (recursor heads allowed). -/
def NeR2 (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (t t' : Expr ζ 0 n) : Prop :=
  ∃ e e', E ⊢ t ⤳* e ∧ E ⊢ t' ⤳* e' ∧ NeEq2 E Γ e e'

section
variable {n : Nat} {Γ : Ctx ζ 0 0 n}

theorem NeR2.symm {t t' : Expr ζ 0 n} (h : NeR2 E Γ t t') : NeR2 E Γ t' t := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨e', e, h2, h1, h3.symm⟩

theorem NeR2.trans (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t t' t'' : Expr ζ 0 n}
    (h : NeR2 E Γ t t') (h' : NeR2 E Γ t' t'') : NeR2 E Γ t t'' := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  obtain ⟨f, f', g1, g2, g3⟩ := h'
  have := WhNf2.det (.ne h3.isNe2.2) (.ne g3.isNe2.1) h2 g1
  subst this
  exact ⟨e, f', h1, g2, h3.trans hE hΓ g3⟩

theorem NeR2.ren {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m} (hρ : TRen E Δ Γ ρ)
    {t t' : Expr ζ 0 n} (h : NeR2 E Γ t t') : NeR2 E Δ (ren ρ t) (ren ρ t') := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨_, _, WHRedS.ren' ρ h1, WHRedS.ren' ρ h2, h3.ren hρ⟩

theorem NeR2.head {t s t' : Expr ζ 0 n} (hts : E ⊢ t ⤳* s) (h : NeR2 E Γ s t') :
    NeR2 E Γ t t' := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨e, e', hts.trans h1, h2, h3⟩

theorem NeR.toNeR2 {t t' : Expr ζ 0 n} (h : NeR E Γ t t') : NeR2 E Γ t t' := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨e, e', h1, h2, h3.toNeEq2⟩

/-- A recursor whose major reduces to a weak-head neutral reduces to a weak-head neutral with a
recursor head. -/
theorem NeR2.recr {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
    {ms ms' : Fin ι.nsorts → Expr ζ 0 n}
    {mins mins' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' : Expr ζ 0 n} (hE : EnvWF E)
    (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, ∃ A, E[Γ] ⊢ ps p ≡ ps' p : A) (hm : ∀ s, ∃ A, E[Γ] ⊢ ms s ≡ ms' s : A)
    (hmin : ∀ s c, ∃ A, E[Γ] ⊢ mins s c ≡ mins' s c : A)
    (hi : ∀ i, ∃ A, E[Γ] ⊢ is i ≡ is' i : A) {T : Expr ζ 0 n} (hT : E[Γ] ⊢ maj ≡ maj' : T)
    (h : NeR2 E Γ maj maj') :
    NeR2 E Γ (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps' ms' mins' is' maj') := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  refine ⟨_, _, WHRedS.recr h1, WHRedS.recr h2, .recr hp hm hmin hi ?_ h3⟩
  exact ⟨T, ((WHRedS.defeq hE hΓ h1 hT.left).symm.trans hT).trans
    (WHRedS.defeq hE hΓ h2 hT.right)⟩

end

/-! ## Witnesses -/

section Witnesses
open CaseTrees.Indexed.NatBlock

variable {ηN : Head ζ (.inductive natSig)}

/-- ι on `Nat.rec` at `Nat.succ Nat.zero`: the reduct is the successor minor applied to the field
`Nat.zero` and the induction hypothesis `Nat.rec … Nat.zero`, and it is the only reduct. -/
theorem iota_nat_succ_zero (hb : (E.get ηN).block = natBlock) {n : Nat} (l : Level 0)
    (ms : Fin 1 → Expr ζ 0 n) (mins : (s : Fin 1) → Fin 2 → Expr ζ 0 n) :
    (E ⊢ .recr ηN 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (succT ηN (zeroT ηN)) ⤳
        .app (.app (mins 0 1) (zeroT ηN))
          (.recr ηN 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (zeroT ηN))) ∧
      ∀ y, (E ⊢ .recr ηN 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (succT ηN (zeroT ηN)) ⤳ y) →
        y = .app (.app (mins 0 1) (zeroT ηN))
          (.recr ηN 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (zeroT ηN)) := by
  have h : E ⊢ .recr ηN 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (succT ηN (zeroT ηN)) ⤳
      .app (.app (mins 0 1) (zeroT ηN))
        (.recr ηN 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (zeroT ηN)) := by
    have := WHRed.iota (E := E) (η := ηN) (ls₁ := Fin.elim0) (ls₂ := Fin.elim0) (l := l)
      (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms := ms) (mins := mins) (s := 0) (c := 1)
      (is := Fin.elim0) (fds := Fin.elim0) (recFds := ![zeroT ηN])
    convert this using 1
    · rfl
    · rw [hb]
      simp only [Inductive.iotaRhs, Expr.apps_zero, Expr.apps_last]
      congr 1
      simp only [Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH]
      congr 1
      funext i
      exact i.elim0
  exact ⟨h, fun y hy => WHRed.det' hy h⟩

/-- A `Nat.rec` on a variable is a weak-head neutral, irreducible, and its spine is comparable
with itself. -/
theorem stuck_nat_rec {n : Nat} (l : Level 0) (ms : Fin 1 → Expr ζ 0 n)
    (mins : (s : Fin 1) → Fin 2 → Expr ζ 0 n) (v : Var n) :
    IsNe2 (.recr ηN 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (.var v)) ∧
      Whnf2 (.recr ηN 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (.var v)) ∧
      ∀ y, ¬ E ⊢ .recr ηN 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (.var v) ⤳ y :=
  have h := IsNe2.recr ηN 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (.var v)
  ⟨h, .ne h, fun _ => h.irred⟩

end Witnesses

end NaturalModel.Norm
