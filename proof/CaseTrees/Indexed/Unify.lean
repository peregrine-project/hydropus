import CaseTrees.Correct

/-!
# Unification steps as equivalences of telescopes

Telescopes are closed Metalean contexts `Ctx ζ ℓ 0 n`; a map of telescopes `Δ → Δ'` is a
substitution `Subst ζ ℓ m n` (the terms of the variables of `Δ'` over `Δ`), typed by
`E[Δ] ⊢ f ⊣ Δ'`.

* `DefEquiv E Δ Δ'`: an equivalence of telescopes, a pair of typed maps `f : Δ → Δ'`,
  `g : Δ' → Δ` whose two composites are **definitionally** the identity
  (`E[Δ] ⊢ g.comp f ≡ Subst.id ⊣ Δ`, `E[Δ'] ⊢ f.comp g ≡ Subst.id ⊣ Δ'`).
* `Unifier E Δ Δ'`: what the elaboration consumes, in the form of Cockx–Devriese–Piessens'
  unification rules: the map `g : Δ' → Δ` (the unifier, a substitution that solves the
  equations) and a dependent eliminator `elim` that turns a term `b` of `T[g]` over `Δ'` into a
  term of `T` over `Δ` (given the level `u` of `T : Sort u`, which eliminators such as `Eq.rec`
  carry), with the computation rule `(elim u T b)[g] ≡ b` (definitional). For the
  solution step the other composite is only propositional (`x ↦ t ↦ x` is the identity up to the
  equation `x = t`), which is why the elaborator needs `elim` and not a map `f`.
  `DefEquiv.toUnifier` makes every definitional equivalence a unifier (`elim T b := b[f]`).
* `Unifier.id`, `Unifier.comp`: unifiers compose.
* `EqPkg E ℓ`: the equality type in `Prop` that the steps use (Lean's `Eq`): its formation,
  `refl`, their substitution laws and typing. It is a named hypothesis of the steps (a field of the
  package), not proved here from a concrete block; Metalean's environments do not provide `Eq` as
  a primitive (the quotient declaration only names its head).
* The steps:
  - deletion (`deletion`): `Δ, e : t = t  ≃  Δ`, definitional in both directions: `e ≡ refl t`
    by proof irrelevance (Lean's UIP in `Prop`);
  - injectivity (`propEquiv`, used with `NoConfPkg.inj`/`NoConfPkg.cong`): `Δ, e : c ā = c b̄ ≃
    Δ, e' : ā = b̄` for one-argument constructors, definitional in both directions (both
    telescopes extend `Δ` by a proposition and the two propositions imply each other);
  - conflict (`Conflict`, `conflict`): `Δ, e : c₁ ā = c₂ b̄` with `c₁ ≠ c₂` is equivalent to the
    empty telescope: every type is inhabited over it (by `noConfusion`, a field of `NoConfPkg`);
  - solution: `Solution.lean` (`solBasic_ok`, `solution_ok`, from `Eq.rec`) and, in every
    environment containing `Eq`, `EqBlock.solution_eq`; `solSubst`/`solU` below are the data of
    the step in the shape `Γ, x, Θ(x), e : x = t` used by the clause-level tests of `Test.lean`
    (the shape `Γ, x, e : t = x, Θ` of `solution_ok` is reached from it by `symmetry` and a
    reordering, as in `TestHead.lean`).
-/

namespace CaseTrees.Indexed

open Metalean

variable {ζ : Sigs} {ℓ : Nat}

/-! ## Equivalences and unifiers -/

/-- An equivalence of telescopes whose composites are definitionally the identity. -/
structure DefEquiv (E : Env ζ) {n m : Nat} (Δ : Ctx ζ ℓ 0 n) (Δ' : Ctx ζ ℓ 0 m) where
  /-- `Δ → Δ'` -/
  f : Subst ζ ℓ m n
  /-- `Δ' → Δ` -/
  g : Subst ζ ℓ n m
  okT : E[Δ] ⊢ ok → E[Δ'] ⊢ ok
  f_wf : E[Δ] ⊢ ok → E[Δ] ⊢ f ⊣ Δ'
  g_wf : E[Δ] ⊢ ok → E[Δ'] ⊢ g ⊣ Δ
  /-- `f ∘ g = id` on `Δ`: definitional. -/
  gf : E[Δ] ⊢ ok → E[Δ] ⊢ g.comp f ≡ Subst.id ⊣ Δ
  /-- `g ∘ f = id` on `Δ'`: definitional. -/
  fg : E[Δ] ⊢ ok → E[Δ'] ⊢ f.comp g ≡ Subst.id ⊣ Δ'

/-- The data of a unifier from `Δ` (variables and equations) to `Δ'`: the substitution
`g : Δ' → Δ` and the eliminator. -/
structure Unifier (ζ : Sigs) (ℓ n m : Nat) where
  g : Subst ζ ℓ n m
  elim : Level ℓ → Expr ζ ℓ n → Expr ζ ℓ m → Expr ζ ℓ n

/-- The laws of a unifier: `g` is typed, `elim` is typed, and `elim` computes on `g`
(definitionally). -/
structure Unifier.OK (E : Env ζ) {n m : Nat} (Δ : Ctx ζ ℓ 0 n) (Δ' : Ctx ζ ℓ 0 m)
    (U : Unifier ζ ℓ n m) : Prop where
  okT : E[Δ] ⊢ ok → E[Δ'] ⊢ ok
  g_wf : E[Δ] ⊢ ok → E[Δ'] ⊢ U.g ⊣ Δ
  elim_typed : ∀ {T : Expr ζ ℓ n} {b : Expr ζ ℓ m} {u : Level ℓ}, E[Δ] ⊢ ok →
    E[Δ] ⊢ T : .sort u → E[Δ'] ⊢ b : T.subst U.g → E[Δ] ⊢ U.elim u T b : T
  elim_beta : ∀ {T : Expr ζ ℓ n} {b : Expr ζ ℓ m} {u : Level ℓ}, E[Δ] ⊢ ok →
    E[Δ] ⊢ T : .sort u → E[Δ'] ⊢ b : T.subst U.g →
    E[Δ'] ⊢ (U.elim u T b).subst U.g ≡ b : T.subst U.g

variable {E : Env ζ}

/-- A definitional equivalence is a unifier, with `elim T b := b[f]`. -/
def DefEquiv.toUnifier {n m : Nat} {Δ : Ctx ζ ℓ 0 n} {Δ' : Ctx ζ ℓ 0 m}
    (eqv : DefEquiv E Δ Δ') : Unifier ζ ℓ n m :=
  ⟨eqv.g, fun _ _ b => b.subst eqv.f⟩

theorem DefEquiv.toUnifier_ok {n m : Nat} {Δ : Ctx ζ ℓ 0 n} {Δ' : Ctx ζ ℓ 0 m}
    (eqv : DefEquiv E Δ Δ') : eqv.toUnifier.OK E Δ Δ' where
  okT := eqv.okT
  g_wf := eqv.g_wf
  elim_typed := by
    intro T b u hΔ hT hb
    have h1 := hb.substitution (eqv.f_wf hΔ)
    rw [Expr.subst_subst] at h1
    have h2 := Defeq.substitution_congr hΔ (eqv.gf hΔ) hT
    rw [Expr.subst_id] at h2
    exact Defeq.defeqDF h2 h1
  elim_beta := by
    intro T b u hΔ hT hb
    have hΔ' := eqv.okT hΔ
    have hTg := hT.substitution (eqv.g_wf hΔ)
    have h1 := Defeq.substitution_congr hΔ' (eqv.fg hΔ) hb
    rw [Expr.subst_id] at h1
    have h2 := Defeq.substitution_congr hΔ' (eqv.fg hΔ) hTg
    rw [Expr.subst_id] at h2
    change E[Δ'] ⊢ (b.subst eqv.f).subst eqv.g ≡ b : T.subst eqv.g
    rw [Expr.subst_subst]
    exact Defeq.defeqDF h2 h1

/-- The identity unifier (no equation is touched). -/
def Unifier.id (n : Nat) : Unifier ζ ℓ n n := ⟨Subst.id, fun _ _ b => b⟩

theorem Unifier.id_ok {n : Nat} {Δ : Ctx ζ ℓ 0 n} : (Unifier.id n).OK E Δ Δ where
  okT h := h
  g_wf h := SubstWF.id h
  elim_typed := by
    intro T b u _ _ hb; simpa [Unifier.id] using hb
  elim_beta := by
    intro T b u _ _ hb; simpa [Unifier.id] using hb

/-- Composition of unifiers: first `U₁ : Δ ⇝ Δ'`, then `U₂ : Δ' ⇝ Δ''`. -/
def Unifier.comp {n m k : Nat} (U₁ : Unifier ζ ℓ n m) (U₂ : Unifier ζ ℓ m k) :
    Unifier ζ ℓ n k :=
  ⟨U₁.g.comp U₂.g, fun u T b => U₁.elim u T (U₂.elim u (T.subst U₁.g) b)⟩

theorem Unifier.comp_ok {n m k : Nat} {Δ : Ctx ζ ℓ 0 n} {Δ' : Ctx ζ ℓ 0 m}
    {Δ'' : Ctx ζ ℓ 0 k} {U₁ : Unifier ζ ℓ n m} {U₂ : Unifier ζ ℓ m k}
    (h₁ : U₁.OK E Δ Δ') (h₂ : U₂.OK E Δ' Δ'') : (U₁.comp U₂).OK E Δ Δ'' where
  okT h := h₂.okT (h₁.okT h)
  g_wf h := SubstWF.comp (h₁.g_wf h) (h₂.g_wf (h₁.okT h))
  elim_typed := by
    intro T b u hΔ hT hb
    have hΔ' := h₁.okT hΔ
    have hT' : E[Δ'] ⊢ T.subst U₁.g : .sort u := by
      simpa using hT.substitution (h₁.g_wf hΔ)
    have hb' : E[Δ''] ⊢ b : (T.subst U₁.g).subst U₂.g := by
      simpa [Unifier.comp] using hb
    exact h₁.elim_typed hΔ hT (h₂.elim_typed hΔ' hT' hb')
  elim_beta := by
    intro T b u hΔ hT hb
    have hΔ' := h₁.okT hΔ
    have hΔ'' := h₂.okT hΔ'
    have hT' : E[Δ'] ⊢ T.subst U₁.g : .sort u := by
      simpa using hT.substitution (h₁.g_wf hΔ)
    have hb' : E[Δ''] ⊢ b : (T.subst U₁.g).subst U₂.g := by
      simpa [Unifier.comp] using hb
    have hX := h₂.elim_typed hΔ' hT' hb'
    have e1 := (h₁.elim_beta hΔ hT hX).substitution (h₂.g_wf hΔ')
    have e2 := h₂.elim_beta hΔ' hT' hb'
    simp only [Unifier.comp, Expr.subst_subst] at e1 e2 ⊢
    exact e1.trans e2

/-! ## Telescopes extended by a proposition -/

theorem wk_extend_last_eq_id {n : Nat} :
    (Subst.wk.extend (.var (Fin.last n)) : Subst ζ ℓ (n + 1) (n + 1)) = Subst.id := by
  have h := Subst.extend_wk_comp (Subst.id : Subst ζ ℓ (n + 1) (n + 1))
  rw [Subst.comp_id] at h
  exact h

/-- A substitution that is the identity on `Δ` and sends the proof variable to another proof of
the same proposition is definitionally the identity (proof irrelevance). -/
theorem snoc_proof_substEq {n : Nat} {Δ : Ctx ζ ℓ 0 n} {P : Expr ζ ℓ n} {p : Expr ζ ℓ (n + 1)}
    (hΔ : E[Δ] ⊢ ok) (hP : E[Δ] ⊢ P : .prop) (hp : E[Δ.snoc P] ⊢ p : P.wk) :
    E[Δ.snoc P] ⊢ Subst.wk.extend p ≡ Subst.id ⊣ Δ.snoc P := by
  rw [← wk_extend_last_eq_id]
  have hPΔ : E[Δ.snoc P] ⊢ ok := .snoc hΔ ⟨_, hP⟩
  have hPw : E[Δ.snoc P] ⊢ P.wk : .prop := hP.wk P
  refine SubstEq.extend ?_ (SubstWF.wk P hΔ)
  rw [Expr.subst_wk]
  exact Defeq.proofIrrel hPw hp (CtxWF.varLast hPΔ)

/-- **Injectivity (general form).** Two extensions of `Δ` by propositions that imply each other
are definitionally equivalent telescopes. -/
def propEquiv {n : Nat} {Δ : Ctx ζ ℓ 0 n} {P Q : Expr ζ ℓ n} (pq qp : Expr ζ ℓ (n + 1))
    (hΔ : E[Δ] ⊢ ok) (hP : E[Δ] ⊢ P : .prop) (hQ : E[Δ] ⊢ Q : .prop)
    (hpq : E[Δ.snoc P] ⊢ pq : Q.wk) (hqp : E[Δ.snoc Q] ⊢ qp : P.wk) :
    DefEquiv E (Δ.snoc P) (Δ.snoc Q) where
  f := Subst.wk.extend pq
  g := Subst.wk.extend qp
  okT _ := .snoc hΔ ⟨_, hQ⟩
  f_wf _ := SubstEq.extend (by rw [Expr.subst_wk]; exact hpq) (SubstWF.wk P hΔ)
  g_wf _ := SubstEq.extend (by rw [Expr.subst_wk]; exact hqp) (SubstWF.wk Q hΔ)
  gf _ := by
    have hf : E[Δ.snoc P] ⊢ (Subst.wk.extend pq : Subst ζ ℓ (n + 1) (n + 1)) ⊣ Δ.snoc Q :=
      SubstEq.extend (by rw [Expr.subst_wk]; exact hpq) (SubstWF.wk P hΔ)
    have h1 := hqp.substitution hf
    rw [Expr.wk_subst_extend, Expr.subst_wk] at h1
    have : (Subst.wk.extend qp).comp (Subst.wk.extend pq) =
        (Subst.wk.extend (qp.subst (Subst.wk.extend pq)) : Subst ζ ℓ (n + 1) (n + 1)) := by
      rw [← Subst.extend_wk_comp ((Subst.wk.extend qp).comp (Subst.wk.extend pq))]
      congr 1
      · funext v; simp [Subst.comp, Subst.wk]
      · simp [Subst.comp]
    rw [this]
    exact snoc_proof_substEq hΔ hP h1
  fg _ := by
    have hg : E[Δ.snoc Q] ⊢ (Subst.wk.extend qp : Subst ζ ℓ (n + 1) (n + 1)) ⊣ Δ.snoc P :=
      SubstEq.extend (by rw [Expr.subst_wk]; exact hqp) (SubstWF.wk Q hΔ)
    have h1 := hpq.substitution hg
    rw [Expr.wk_subst_extend, Expr.subst_wk] at h1
    have : (Subst.wk.extend pq).comp (Subst.wk.extend qp) =
        (Subst.wk.extend (pq.subst (Subst.wk.extend qp)) : Subst ζ ℓ (n + 1) (n + 1)) := by
      rw [← Subst.extend_wk_comp ((Subst.wk.extend pq).comp (Subst.wk.extend qp))]
      congr 1
      · funext v; simp [Subst.comp, Subst.wk]
      · simp [Subst.comp]
    rw [this]
    exact snoc_proof_substEq hΔ hQ h1

/-! ## The equality type -/

/-- Lean's `Eq` as the steps use it: a proposition `eq u A a b` (for `A : Sort u`) with `refl`,
both commuting with substitution, typed. In Metalean, `Eq` is the inductive family with
parameters `A a`, one index `b` and the constructor `refl`; `eq u A a b` is then
`.ind ηEq 0 ![u] ![A, a] ![b]`, for which the substitution laws hold by the definition of
`Expr.subst`. A package is a hypothesis of the theorems that use it. -/
structure EqPkg (E : Env ζ) (ℓ : Nat) where
  eq : {n : Nat} → Level ℓ → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n
  refl : {n : Nat} → Level ℓ → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n
  eq_subst : ∀ {n m : Nat} (σ : Subst ζ ℓ n m) (u : Level ℓ) (A a b : Expr ζ ℓ n),
    (eq u A a b).subst σ = eq u (A.subst σ) (a.subst σ) (b.subst σ)
  refl_subst : ∀ {n m : Nat} (σ : Subst ζ ℓ n m) (u : Level ℓ) (A a : Expr ζ ℓ n),
    (refl u A a).subst σ = refl u (A.subst σ) (a.subst σ)
  eq_congr : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} {A a a' b b' : Expr ζ ℓ n},
    E[Γ] ⊢ A : .sort u → E[Γ] ⊢ a ≡ a' : A → E[Γ] ⊢ b ≡ b' : A →
    E[Γ] ⊢ eq u A a b ≡ eq u A a' b' : .prop
  refl_typed : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} {A a : Expr ζ ℓ n},
    E[Γ] ⊢ A : .sort u → E[Γ] ⊢ a : A → E[Γ] ⊢ refl u A a : eq u A a a
  /-- `Eq.symm` -/
  symm : {n : Nat} → Level ℓ → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n
  symm_typed : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} {A a b e : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ A : .sort u → E[Γ] ⊢ a : A → E[Γ] ⊢ b : A → E[Γ] ⊢ e : eq u A a b →
    E[Γ] ⊢ symm u A a b e : eq u A b a

theorem EqPkg.eq_typed (Q : EqPkg E ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ}
    {A a b : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort u) (ha : E[Γ] ⊢ a : A) (hb : E[Γ] ⊢ b : A) :
    E[Γ] ⊢ Q.eq u A a b : .prop :=
  Q.eq_congr hA ha hb

theorem EqPkg.eq_wk (Q : EqPkg E ℓ) {n : Nat} (u : Level ℓ) (A a b : Expr ζ ℓ n) :
    (Q.eq u A a b).wk = Q.eq u A.wk a.wk b.wk := by
  simp only [← Expr.subst_wk, Q.eq_subst]

theorem EqPkg.refl_wk (Q : EqPkg E ℓ) {n : Nat} (u : Level ℓ) (A a : Expr ζ ℓ n) :
    (Q.refl u A a).wk = Q.refl u A.wk a.wk := by
  simp only [← Expr.subst_wk, Q.refl_subst]

/-- **Deletion.** `Δ, e : t = t ≃ Δ`, definitionally in both directions: `f` forgets `e`, `g`
sends it to `refl t`, and `e ≡ refl t` by proof irrelevance. -/
def deletion (Q : EqPkg E ℓ) {n : Nat} {Δ : Ctx ζ ℓ 0 n} {u : Level ℓ} {A t : Expr ζ ℓ n}
    (hΔ : E[Δ] ⊢ ok) (hA : E[Δ] ⊢ A : .sort u) (ht : E[Δ] ⊢ t : A) :
    DefEquiv E (Δ.snoc (Q.eq u A t t)) Δ where
  f := Subst.wk
  g := Subst.id.extend (Q.refl u A t)
  okT _ := hΔ
  f_wf _ := SubstWF.wk _ hΔ
  g_wf _ := SubstEq.extend (by rw [Expr.subst_id]; exact Q.refl_typed hA ht) (SubstWF.id hΔ)
  gf _ := by
    have hP := Q.eq_typed hA ht ht
    have hr := (Q.refl_typed hA ht).wk (Q.eq u A t t)
    have : (Subst.id.extend (Q.refl u A t)).comp Subst.wk =
        (Subst.wk.extend (Q.refl u A t).wk : Subst ζ ℓ (n + 1) (n + 1)) := by
      rw [← Subst.extend_wk_comp ((Subst.id.extend (Q.refl u A t)).comp Subst.wk)]
      congr 1
      · funext v; simp [Subst.comp, Subst.wk, Subst.id]
      · simp [Subst.comp, Expr.subst_wk]
    rw [this]
    exact snoc_proof_substEq hΔ hP hr
  fg _ := by
    have : (Subst.wk : Subst ζ ℓ n (n + 1)).comp (Subst.id.extend (Q.refl u A t)) = Subst.id := by
      funext v; simp [Subst.comp, Subst.wk]
    rw [this]
    exact SubstWF.id hΔ

/-! ## Constructors of the index type: injectivity and conflict -/

/-- An absurd telescope: every type over it is inhabited. A unification problem that reaches a
conflict is equivalent to the empty telescope; the elaboration uses the inhabitant of the branch's
type. -/
structure Conflict (E : Env ζ) {n : Nat} (Δ : Ctx ζ ℓ 0 n) where
  absurd : Level ℓ → Expr ζ ℓ n → Expr ζ ℓ n
  typed : ∀ {T : Expr ζ ℓ n} {u : Level ℓ}, E[Δ] ⊢ ok → E[Δ] ⊢ T : .sort u →
    E[Δ] ⊢ absurd u T : T

/-- `noConfusion` for two constructors `c₁ c₂` of an index type `A` with one argument each (of type
`B₁`, `B₂`; a constructor without argument is the case of a unit argument): for `c₁ = c₂` (the same
constructor, `B₁ = B₂ = B`) injectivity `c a = c b → a = b` and its converse `congrArg c`; for
`c₁ ≠ c₂` the eliminator from `c₁ a = c₂ b` into any type. The terms are functions of the
expressions they apply to, commuting with substitution as far as the typing rules below need.
Lean defines `noConfusion` from `casesOn` (`Nat.noConfusion`); as for `EqPkg`, the package is a
hypothesis. -/
structure NoConfPkg (E : Env ζ) (Q : EqPkg E ℓ) where
  /-- the index type and its level -/
  A : {n : Nat} → Expr ζ ℓ n
  u : Level ℓ
  /-- constructors `c₁ c₂ : B → A` -/
  B₁ : {n : Nat} → Expr ζ ℓ n
  B₂ : {n : Nat} → Expr ζ ℓ n
  v₁ : Level ℓ
  v₂ : Level ℓ
  c₁ : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n
  c₂ : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n
  A_subst : ∀ {n m : Nat} (σ : Subst ζ ℓ n m), (A : Expr ζ ℓ n).subst σ = A
  B₁_subst : ∀ {n m : Nat} (σ : Subst ζ ℓ n m), (B₁ : Expr ζ ℓ n).subst σ = B₁
  B₂_subst : ∀ {n m : Nat} (σ : Subst ζ ℓ n m), (B₂ : Expr ζ ℓ n).subst σ = B₂
  c₁_subst : ∀ {n m : Nat} (σ : Subst ζ ℓ n m) (a : Expr ζ ℓ n), (c₁ a).subst σ = c₁ (a.subst σ)
  c₂_subst : ∀ {n m : Nat} (σ : Subst ζ ℓ n m) (a : Expr ζ ℓ n), (c₂ a).subst σ = c₂ (a.subst σ)
  A_typed : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → E[Γ] ⊢ A : .sort u
  B₁_typed : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → E[Γ] ⊢ B₁ : .sort v₁
  B₂_typed : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → E[Γ] ⊢ B₂ : .sort v₂
  c₁_typed : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a : Expr ζ ℓ n}, E[Γ] ⊢ a : B₁ → E[Γ] ⊢ c₁ a : A
  c₂_typed : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a : Expr ζ ℓ n}, E[Γ] ⊢ a : B₂ → E[Γ] ⊢ c₂ a : A

/-- The constructors are the same: injectivity and congruence. -/
structure NoConfPkg.Inj {E : Env ζ} {Q : EqPkg E ℓ} (K : NoConfPkg E Q) where
  inj : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n
  cong : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n
  inj_typed : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b e : Expr ζ ℓ n}, E[Γ] ⊢ ok → E[Γ] ⊢ a : K.B₁ →
    E[Γ] ⊢ b : K.B₁ → E[Γ] ⊢ e : Q.eq K.u K.A (K.c₁ a) (K.c₁ b) → E[Γ] ⊢ inj a b e : Q.eq K.v₁ K.B₁ a b
  cong_typed : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b e : Expr ζ ℓ n}, E[Γ] ⊢ ok → E[Γ] ⊢ a : K.B₁ →
    E[Γ] ⊢ b : K.B₁ → E[Γ] ⊢ e : Q.eq K.v₁ K.B₁ a b →
    E[Γ] ⊢ cong a b e : Q.eq K.u K.A (K.c₁ a) (K.c₁ b)

/-- The constructors differ: `noConfusion` into any type. -/
structure NoConfPkg.Dis {E : Env ζ} {Q : EqPkg E ℓ} (K : NoConfPkg E Q) where
  noConf : {n : Nat} → Level ℓ → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n →
    Expr ζ ℓ n
  noConf_typed : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {T a b e : Expr ζ ℓ n} {w : Level ℓ},
    E[Γ] ⊢ ok → E[Γ] ⊢ T : .sort w → E[Γ] ⊢ a : K.B₁ → E[Γ] ⊢ b : K.B₂ →
    E[Γ] ⊢ e : Q.eq K.u K.A (K.c₁ a) (K.c₂ b) → E[Γ] ⊢ noConf w T a b e : T

/-- **Injectivity.** `Δ, e : c a = c b ≃ Δ, e' : a = b`, definitional in both directions. -/
def injectivity {Q : EqPkg E ℓ} {K : NoConfPkg E Q} (KI : K.Inj) {n : Nat} {Δ : Ctx ζ ℓ 0 n}
    {a b : Expr ζ ℓ n} (hΔ : E[Δ] ⊢ ok) (ha : E[Δ] ⊢ a : K.B₁) (hb : E[Δ] ⊢ b : K.B₁) :
    DefEquiv E (Δ.snoc (Q.eq K.u K.A (K.c₁ a) (K.c₁ b))) (Δ.snoc (Q.eq K.v₁ K.B₁ a b)) :=
  have hP := Q.eq_typed (K.A_typed hΔ) (K.c₁_typed ha) (K.c₁_typed hb)
  have hQ := Q.eq_typed (K.B₁_typed hΔ) ha hb
  have hPΔ : E[Δ.snoc _] ⊢ ok := .snoc hΔ ⟨_, hP⟩
  have hQΔ : E[Δ.snoc _] ⊢ ok := .snoc hΔ ⟨_, hQ⟩
  propEquiv (KI.inj a.wk b.wk (.var (Fin.last n))) (KI.cong a.wk b.wk (.var (Fin.last n)))
    hΔ hP hQ
    (by
      have hv := CtxWF.varLast hPΔ
      simp only [← Expr.subst_wk, Q.eq_subst, K.A_subst, K.c₁_subst] at hv
      have h := KI.inj_typed hPΔ (by have h := ha.wk (Q.eq K.u K.A (K.c₁ a) (K.c₁ b)); rw [← Expr.subst_wk (e := K.B₁), K.B₁_subst] at h; rw [Expr.subst_wk]; exact h)
        (by have h := hb.wk (Q.eq K.u K.A (K.c₁ a) (K.c₁ b)); rw [← Expr.subst_wk (e := K.B₁), K.B₁_subst] at h; rw [Expr.subst_wk]; exact h) hv
      simpa only [← Expr.subst_wk, Q.eq_subst, K.B₁_subst] using h)
    (by
      have hv := CtxWF.varLast hQΔ
      simp only [← Expr.subst_wk, Q.eq_subst, K.B₁_subst] at hv
      have h := KI.cong_typed hQΔ (by have h := ha.wk (Q.eq K.v₁ K.B₁ a b); rw [← Expr.subst_wk (e := K.B₁), K.B₁_subst] at h; rw [Expr.subst_wk]; exact h)
        (by have h := hb.wk (Q.eq K.v₁ K.B₁ a b); rw [← Expr.subst_wk (e := K.B₁), K.B₁_subst] at h; rw [Expr.subst_wk]; exact h) hv
      simpa only [← Expr.subst_wk, Q.eq_subst, K.A_subst, K.c₁_subst] using h)

/-- **Conflict.** `Δ, e : c₁ a = c₂ b` with distinct constructors is absurd. -/
def conflict {Q : EqPkg E ℓ} {K : NoConfPkg E Q} (KD : K.Dis) {n : Nat} {Δ : Ctx ζ ℓ 0 n}
    {a b : Expr ζ ℓ n} (ha : E[Δ] ⊢ a : K.B₁) (hb : E[Δ] ⊢ b : K.B₂) :
    Conflict E (Δ.snoc (Q.eq K.u K.A (K.c₁ a) (K.c₂ b))) where
  absurd w T := KD.noConf w T a.wk b.wk (.var (Fin.last n))
  typed := by
    intro T w hΔP hT
    have hv := CtxWF.varLast hΔP
    simp only [← Expr.subst_wk, Q.eq_subst, K.A_subst, K.c₁_subst, K.c₂_subst] at hv
    have ha' := ha.wk (Q.eq K.u K.A (K.c₁ a) (K.c₂ b))
    have hb' := hb.wk (Q.eq K.u K.A (K.c₁ a) (K.c₂ b))
    rw [← Expr.subst_wk (e := K.B₁), K.B₁_subst, ← Expr.subst_wk] at ha'
    rw [← Expr.subst_wk (e := K.B₂), K.B₂_subst, ← Expr.subst_wk] at hb'
    have h := KD.noConf_typed hΔP hT ha' hb' hv
    simpa only [Expr.subst_wk] using h

/-- **Symmetry.** `Δ, e : a = b ≃ Δ, e' : b = a`, definitional in both directions. -/
def symmetry (Q : EqPkg E ℓ) {n : Nat} {Δ : Ctx ζ ℓ 0 n} {u : Level ℓ} {A a b : Expr ζ ℓ n}
    (hΔ : E[Δ] ⊢ ok) (hA : E[Δ] ⊢ A : .sort u) (ha : E[Δ] ⊢ a : A) (hb : E[Δ] ⊢ b : A) :
    DefEquiv E (Δ.snoc (Q.eq u A a b)) (Δ.snoc (Q.eq u A b a)) :=
  have hP := Q.eq_typed hA ha hb
  have hQ := Q.eq_typed hA hb ha
  have hPΔ : E[Δ.snoc _] ⊢ ok := .snoc hΔ ⟨_, hP⟩
  have hQΔ : E[Δ.snoc _] ⊢ ok := .snoc hΔ ⟨_, hQ⟩
  propEquiv (Q.symm u A.wk a.wk b.wk (.var (Fin.last n)))
    (Q.symm u A.wk b.wk a.wk (.var (Fin.last n))) hΔ hP hQ
    (by
      have hv := CtxWF.varLast hPΔ
      rw [Q.eq_wk] at hv ⊢
      exact Q.symm_typed hPΔ (hA.wk _) (ha.wk _) (hb.wk _) hv)
    (by
      have hv := CtxWF.varLast hQΔ
      rw [Q.eq_wk] at hv ⊢
      exact Q.symm_typed hQΔ (hA.wk _) (hb.wk _) (ha.wk _) hv)

/-- A renaming with a two-sided inverse, typed in both directions, is a definitional
equivalence (reordering of independent variables, the preliminary of a solution step whose
variable has dependents before the equation's other side). -/
def DefEquiv.ofInverse {n m : Nat} {Δ : Ctx ζ ℓ 0 n} {Δ' : Ctx ζ ℓ 0 m}
    (f : Subst ζ ℓ m n) (g : Subst ζ ℓ n m) (hgf : g.comp f = Subst.id) (hfg : f.comp g = Subst.id)
    (okT : E[Δ] ⊢ ok → E[Δ'] ⊢ ok) (hf : E[Δ] ⊢ ok → E[Δ] ⊢ f ⊣ Δ')
    (hg : E[Δ] ⊢ ok → E[Δ'] ⊢ g ⊣ Δ) : DefEquiv E Δ Δ' where
  f := f
  g := g
  okT := okT
  f_wf := hf
  g_wf := hg
  gf h := by rw [hgf]; exact SubstWF.id h
  fg h := by rw [hfg]; exact SubstWF.id (okT h)

/-! ## Solution -/

/-- The context of a solution step: `Γ, x : A, Θ(x), e : x = t` with `t` over `Γ`. -/
def solProblem (Q : EqPkg E ℓ) {n k : Nat} (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ) (A t : Expr ζ ℓ n)
    (Θ : Ctx ζ ℓ (n + 1) (n + 1 + k)) : Ctx ζ ℓ 0 (n + 1 + k + 1) :=
  (Γ.snoc A ++ Θ).snoc
    (Q.eq u (A.wk.wkN k) (.var ⟨n, by omega⟩) (t.wk.wkN k))

/-- The solved context `Γ, Θ(t)`. -/
def solSolved {n k : Nat} (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n)
    (Θ : Ctx ζ ℓ (n + 1) (n + 1 + k)) : Ctx ζ ℓ 0 (n + k) :=
  Γ ++ Θ.substN (Subst.id.extend t) k

/-- The unifier of the solution step: `x ↦ t`, `e ↦ refl t`. -/
def solSubst (Q : EqPkg E ℓ) {n k : Nat} (u : Level ℓ) (A t : Expr ζ ℓ n) :
    Subst ζ ℓ (n + 1 + k + 1) (n + k) :=
  ((Subst.id.extend t).liftN k).extend (Q.refl u (A.wkN k) (t.wkN k))

/-! ## The data of the steps

The unifiers of the steps, as data (the substitution `g` and the eliminator), independent of the
typing proofs that the definitions above take; `*_toUnifier` identify them. -/

/-- Data of `propEquiv`/`injectivity`/`symmetry`: `g` sends the proof variable to `qp`. -/
def propU {n : Nat} (pq qp : Expr ζ ℓ (n + 1)) : Unifier ζ ℓ (n + 1) (n + 1) :=
  ⟨Subst.wk.extend qp, fun _ _ b => b.subst (Subst.wk.extend pq)⟩

theorem propEquiv_toUnifier {n : Nat} {Δ : Ctx ζ ℓ 0 n} {P Q : Expr ζ ℓ n}
    (pq qp : Expr ζ ℓ (n + 1)) (hΔ : E[Δ] ⊢ ok) (hP : E[Δ] ⊢ P : .prop) (hQ : E[Δ] ⊢ Q : .prop)
    (hpq : E[Δ.snoc P] ⊢ pq : Q.wk) (hqp : E[Δ.snoc Q] ⊢ qp : P.wk) :
    (propEquiv pq qp hΔ hP hQ hpq hqp).toUnifier = propU pq qp := rfl

/-- Data of `deletion`. -/
def deletionU (Q : EqPkg E ℓ) {n : Nat} (u : Level ℓ) (A t : Expr ζ ℓ n) : Unifier ζ ℓ (n + 1) n :=
  ⟨Subst.id.extend (Q.refl u A t), fun _ _ b => b.subst Subst.wk⟩

theorem deletion_toUnifier (Q : EqPkg E ℓ) {n : Nat} {Δ : Ctx ζ ℓ 0 n} {u : Level ℓ}
    {A t : Expr ζ ℓ n} (hΔ : E[Δ] ⊢ ok) (hA : E[Δ] ⊢ A : .sort u) (ht : E[Δ] ⊢ t : A) :
    (deletion Q hΔ hA ht).toUnifier = deletionU Q u A t := rfl

/-- Data of a reordering (`DefEquiv.ofInverse`). -/
def renameU {n m : Nat} (f : Subst ζ ℓ m n) (g : Subst ζ ℓ n m) : Unifier ζ ℓ n m :=
  ⟨g, fun _ _ b => b.subst f⟩

/-- Data of a solution step in the shape `Γ, x, Θ(x), e : x = t`, for an eliminator `elim`
(data only; used by the clause-level tests). -/
def solU (Q : EqPkg E ℓ) {n k : Nat} (u : Level ℓ) (A t : Expr ζ ℓ n)
    (elim : Level ℓ → Expr ζ ℓ (n + 1 + k + 1) → Expr ζ ℓ (n + k) → Expr ζ ℓ (n + 1 + k + 1)) :
    Unifier ζ ℓ (n + 1 + k + 1) (n + k) :=
  ⟨solSubst Q u A t, elim⟩

end CaseTrees.Indexed
