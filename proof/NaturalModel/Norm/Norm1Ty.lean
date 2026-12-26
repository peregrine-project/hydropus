import NaturalModel.Norm.Statements

/-!
# The Kripke glued predicate (types, elements, saturation, renaming)

The reducibility predicate of normalization by gluing for the core of Metalean's judgement at
closed levels (Coquand, TCS 777, 2019; Abel–Öhman–Vezzosi, POPL 2018; LogRel-Coq, CPP 2024).

* `NeK E Γ T t` and `NfK E Γ T t`: at every typed renaming `ρ : Δ → Γ`, `ren ρ t` is `≡` to a
  neutral (resp. normal) form at `ren ρ T`. Stability under typed renamings holds by
  definition, so no renaming lemma for `Ne` and `Nf` is needed (renaming does not preserve the
  marker `marker E Γ p` syntactically).
* `TyU E K U Γ T P`: `T` is a reducible type in `Γ` with element predicate `P`, where `U`
  gives the reducible types of the universes below `K`. The predicate is an index of the
  inductive relation (LogRel-Coq's encoding of induction-recursion). Cases: propositions
  (`prop`: the elements are the proofs, no predicate is stored: proof irrelevance), neutral
  types at a level other than `0` (`ne`), universes `sort l` with `lev l < K` (`univ`), and
  Π-types whose codomain is not a proposition (`pi`, the Kripke condition over typed
  renamings). Each case states its type up to `≡` (`TypeEq`), so closure under conversion of
  the type is immediate.
* `Ty E K`: `TyU` with `U l = ∃ P, Ty E (lev l)` (well-founded recursion on the closed level).
* `Red E Γ T t`: `t` is an element of a reducible type `T`.

Proved here: closure under `≡` of types (`Ty.satTy`) and of terms (`Ty.sat`), stability under
typed renamings (`Ty.mono`), cumulativity in `K` (`Ty.cumul`), and the witnesses `ty_sort0`,
`ty_sort1`, `ty_pi_ne`.
-/

namespace NaturalModel.Norm

open Metalean

variable {ζ : Sigs}

/-! ## Renamings -/

theorem ren_ren {m n k : Nat} (ρ : Ren m n) (ρ' : Ren n k) (e : Expr ζ 0 m) :
    ren ρ' (ren ρ e) = ren (Ren.comp ρ' ρ) e := by
  simp only [ren, Expr.subst_subst]
  rfl

@[simp] theorem ren_id_eq {n : Nat} (e : Expr ζ 0 n) : ren Ren.id e = e := by
  simp [ren, renS_id]

theorem ren_forallE {m n : Nat} (ρ : Ren m n) (A : Expr ζ 0 m) (B : Expr ζ 0 (m + 1)) :
    ren ρ (.forallE A B) = .forallE (ren ρ A) (B.subst (renS ρ).lift) := rfl

theorem ren_app {m n : Nat} (ρ : Ren m n) (f a : Expr ζ 0 m) :
    ren ρ (.app f a) = .app (ren ρ f) (ren ρ a) := rfl

@[simp] theorem ren_sort {m n : Nat} (ρ : Ren m n) (l : Level 0) :
    ren ρ (.sort l : Expr ζ 0 m) = .sort l := rfl

theorem ren_var {m n : Nat} (ρ : Ren m n) (v : Var m) :
    ren ρ (.var v : Expr ζ 0 m) = .var (ρ v) := rfl

/-- The codomain `B` of a Π-type instantiated along a renaming `ρ` at the argument `a`. -/
abbrev cod {m n : Nat} (B : Expr ζ 0 (m + 1)) (ρ : Ren m n) (a : Expr ζ 0 n) : Expr ζ 0 n :=
  (B.subst (renS ρ).lift).inst a

theorem TRen.comp {E : Env ζ} {k m n : Nat} {Γ : Ctx ζ 0 0 m} {Δ : Ctx ζ 0 0 n}
    {Θ : Ctx ζ 0 0 k} {ρ : Ren m n} {ρ' : Ren n k} (h' : TRen E Θ Δ ρ') (h : TRen E Δ Γ ρ) :
    TRen E Θ Γ (Ren.comp ρ' ρ) where
  wf := h'.wf
  get v := by
    show Θ.get (ρ' (ρ v)) = _
    rw [h'.get, h.get, ren_ren]

theorem TRen.typeEq {E : Env ζ} {m n : Nat} {Γ : Ctx ζ 0 0 m} {Δ : Ctx ζ 0 0 n} {ρ : Ren m n}
    (h : TRen E Δ Γ ρ) {T T' : Expr ζ 0 m} (d : E[Γ] ⊢ T ≡ T' typ) :
    E[Δ] ⊢ ren ρ T ≡ ren ρ T' typ :=
  TypeEq.substitution h.substWF d

/-! ## Conversion along `TypeEq` -/

/-- A type equality at a type of known sort is a `Defeq` at that sort. -/
theorem TypeEq.defeq_of_sort {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {T T' : Expr ζ 0 n} {l : Level 0} (h : E[Γ] ⊢ T ≡ T' typ)
    (hT : E[Γ] ⊢ T : .sort l) : E[Γ] ⊢ T ≡ T' : .sort l := by
  induction h using Relation.TransGen.head_induction_on with
  | single h =>
    obtain ⟨u, h⟩ := h
    have hu := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ h.left hT)
    subst hu
    exact h
  | head h _ ih =>
    obtain ⟨u, h⟩ := h
    have hu := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ h.left hT)
    subst hu
    exact h.trans (ih h.right)

theorem Ne.convTE {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {e A A' : Expr ζ 0 n}
    (h : Ne E Γ e A) (hA : E[Γ] ⊢ A ≡ A' typ) : Ne E Γ e A' := by
  induction hA with
  | single h' => obtain ⟨_, h'⟩ := h'; exact .conv h h'
  | tail _ h' ih => obtain ⟨_, h'⟩ := h'; exact .conv ih h'

theorem Nf.convTE {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {e A A' : Expr ζ 0 n}
    (h : Nf E Γ e A) (hA : E[Γ] ⊢ A ≡ A' typ) : Nf E Γ e A' := by
  induction hA with
  | single h' => obtain ⟨_, h'⟩ := h'; exact .conv h h'
  | tail _ h' ih => obtain ⟨_, h'⟩ := h'; exact .conv ih h'

/-! ## Neutral and normal forms along renamings -/

/-- At every typed renaming, `t` is `≡` to a neutral at `T`. -/
def NeK (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (T t : Expr ζ 0 n) : Prop :=
  ∀ ⦃m : Nat⦄ (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
    ∃ e, Ne E Δ e (ren ρ T) ∧ E[Δ] ⊢ ren ρ t ≡ e : ren ρ T

/-- At every typed renaming, `t` is `≡` to a normal form at `T`. -/
def NfK (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (T t : Expr ζ 0 n) : Prop :=
  ∀ ⦃m : Nat⦄ (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
    ∃ v, Nf E Δ v (ren ρ T) ∧ E[Δ] ⊢ ren ρ t ≡ v : ren ρ T

section
variable {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n}

theorem NeK.mono {T t : Expr ζ 0 n} (h : NeK E Γ T t) {m : Nat} {Δ : Ctx ζ 0 0 m}
    {ρ : Ren n m} (hρ : TRen E Δ Γ ρ) : NeK E Δ (ren ρ T) (ren ρ t) := by
  intro k Θ ρ' hρ'
  rw [ren_ren, ren_ren]
  exact h Θ _ (hρ'.comp hρ)

theorem NfK.mono {T t : Expr ζ 0 n} (h : NfK E Γ T t) {m : Nat} {Δ : Ctx ζ 0 0 m}
    {ρ : Ren n m} (hρ : TRen E Δ Γ ρ) : NfK E Δ (ren ρ T) (ren ρ t) := by
  intro k Θ ρ' hρ'
  rw [ren_ren, ren_ren]
  exact h Θ _ (hρ'.comp hρ)

theorem NeK.sat {T t t' : Expr ζ 0 n} (h : NeK E Γ T t) (d : E[Γ] ⊢ t ≡ t' : T) :
    NeK E Γ T t' := by
  intro m Δ ρ hρ
  obtain ⟨e, he, hte⟩ := h Δ ρ hρ
  exact ⟨e, he, (hρ.defeq d).symm.trans hte⟩

theorem NfK.sat {T t t' : Expr ζ 0 n} (h : NfK E Γ T t) (d : E[Γ] ⊢ t ≡ t' : T) :
    NfK E Γ T t' := by
  intro m Δ ρ hρ
  obtain ⟨e, he, hte⟩ := h Δ ρ hρ
  exact ⟨e, he, (hρ.defeq d).symm.trans hte⟩

theorem NeK.convTy {T T' t : Expr ζ 0 n} (h : NeK E Γ T t) (d : E[Γ] ⊢ T ≡ T' typ) :
    NeK E Γ T' t := by
  intro m Δ ρ hρ
  obtain ⟨e, he, hte⟩ := h Δ ρ hρ
  have dρ := hρ.typeEq d
  exact ⟨e, he.convTE dρ, dρ.conv hte⟩

theorem NfK.convTy {T T' t : Expr ζ 0 n} (h : NfK E Γ T t) (d : E[Γ] ⊢ T ≡ T' typ) :
    NfK E Γ T' t := by
  intro m Δ ρ hρ
  obtain ⟨e, he, hte⟩ := h Δ ρ hρ
  have dρ := hρ.typeEq d
  exact ⟨e, he.convTE dρ, dρ.conv hte⟩

theorem NeK.typed {T t : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (h : NeK E Γ T t) : E[Γ] ⊢ t : T := by
  obtain ⟨e, _, hte⟩ := h Γ Ren.id (TRen.id hΓ)
  simpa using hte.left

theorem NfK.typed {T t : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (h : NfK E Γ T t) : E[Γ] ⊢ t : T := by
  obtain ⟨e, _, hte⟩ := h Γ Ren.id (TRen.id hΓ)
  simpa using hte.left

/-- Variables are neutral at every renaming. -/
theorem NeK.var (v : Var n) : NeK E Γ (Γ.get v) (.var v) := by
  intro m Δ ρ hρ
  refine ⟨.var (ρ v), ?_, ?_⟩
  · rw [← hρ.get v]; exact .var _
  · rw [ren_var, ← hρ.get v]; exact hρ.wf.var _

end

/-! ## The reducibility relation -/

/-- The natural number of a closed level. -/
def lev (l : Level 0) : Nat := l.eval fun _ => 0

/-- Kripke families of predicates over the typed renamings out of a context of length `n`. -/
abbrev KPred (ζ : Sigs) (n : Nat) : Type :=
  ∀ {m : Nat}, Ctx ζ 0 0 m → Ren n m → Expr ζ 0 m → Prop

/-- Kripke families indexed by an argument. -/
abbrev KPred2 (ζ : Sigs) (n : Nat) : Type :=
  ∀ {m : Nat}, Ctx ζ 0 0 m → Ren n m → Expr ζ 0 m → Expr ζ 0 m → Prop

/-- Reducible types below the universe bound `K`, relative to the reducible types `U` of the
universes `sort l` with `lev l < K`. -/
inductive TyU (E : Env ζ) (K : Nat)
    (U : ∀ l : Level 0, lev l < K → ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Prop) :
    ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → (Expr ζ 0 n → Prop) → Prop
  /-- A proposition with normal forms at every renaming; its elements are its proofs. -/
  | prop {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Prop} :
      E[Γ] ⊢ T : .prop → NfK E Γ .prop T → (∀ t, P t ↔ E[Γ] ⊢ t : T) → TyU E K U Γ T P
  /-- A neutral type at a level other than `0`; its elements are the neutrals. -/
  | ne {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {l : Level 0} {P : Expr ζ 0 n → Prop} :
      l ≠ .zero → NeK E Γ (.sort l) T → (∀ t, P t ↔ NeK E Γ T t) → TyU E K U Γ T P
  /-- A universe below the bound; its elements are the reducible types of that level. -/
  | univ {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} (l : Level 0) (hl : lev l < K)
      {P : Expr ζ 0 n → Prop} :
      E[Γ] ⊢ T ≡ .sort l typ → (∀ A, P A ↔ E[Γ] ⊢ A : .sort l ∧ U l hl Γ A) → TyU E K U Γ T P
  /-- A Π-type whose codomain is not a proposition; its elements satisfy the Kripke condition. -/
  | pi {n : Nat} {Γ : Ctx ζ 0 0 n} {T A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} {l₂ : Level 0}
      {P : Expr ζ 0 n → Prop} (PA : KPred ζ n) (PB : KPred2 ζ n) :
      l₂ ≠ .zero → E[Γ] ⊢ T ≡ .forallE A B typ → E[Γ.snoc A] ⊢ B : .sort l₂ →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
        TyU E K U Δ (ren ρ A) (PA Δ ρ)) →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m) (a : Expr ζ 0 m), TRen E Δ Γ ρ →
        PA Δ ρ a → TyU E K U Δ (cod B ρ a) (PB Δ ρ a)) →
      (∀ f, P f ↔ E[Γ] ⊢ f : T ∧ ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m)
        (a : Expr ζ 0 m), TRen E Δ Γ ρ → PA Δ ρ a → PB Δ ρ a (.app (ren ρ f) a)) →
      TyU E K U Γ T P

/-- Reducible types: `TyU` with the universes' types given by recursion on the closed level. -/
def Ty (E : Env ζ) (K : Nat) : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → (Expr ζ 0 n → Prop) →
    Prop :=
  TyU E K fun l _ {_} Γ A => ∃ P, Ty E (lev l) Γ A P
termination_by K

theorem Ty_eq (E : Env ζ) (K : Nat) {n : Nat} (Γ : Ctx ζ 0 0 n) (T : Expr ζ 0 n)
    (P : Expr ζ 0 n → Prop) :
    Ty E K Γ T P = TyU E K (fun l _ {_} Γ A => ∃ P, Ty E (lev l) Γ A P) Γ T P := by
  rw [Ty]

/-- Elements of reducible types. -/
def Red (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (T t : Expr ζ 0 n) : Prop :=
  ∃ K P, Ty E K Γ T P ∧ P t ∧ E[Γ] ⊢ t : T


/-! ## Typing lemmas -/

section
variable {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n}

theorem app_congr_fn (hΓ : E[Γ] ⊢ ok) {f f' a A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)}
    (hf : E[Γ] ⊢ f ≡ f' : .forallE A B) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊢ .app f a ≡ .app f' a : B.inst a := by
  obtain ⟨_, hu⟩ := hf.regular
  obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := Defeq.forallE_inv hu
  exact .appDF hA hB hf ha (hB.substitution (SubstWF.inst hΓ ha))

theorem forallE_typ_inv {T A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)}
    (hT : E[Γ] ⊢ T ≡ .forallE A B typ) : E[Γ] ⊢ A typ ∧ E[Γ.snoc A] ⊢ B typ := by
  obtain ⟨_, h⟩ := hT.right
  exact Defeq.forallE_inv h

theorem cod_ren {m k : Nat} (B : Expr ζ 0 (n + 1)) (ρ : Ren n m) (ρ' : Ren m k)
    (a : Expr ζ 0 k) : cod (B.subst (renS ρ).lift) ρ' a = cod B (Ren.comp ρ' ρ) a := by
  simp only [cod, Expr.subst_subst, Subst.lift_comp]
  rfl

end

/-! ## Saturation, renaming, cumulativity -/

section
variable {E : Env ζ} {K : Nat}
  {U : ∀ l : Level 0, lev l < K → ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Prop}

/-- Elements are typed. -/
theorem TyU.typed {n : Nat} {Γ : Ctx ζ 0 0 n} {T t : Expr ζ 0 n} {P : Expr ζ 0 n → Prop}
    (hΓ : E[Γ] ⊢ ok) (h : TyU E K U Γ T P) (ht : P t) : E[Γ] ⊢ t : T := by
  cases h with
  | prop _ _ hP => exact (hP t).1 ht
  | ne _ _ hP => exact NeK.typed hΓ ((hP t).1 ht)
  | univ l hl hT hP => exact hT.symm.conv ((hP t).1 ht).1
  | pi PA PB _ _ _ _ _ hP => exact ((hP t).1 ht).1

/-- Closure under conversion of the type. -/
theorem TyU.satTy (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} {T T' : Expr ζ 0 n}
    {P : Expr ζ 0 n → Prop} (hΓ : E[Γ] ⊢ ok) (h : TyU E K U Γ T P)
    (d : E[Γ] ⊢ T ≡ T' typ) : TyU E K U Γ T' P := by
  cases h with
  | prop hT hN hP =>
    have d' := TypeEq.defeq_of_sort hE hΓ d hT
    exact .prop d'.right (hN.sat d') fun t => (hP t).trans ⟨d.conv, d.symm.conv⟩
  | ne hl hN hP =>
    have d' := TypeEq.defeq_of_sort hE hΓ d (hN.typed hΓ)
    exact .ne hl (hN.sat d') fun t => (hP t).trans ⟨fun h => h.convTy d, fun h => h.convTy d.symm⟩
  | univ l hl hT hP => exact .univ l hl (d.symm.trans hT) hP
  | pi PA PB hl hT hB hA hBc hP =>
    refine .pi PA PB hl (d.symm.trans hT) hB hA hBc fun f => (hP f).trans ?_
    exact and_congr_left' ⟨d.conv, d.symm.conv⟩

/-- Closure under conversion of the term. -/
theorem TyU.sat
    (hU : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n),
      E[Γ] ⊢ ok → U l hl Γ A → E[Γ] ⊢ A ≡ A' typ → U l hl Γ A')
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Prop}
    (hΓ : E[Γ] ⊢ ok) (h : TyU E K U Γ T P) {t t' : Expr ζ 0 n} (ht : P t)
    (d : E[Γ] ⊢ t ≡ t' : T) : P t' := by
  induction h with
  | prop _ _ hP => exact (hP t').2 d.right
  | ne _ _ hP => exact (hP t').2 (NeK.sat ((hP t).1 ht) d)
  | univ l hl hT hP =>
    obtain ⟨_, hu⟩ := (hP t).1 ht
    have d' := hT.conv d
    exact (hP t').2 ⟨d'.right, hU l hl _ _ _ hΓ hu (.ofDefEq d')⟩
  | @pi n Γ T A B l₂ P PA PB hl hT hB hA hBc hP _ ihB =>
    obtain ⟨_, hk⟩ := (hP t).1 ht
    refine (hP t').2 ⟨d.right, fun Δ ρ a hρ ha => ?_⟩
    have hd : E[Δ] ⊢ ren ρ t ≡ ren ρ t' : ren ρ (.forallE A B) :=
      (hρ.typeEq hT).conv (hρ.defeq d)
    have haT : E[Δ] ⊢ a : ren ρ A := (hA Δ ρ hρ).typed hρ.wf ha
    exact ihB Δ ρ a hρ ha hρ.wf (hk Δ ρ a hρ ha) (app_congr_fn hρ.wf hd haT)

/-- Stability under typed renamings. -/
theorem TyU.mono
    (hU : ∀ (l : Level 0) (hl : lev l < K) {n m : Nat} (Γ : Ctx ζ 0 0 n) (Δ : Ctx ζ 0 0 m)
      (ρ : Ren n m) (A : Expr ζ 0 n), U l hl Γ A → TRen E Δ Γ ρ → U l hl Δ (ren ρ A))
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Prop}
    (h : TyU E K U Γ T P) {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m} (hρ : TRen E Δ Γ ρ) :
    ∃ P' : Expr ζ 0 m → Prop, TyU E K U Δ (ren ρ T) P' ∧ ∀ t, P t → P' (ren ρ t) := by
  cases h with
  | prop hT hN hP =>
    exact ⟨_, .prop (hρ.defeq hT) (hN.mono hρ) fun _ => Iff.rfl,
      fun t ht => hρ.defeq ((hP t).1 ht)⟩
  | ne hl hN hP =>
    exact ⟨_, .ne hl (hN.mono hρ) fun _ => Iff.rfl, fun t ht => NeK.mono ((hP t).1 ht) hρ⟩
  | univ l hl hT hP =>
    refine ⟨_, .univ (P := fun A => E[Δ] ⊢ A : .sort l ∧ U l hl Δ A) l hl (hρ.typeEq hT)
      fun _ => Iff.rfl, fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := (hP t).1 ht
    exact ⟨hρ.defeq h₁, hU l hl _ _ _ _ h₂ hρ⟩
  | @pi _ _ _ A B l₂ _ PA PB hl hT hB hA hBc hP =>
    have hAt := (forallE_typ_inv hT).1
    have hB' : E[Δ.snoc (ren ρ A)] ⊢ B.subst (renS ρ).lift : .sort l₂ :=
      hB.substitution (SubstWF.lift hAt hρ.substWF)
    refine ⟨fun f => E[Δ] ⊢ f : ren ρ T ∧ ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ' : Ren m k)
        (a : Expr ζ 0 k), TRen E Θ Δ ρ' → PA Θ (Ren.comp ρ' ρ) a →
        PB Θ (Ren.comp ρ' ρ) a (.app (ren ρ' f) a),
      .pi (fun Θ ρ' => PA Θ (Ren.comp ρ' ρ)) (fun Θ ρ' a => PB Θ (Ren.comp ρ' ρ) a) hl
        (hρ.typeEq hT) hB' (fun Θ ρ' hρ' => ?_) (fun Θ ρ' a hρ' ha => ?_) fun _ => Iff.rfl,
      fun f hf => ?_⟩
    · rw [ren_ren]; exact hA Θ _ (hρ'.comp hρ)
    · rw [cod_ren]; exact hBc Θ _ a (hρ'.comp hρ) ha
    · obtain ⟨hf₁, hf₂⟩ := (hP f).1 hf
      refine ⟨hρ.defeq hf₁, fun Θ ρ' a hρ' ha => ?_⟩
      rw [ren_ren]
      exact hf₂ Θ _ a (hρ'.comp hρ) ha

end

/-- Cumulativity in the universe bound. -/
theorem TyU.cumul {E : Env ζ} {K K' : Nat}
    {U : ∀ l : Level 0, lev l < K → ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Prop}
    {U' : ∀ l : Level 0, lev l < K' → ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Prop}
    (hK : K ≤ K')
    (hU : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A : Expr ζ 0 n),
      U l hl Γ A ↔ U' l (Nat.lt_of_lt_of_le hl hK) Γ A)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Prop}
    (h : TyU E K U Γ T P) : TyU E K' U' Γ T P := by
  induction h with
  | prop hT hN hP => exact .prop hT hN hP
  | ne hl hN hP => exact .ne hl hN hP
  | univ l hl hT hP =>
    exact .univ l (Nat.lt_of_lt_of_le hl hK) hT fun A => (hP A).trans (and_congr_right' (hU l hl _ A))
  | pi PA PB hl hT hB _ _ hP ihA ihB => exact .pi PA PB hl hT hB ihA ihB hP

/-! ## The relation `Ty` -/

section
variable {E : Env ζ}

theorem Ty.typed {K n : Nat} {Γ : Ctx ζ 0 0 n} {T t : Expr ζ 0 n} {P : Expr ζ 0 n → Prop}
    (hΓ : E[Γ] ⊢ ok) (h : Ty E K Γ T P) (ht : P t) : E[Γ] ⊢ t : T := by
  rw [Ty_eq] at h
  exact h.typed hΓ ht

theorem Ty.satTy (hE : EnvWF E) {K n : Nat} {Γ : Ctx ζ 0 0 n} {T T' : Expr ζ 0 n}
    {P : Expr ζ 0 n → Prop} (hΓ : E[Γ] ⊢ ok) (h : Ty E K Γ T P) (d : E[Γ] ⊢ T ≡ T' typ) :
    Ty E K Γ T' P := by
  rw [Ty_eq] at h ⊢
  exact h.satTy hE hΓ d

theorem Ty.sat (hE : EnvWF E) {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Prop} (hΓ : E[Γ] ⊢ ok) (h : Ty E K Γ T P) {t t' : Expr ζ 0 n}
    (ht : P t) (d : E[Γ] ⊢ t ≡ t' : T) : P t' := by
  rw [Ty_eq] at h
  exact h.sat (fun _ _ _ _ _ _ hΓ ⟨P, hP⟩ d => ⟨P, hP.satTy hE hΓ d⟩) hΓ ht d

theorem Ty.mono (K : Nat) : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Prop}, Ty E K Γ T P → ∀ {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m},
    TRen E Δ Γ ρ → ∃ P' : Expr ζ 0 m → Prop, Ty E K Δ (ren ρ T) P' ∧ ∀ t, P t → P' (ren ρ t) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro n Γ T P h m Δ ρ hρ
    rw [Ty_eq] at h
    obtain ⟨P', h', h''⟩ := h.mono (fun l hl _ _ _ _ _ _ ⟨P, hP⟩ hρ =>
      have ⟨P', h', _⟩ := ih (lev l) hl hP hρ; ⟨P', h'⟩) hρ
    exact ⟨P', by rw [Ty_eq]; exact h', h''⟩

theorem Ty.cumul {K K' : Nat} (hK : K ≤ K') {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Prop} (h : Ty E K Γ T P) : Ty E K' Γ T P := by
  rw [Ty_eq] at h ⊢
  exact h.cumul hK fun _ _ _ _ _ => Iff.rfl

end

/-! ## Elements of reducible types -/

section
variable {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n}

theorem Red.typed {T t : Expr ζ 0 n} (h : Red E Γ T t) : E[Γ] ⊢ t : T := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact h

theorem Red.sat (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {T t t' : Expr ζ 0 n} (h : Red E Γ T t)
    (d : E[Γ] ⊢ t ≡ t' : T) : Red E Γ T t' :=
  have ⟨K, P, hT, ht, _⟩ := h
  ⟨K, P, hT, hT.sat hE hΓ ht d, d.right⟩

theorem Red.satTy (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {T T' t : Expr ζ 0 n} (h : Red E Γ T t)
    (d : E[Γ] ⊢ T ≡ T' typ) : Red E Γ T' t :=
  have ⟨K, P, hT, ht, hty⟩ := h
  ⟨K, P, hT.satTy hE hΓ d, ht, d.conv hty⟩

theorem Red.mono {T t : Expr ζ 0 n} (h : Red E Γ T t) {m : Nat} {Δ : Ctx ζ 0 0 m}
    {ρ : Ren n m} (hρ : TRen E Δ Γ ρ) : Red E Δ (ren ρ T) (ren ρ t) :=
  have ⟨K, _, hT, ht, hty⟩ := h
  have ⟨P', hT', hP'⟩ := Ty.mono K hT hρ
  ⟨K, P', hT', hP' t ht, hρ.defeq hty⟩

end

/-! ## Witnesses -/

/-- `Prop` is a reducible type below the bound `1`; its elements are the propositions that are
reducible types at level `0`. -/
theorem ty_sort0 {E : Env ζ} {n : Nat} (Γ : Ctx ζ 0 0 n) :
    Ty E 1 Γ (.sort .zero) fun A => E[Γ] ⊢ A : .sort .zero ∧ ∃ P, Ty E 0 Γ A P := by
  rw [Ty_eq]
  exact .univ .zero (by simp [lev]) (.ofDefEq .sortDF) fun _ => Iff.rfl

/-- `Type` is a reducible type below the bound `2`. -/
theorem ty_sort1 {E : Env ζ} {n : Nat} (Γ : Ctx ζ 0 0 n) :
    Ty E 2 Γ (.sort Level.one) fun A => E[Γ] ⊢ A : .sort Level.one ∧ ∃ P, Ty E 1 Γ A P := by
  rw [Ty_eq]
  exact .univ Level.one (by simp [lev]) (.ofDefEq .sortDF) fun _ => Iff.rfl


theorem cod_wk {m n : Nat} (e : Expr ζ 0 m) (ρ : Ren m n) (a : Expr ζ 0 n) :
    cod e.wk ρ a = ren ρ e := by
  simp [cod, Expr.wk_subst_lift, Expr.inst_wk, ren]

theorem level_one_ne_zero : (Level.one : Level 0) ≠ .zero := Level.succ_ne_zero _

/-- The context `X : Type, Y : Type`. -/
def ctxXY : Ctx ζ 0 0 2 := (Tele.nil.snoc (.sort Level.one)).snoc (.sort Level.one)

theorem ctxXY_get (v : Var 2) : (ctxXY : Ctx ζ 0 0 2).get v = .sort Level.one := by
  match v with
  | 0 => rfl
  | 1 => rfl

theorem ctxXY_ok {E : Env ζ} : E[(ctxXY : Ctx ζ 0 0 2)] ⊢ ok :=
  ((Tele.Forall.nil).snoc ⟨_, .sortDF⟩).snoc ⟨_, .sortDF⟩

/-- A Π-type between neutral types, `X → Y` in `X : Type, Y : Type`, is reducible; its
elements are the functions sending neutrals at `X` to neutrals at `Y`, at every renaming. -/
theorem ty_pi_ne {E : Env ζ} :
    Ty E 0 (ctxXY : Ctx ζ 0 0 2) (.forallE (.var 0) (.var 1 : Expr ζ 0 2).wk)
      fun f => E[ctxXY] ⊢ f : .forallE (.var 0) (.var 1 : Expr ζ 0 2).wk ∧
        ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren 2 m) (a : Expr ζ 0 m), TRen E Δ ctxXY ρ →
          NeK E Δ (ren ρ (.var 0)) a → NeK E Δ (ren ρ (.var 1)) (.app (ren ρ f) a) := by
  have hX : E[(ctxXY : Ctx ζ 0 0 2)] ⊢ .var 0 : .sort Level.one := by
    have h := ctxXY_ok.var (E := E) 0
    rwa [ctxXY_get] at h
  have hY : E[(ctxXY : Ctx ζ 0 0 2).snoc (.var 0)] ⊢ (.var 1 : Expr ζ 0 2).wk :
      .sort Level.one := by
    have h := (ctxXY_ok.var (E := E) 1).wk (.var 0)
    rwa [ctxXY_get] at h
  have hneK : ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren 2 m) (v : Var 2), TRen E Δ ctxXY ρ →
      NeK E Δ (.sort Level.one) (ren ρ (.var v)) := by
    intro m Δ ρ v hρ
    have h : NeK E Δ (Δ.get (ρ v)) (.var (ρ v)) := NeK.var (ρ v)
    rwa [hρ.get, ctxXY_get, ren_sort] at h
  rw [Ty_eq]
  refine .pi (l₂ := Level.one) (fun Δ ρ a => NeK E Δ (ren ρ (.var 0)) a)
    (fun Δ ρ a f => NeK E Δ (cod (.var 1 : Expr ζ 0 2).wk ρ a) f) level_one_ne_zero
    (.ofDefEq (.forallEDF hX hY hY)) hY (fun Δ ρ hρ => .ne level_one_ne_zero
      (hneK Δ ρ 0 hρ) fun _ => Iff.rfl) (fun Δ ρ a hρ _ => .ne level_one_ne_zero ?_
      fun _ => Iff.rfl) fun f => ?_
  · rw [cod_wk]; exact hneK Δ ρ 1 hρ
  · simp only [cod_wk]

end NaturalModel.Norm
