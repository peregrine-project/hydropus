import NaturalModel.Norm.Norm1Whnf

/-!
# The binary Kripke relation of the core

The binary reducibility relation of normalization by gluing (Abel–Öhman–Vezzosi, POPL 2018;
LogRel-Coq, CPP 2024), next to the unary `TyU` of `Norm1Ty.lean`. It is closed under weak-head
expansion, not under `≡`, and its neutral case compares spines (`NeR`), so the fundamental lemma
gives syntactic information about `≡` (`Norm1BinUniq.lean`).

* `TyBU E K U Γ T P`: `T` is a reducible type in `Γ` with element relation `P` (an index, given
  extensionally in each case; LogRel-Coq's encoding of induction-recursion). Every case reduces
  `T` to a weak-head normal form: propositions (`prop`: `P` is `≡`, proof irrelevance), neutral
  types at a level other than `0` (`ne`: `P` is `≡` and `NeR`), universes `sort l` with
  `lev l < K` (`univ`: `P` is `≡`, the relation `U` of the universes below, and `NeCompat`),
  Π-types whose codomain is not a proposition (`pi`, the Kripke condition over typed renamings,
  with codomain relations respecting related arguments).
* `TyB E K`: `TyBU` with `U l = UnivB E l`, reducibility at the bound `lev l` at every typed
  renaming, with one relation for both types (well-founded recursion on the closed level).

Proved here: determinism of the element relation (`TyB.det`, from the determinism of weak-head
reduction, without a model), symmetry and transitivity (`TyB.per`), stability under typed
renamings (`TyB.mono`), cumulativity (`TyB.cumul`), weak-head expansion of types and elements
(`TyB.headTy`, `TyB.head`), reflection of related neutrals (`TyB.reflect`), and the inversions
at sorts, propositions and Π-types.
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs}

/-- Kripke families of binary relations over the typed renamings out of a context of length
`n`. -/
abbrev KRel (ζ : Sigs) (n : Nat) : Type :=
  ∀ {m : Nat}, Ctx ζ 0 0 m → Ren n m → Expr ζ 0 m → Expr ζ 0 m → Prop

/-- Kripke families of binary relations indexed by an argument. -/
abbrev KRel2 (ζ : Sigs) (n : Nat) : Type :=
  ∀ {m : Nat}, Ctx ζ 0 0 m → Ren n m → Expr ζ 0 m → Expr ζ 0 m → Expr ζ 0 m → Prop

/-- Relations of the universes below the bound `K`. -/
abbrev URel (ζ : Sigs) (K : Nat) : Type :=
  ∀ l : Level 0, lev l < K → ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop

/-- Binary reducible types below the universe bound `K`. -/
inductive TyBU (E : Env ζ) (K : Nat) (U : URel ζ K) :
    ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → (Expr ζ 0 n → Expr ζ 0 n → Prop) → Prop
  /-- A proposition; its elements are its proofs, all related. -/
  | prop {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop} :
      E[Γ] ⊢ T : .prop → (∀ t t', P t t' ↔ E[Γ] ⊢ t ≡ t' : T) → TyBU E K U Γ T P
  /-- A neutral type at a level other than `0`; related elements reduce to comparable
  neutrals. -/
  | ne {n : Nat} {Γ : Ctx ζ 0 0 n} {T e : Expr ζ 0 n} {l : Level 0}
      {P : Expr ζ 0 n → Expr ζ 0 n → Prop} :
      l ≠ .zero → E[Γ] ⊢ T : .sort l → E ⊢ T ⤳* e → IsNe e →
      (∀ t t', P t t' ↔ E[Γ] ⊢ t ≡ t' : T ∧ NeR E Γ t t') → TyBU E K U Γ T P
  /-- A universe below the bound; related elements are related types of that level. -/
  | univ {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} (l : Level 0) (hl : lev l < K)
      {P : Expr ζ 0 n → Expr ζ 0 n → Prop} :
      E[Γ] ⊢ T : .sort (.succ l) → E ⊢ T ⤳* .sort l →
      (∀ A A', P A A' ↔ E[Γ] ⊢ A ≡ A' : T ∧ U l hl Γ A A' ∧ NeCompat E Γ A A') →
      TyBU E K U Γ T P
  /-- A Π-type whose codomain is not a proposition. -/
  | pi {n : Nat} {Γ : Ctx ζ 0 0 n} {T A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0}
      {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (PA : KRel ζ n) (PB : KRel2 ζ n) :
      l₂ ≠ .zero → E[Γ] ⊢ T : .sort (.imax l₁ l₂) → E ⊢ T ⤳* .forallE A B →
      E[Γ] ⊢ A : .sort l₁ → E[Γ.snoc A] ⊢ B : .sort l₂ →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
        TyBU E K U Δ (ren ρ A) (PA Δ ρ)) →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m) (a a' : Expr ζ 0 m), TRen E Δ Γ ρ →
        PA Δ ρ a a' → TyBU E K U Δ (cod B ρ a) (PB Δ ρ a)) →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m) (a a' : Expr ζ 0 m), TRen E Δ Γ ρ →
        PA Δ ρ a a' → ∀ t t', PB Δ ρ a t t' ↔ PB Δ ρ a' t t') →
      (∀ f f', P f f' ↔ E[Γ] ⊢ f ≡ f' : T ∧ ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m)
        (a a' : Expr ζ 0 m), TRen E Δ Γ ρ → PA Δ ρ a a' →
          PB Δ ρ a (.app (ren ρ f) a) (.app (ren ρ f') a')) →
      TyBU E K U Γ T P

/-- Binary reducible types: `TyBU` whose universes relate types reducible at the bound
`lev l`, with one element relation, at every typed renaming. -/
def TyB (E : Env ζ) (K : Nat) : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n →
    (Expr ζ 0 n → Expr ζ 0 n → Prop) → Prop :=
  TyBU E K fun l _ {n} Γ A A' => ∀ ⦃m : Nat⦄ (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
    ∃ P, TyB E (lev l) Δ (ren ρ A) P ∧ TyB E (lev l) Δ (ren ρ A') P
termination_by K

/-- The relation of the universe `sort l`: reducible at the bound `lev l` at every typed
renaming, with one element relation. -/
def UnivB (E : Env ζ) (l : Level 0) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n) : Prop :=
  ∀ ⦃m : Nat⦄ (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
    ∃ P, TyB E (lev l) Δ (ren ρ A) P ∧ TyB E (lev l) Δ (ren ρ A') P

theorem TyB_eq (E : Env ζ) (K : Nat) {n : Nat} (Γ : Ctx ζ 0 0 n) (T : Expr ζ 0 n)
    (P : Expr ζ 0 n → Expr ζ 0 n → Prop) :
    TyB E K Γ T P = TyBU E K (fun l _ {_} Γ A A' => UnivB E l Γ A A') Γ T P := by
  rw [TyB]; rfl

/-! ## Typing -/

section
variable {E : Env ζ} {K : Nat} {U : URel ζ K}

/-- Related elements are `≡` at the type. -/
theorem TyBU.typed {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyBU E K U Γ T P) {t t' : Expr ζ 0 n}
    (ht : P t t') : E[Γ] ⊢ t ≡ t' : T := by
  cases h with
  | prop _ hP => exact (hP t t').1 ht
  | ne _ _ _ _ hP => exact ((hP t t').1 ht).1
  | univ l hl _ _ hP => exact ((hP t t').1 ht).1
  | pi PA PB _ _ _ _ _ _ _ _ hP => exact ((hP t t').1 ht).1

/-- A reducible type is a type. -/
theorem TyBU.isType {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyBU E K U Γ T P) : E[Γ] ⊢ T typ := by
  cases h with
  | prop hT _ => exact ⟨_, hT⟩
  | ne _ hT _ _ _ => exact ⟨_, hT⟩
  | univ l hl hT _ _ => exact ⟨_, hT⟩
  | pi PA PB _ hT _ _ _ _ _ _ _ => exact ⟨_, hT⟩

end

/-! ## Typing helpers -/

section
variable {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n}

theorem app_congr {f f' a a' A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)}
    (hf : E[Γ] ⊢ f ≡ f' : .forallE A B) (ha : E[Γ] ⊢ a ≡ a' : A) :
    E[Γ] ⊢ .app f a ≡ .app f' a' : B.inst a := by
  obtain ⟨_, hu⟩ := hf.regular
  obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := Defeq.forallE_inv hu
  exact .appDF hA hB hf ha (hB.inst_congr ha)

/-- Subject reduction for a reduction sequence of a type at a sort. -/
theorem whredS_sort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {T w : Expr ζ 0 n} {u : Level 0}
    (hT : E[Γ] ⊢ T : .sort u) (h : E ⊢ T ⤳* w) : E[Γ] ⊢ T ≡ w : .sort u :=
  WHRedS.defeq hE hΓ h hT

/-- Two sorts of one term are equal. -/
theorem sort_uniq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {T : Expr ζ 0 n} {u v : Level 0}
    (h₁ : E[Γ] ⊢ T : .sort u) (h₂ : E[Γ] ⊢ T : .sort v) : u = v :=
  TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ h₁ h₂)

end

/-! ## Determinism -/

section
variable {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC

/-- The element relation of a reducible type is determined by the type. -/
theorem TyBU.det {K : Nat} {U : URel ζ K} {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyBU E K U Γ T P) :
    ∀ {K' : Nat} {U' : URel ζ K'} {Q : Expr ζ 0 n → Expr ζ 0 n → Prop},
      (∀ (l : Level 0) (hl : lev l < K) (hl' : lev l < K') {n : Nat} (Γ : Ctx ζ 0 0 n)
        (A A' : Expr ζ 0 n), U l hl Γ A A' ↔ U' l hl' Γ A A') →
      TyBU E K' U' Γ T Q → E[Γ] ⊢ ok → ∀ t t', P t t' ↔ Q t t' := by
  induction h with
  | @prop n Γ T P hT hP =>
    intro K' U' Q _ h' hΓ t t'
    cases h' with
    | prop _ hQ => rw [hP, hQ]
    | ne hl hT' _ _ _ => exact absurd (sort_uniq hE hΓ hT hT').symm hl
    | univ l hl hT' _ _ => exact absurd (sort_uniq hE hΓ hT' hT) (Level.succ_ne_zero l)
    | pi PA PB hl hT' _ _ _ _ _ _ _ =>
      exact absurd (level_imax_eq_zero (sort_uniq hE hΓ hT hT').symm) hl
  | @ne n Γ T e l P hl hT hTe he hP =>
    intro K' U' Q _ h' hΓ t t'
    cases h' with
    | prop hT' _ => exact absurd (sort_uniq hE hΓ hT' hT).symm hl
    | ne _ _ _ _ hQ => rw [hP, hQ]
    | univ l' hl' _ hT' _ =>
      have := WhNf.det hC (.ne he) (.sort l') hTe hT'
      subst this; cases he
    | pi PA PB _ _ hT' _ _ _ _ _ _ =>
      have := WhNf.det hC (.ne he) (.forallE _ _) hTe hT'
      subst this; cases he
  | @univ n Γ T l hl P hT hTs hP =>
    intro K' U' Q hU h' hΓ t t'
    cases h' with
    | prop hT' _ => exact absurd (sort_uniq hE hΓ hT hT') (Level.succ_ne_zero l)
    | ne _ _ hT' he _ =>
      have := WhNf.det hC (.ne he) (.sort l) hT' hTs
      subst this; cases he
    | univ l' hl' _ hT' hQ =>
      have := WhNf.det hC (.sort l) (.sort l') hTs hT'
      cases this
      rw [hP, hQ, hU l hl hl']
    | pi PA PB _ _ hT' _ _ _ _ _ _ =>
      have := WhNf.det hC (.sort l) (.forallE _ _) hTs hT'
      cases this
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB _ _ hresp hP ihA ihB =>
    intro K' U' Q hU h' hΓ f f'
    cases h' with
    | prop hT' _ => exact absurd (level_imax_eq_zero (sort_uniq hE hΓ hT hT')) hl
    | ne _ _ hT' he _ =>
      have := WhNf.det hC (.ne he) (.forallE _ _) hT' hTp
      subst this; cases he
    | univ l' hl' _ hT' _ =>
      have := WhNf.det hC (.forallE _ _) (.sort l') hTp hT'
      cases this
    | pi PA' PB' _ _ hT' _ _ hA' hB' _ hQ =>
      have := WhNf.det hC (.forallE _ _) (.forallE _ _) hTp hT'
      simp only [Expr.forallE.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have eA : ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
          ∀ a a', PA Δ ρ a a' ↔ PA' Δ ρ a a' :=
        fun Δ ρ hρ => ihA Δ ρ hρ hU (hA' Δ ρ hρ) hρ.wf
      rw [hP, hQ]
      refine and_congr Iff.rfl ⟨fun H _ Δ ρ a a' hρ ha => ?_, fun H _ Δ ρ a a' hρ ha => ?_⟩
      · have ha' := (eA Δ ρ hρ a a').2 ha
        exact (ihB Δ ρ a a' hρ ha' hU (hB' Δ ρ a a' hρ ha) hρ.wf _ _).1 (H Δ ρ a a' hρ ha')
      · exact (ihB Δ ρ a a' hρ ha hU (hB' Δ ρ a a' hρ ((eA Δ ρ hρ a a').1 ha)) hρ.wf _ _).2
          (H Δ ρ a a' hρ ((eA Δ ρ hρ a a').1 ha))

/-- Determinism of `TyB`. -/
theorem TyB.det {K K' n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P Q : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ T P) (h' : TyB E K' Γ T Q)
    (hΓ : E[Γ] ⊢ ok) : ∀ t t', P t t' ↔ Q t t' := by
  rw [TyB_eq] at h h'
  exact TyBU.det hE hC h (fun _ _ _ _ _ _ _ => Iff.rfl) h' hΓ

theorem TyB.det_eq {K K' n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P Q : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ T P) (h' : TyB E K' Γ T Q)
    (hΓ : E[Γ] ⊢ ok) : P = Q := by
  funext t t'
  exact propext (TyB.det hE hC h h' hΓ t t')

end

/-! ## Symmetry and transitivity -/

section
variable {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC

/-- The element relation of a reducible type is a partial equivalence. -/
theorem TyBU.per {K : Nat} {U : URel ζ K}
    (hUs : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n),
      U l hl Γ A A' → U l hl Γ A' A)
    (hUt : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' A'' : Expr ζ 0 n),
      E[Γ] ⊢ ok → U l hl Γ A A' → U l hl Γ A' A'' → U l hl Γ A A'')
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyBU E K U Γ T P) : E[Γ] ⊢ ok →
      (∀ t t', P t t' → P t' t) ∧ (∀ t t' t'', P t t' → P t' t'' → P t t'') := by
  induction h with
  | prop _ hP =>
    intro _
    refine ⟨fun t t' h => ?_, fun t t' t'' h h' => ?_⟩
    · rw [hP] at h ⊢; exact h.symm
    · rw [hP] at h h' ⊢; exact h.trans h'
  | ne _ _ _ _ hP =>
    intro hΓ
    refine ⟨fun t t' h => ?_, fun t t' t'' h h' => ?_⟩
    · rw [hP] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩
    · rw [hP] at h h' ⊢; exact ⟨h.1.trans h'.1, h.2.trans hE hC hΓ h'.2⟩
  | univ l hl _ _ hP =>
    intro hΓ
    refine ⟨fun t t' h => ?_, fun t t' t'' h h' => ?_⟩
    · rw [hP] at h ⊢; exact ⟨h.1.symm, hUs l hl _ _ _ h.2.1, h.2.2.symm⟩
    · rw [hP] at h h' ⊢
      exact ⟨h.1.trans h'.1, hUt l hl _ _ _ _ hΓ h.2.1 h'.2.1, h.2.2.trans hE hC hΓ h'.2.2⟩
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB hdom hcod hresp hP ihA ihB =>
    intro hΓ
    refine ⟨fun f f' h => ?_, fun f f' f'' h h' => ?_⟩
    · rw [hP] at h ⊢
      refine ⟨h.1.symm, fun Δ ρ a a' hρ ha => ?_⟩
      have ha' := (ihA Δ ρ hρ hρ.wf).1 a a' ha
      have h1 := h.2 Δ ρ a' a hρ ha'
      have h2 := (ihB Δ ρ a' a hρ ha' hρ.wf).1 _ _ h1
      exact (hresp Δ ρ a' a hρ ha' _ _).1 h2
    · rw [hP] at h h' ⊢
      refine ⟨h.1.trans h'.1, fun Δ ρ a a' hρ ha => ?_⟩
      have hA := ihA Δ ρ hρ hρ.wf
      have ha'a' : PA Δ ρ a' a' := hA.2 _ _ _ (hA.1 _ _ ha) ha
      have h1 := h.2 Δ ρ a a' hρ ha
      have h2 := (hresp Δ ρ a a' hρ ha _ _).2 (h'.2 Δ ρ a' a' hρ ha'a')
      exact (ihB Δ ρ a a' hρ ha hρ.wf).2 _ _ _ h1 h2

omit hE hC in
theorem UnivB.symm {l : Level 0} {n : Nat} {Γ : Ctx ζ 0 0 n} {A A' : Expr ζ 0 n}
    (h : UnivB E l Γ A A') : UnivB E l Γ A' A := by
  intro m Δ ρ hρ
  obtain ⟨P, h1, h2⟩ := h Δ ρ hρ
  exact ⟨P, h2, h1⟩

theorem UnivB.trans {l : Level 0} {n : Nat} {Γ : Ctx ζ 0 0 n} {A A' A'' : Expr ζ 0 n}
    (h : UnivB E l Γ A A') (h' : UnivB E l Γ A' A'') : UnivB E l Γ A A'' := by
  intro m Δ ρ hρ
  obtain ⟨P, h1, h2⟩ := h Δ ρ hρ
  obtain ⟨Q, g1, g2⟩ := h' Δ ρ hρ
  have := TyB.det_eq hE hC g1 h2 hρ.wf
  subst this
  exact ⟨Q, h1, g2⟩

theorem TyB.per {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ T P) (hΓ : E[Γ] ⊢ ok) :
    (∀ t t', P t t' → P t' t) ∧ (∀ t t' t'', P t t' → P t' t'' → P t t'') := by
  rw [TyB_eq] at h
  exact TyBU.per hE hC (fun _ _ _ _ _ _ h => h.symm) (fun _ _ _ _ _ _ _ _ h h' =>
    h.trans hE hC h') h hΓ

theorem TyB.symm {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ T P) (hΓ : E[Γ] ⊢ ok) {t t' : Expr ζ 0 n}
    (ht : P t t') : P t' t :=
  (TyB.per hE hC h hΓ).1 _ _ ht

theorem TyB.trans {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ T P) (hΓ : E[Γ] ⊢ ok)
    {t t' t'' : Expr ζ 0 n} (ht : P t t') (ht' : P t' t'') : P t t'' :=
  (TyB.per hE hC h hΓ).2 _ _ _ ht ht'

end

/-! ## Renaming -/

section
variable {E : Env ζ} (hC : CoreSigs ζ)
include hC

theorem TyBU.mono {K : Nat} {U : URel ζ K}
    (hUm : ∀ (l : Level 0) (hl : lev l < K) {n m : Nat} (Γ : Ctx ζ 0 0 n) (Δ : Ctx ζ 0 0 m)
      (ρ : Ren n m) (A A' : Expr ζ 0 n), TRen E Δ Γ ρ → U l hl Γ A A' →
        U l hl Δ (ren ρ A) (ren ρ A'))
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyBU E K U Γ T P) : ∀ {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m}, TRen E Δ Γ ρ →
      ∃ P' : Expr ζ 0 m → Expr ζ 0 m → Prop, TyBU E K U Δ (ren ρ T) P' ∧
        ∀ t t', P t t' → P' (ren ρ t) (ren ρ t') := by
  induction h with
  | prop hT hP =>
    intro m Δ ρ hρ
    refine ⟨_, .prop (hρ.defeq hT) fun _ _ => Iff.rfl, fun t t' h => ?_⟩
    exact hρ.defeq ((hP t t').1 h)
  | ne hl hT hTe he hP =>
    intro m Δ ρ hρ
    refine ⟨_, .ne hl (hρ.defeq hT) (WHRedS.ren hC ρ hTe) (he.rename ρ) fun _ _ => Iff.rfl,
      fun t t' h => ?_⟩
    rw [hP] at h
    exact ⟨hρ.defeq h.1, h.2.ren hC hρ⟩
  | univ l hl hT hTs hP =>
    intro m Δ ρ hρ
    refine ⟨_, .univ l hl (hρ.defeq hT) (WHRedS.ren hC ρ hTs) fun _ _ => Iff.rfl,
      fun t t' h => ?_⟩
    rw [hP] at h
    exact ⟨hρ.defeq h.1, hUm l hl _ _ ρ _ _ hρ h.2.1, h.2.2.ren hC hρ⟩
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB hdom hcod hresp hP _ _ =>
    intro m Δ ρ hρ
    have hB' : E[Δ.snoc (ren ρ A)] ⊢ B.subst (renS ρ).lift : .sort l₂ :=
      hB.substitution (SubstWF.lift ⟨_, hA⟩ hρ.substWF)
    refine ⟨fun f f' => E[Δ] ⊢ f ≡ f' : ren ρ T ∧ ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ' : Ren m k)
        (a a' : Expr ζ 0 k), TRen E Θ Δ ρ' → PA Θ (Ren.comp ρ' ρ) a a' →
          PB Θ (Ren.comp ρ' ρ) a (.app (ren ρ' f) a) (.app (ren ρ' f') a'),
      .pi (fun Θ ρ' => PA Θ (Ren.comp ρ' ρ)) (fun Θ ρ' => PB Θ (Ren.comp ρ' ρ)) hl
        (hρ.defeq hT) (WHRedS.ren hC ρ hTp) (hρ.defeq hA) hB' (fun Θ ρ' hρ' => ?_)
        (fun Θ ρ' a a' hρ' ha => ?_) (fun Θ ρ' a a' hρ' ha => hresp Θ _ a a' (hρ'.comp hρ) ha)
        fun _ _ => Iff.rfl, fun f f' h => ?_⟩
    · rw [ren_ren]; exact hdom Θ _ (hρ'.comp hρ)
    · rw [cod_ren]; exact hcod Θ _ a a' (hρ'.comp hρ) ha
    · rw [hP] at h
      refine ⟨hρ.defeq h.1, fun Θ ρ' a a' hρ' ha => ?_⟩
      rw [ren_ren, ren_ren]
      exact h.2 Θ _ a a' (hρ'.comp hρ) ha

omit hC in
theorem UnivB.mono {l : Level 0} {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m}
    (hρ : TRen E Δ Γ ρ) {A A' : Expr ζ 0 n} (h : UnivB E l Γ A A') :
    UnivB E l Δ (ren ρ A) (ren ρ A') := by
  intro k Θ ρ' hρ'
  rw [ren_ren, ren_ren]
  exact h Θ _ (hρ'.comp hρ)

theorem TyB.mono {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ T P) {m : Nat} {Δ : Ctx ζ 0 0 m}
    {ρ : Ren n m} (hρ : TRen E Δ Γ ρ) :
    ∃ P' : Expr ζ 0 m → Expr ζ 0 m → Prop, TyB E K Δ (ren ρ T) P' ∧
      ∀ t t', P t t' → P' (ren ρ t) (ren ρ t') := by
  rw [TyB_eq] at h
  obtain ⟨P', h1, h2⟩ := TyBU.mono hC (U := fun l _ {_} Γ A A' => UnivB E l Γ A A')
    (fun _ _ _ _ _ _ _ _ _ hρ h => UnivB.mono hρ h) h hρ
  exact ⟨P', by rw [TyB_eq]; exact h1, h2⟩

end

/-! ## Cumulativity -/

theorem TyB.cumul {E : Env ζ} {K K' : Nat} (hK : K ≤ K') {n : Nat} {Γ : Ctx ζ 0 0 n}
    {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ T P) :
    TyB E K' Γ T P := by
  rw [TyB_eq] at h ⊢
  induction h with
  | prop hT hP => exact .prop hT hP
  | ne hl hT hTe he hP => exact .ne hl hT hTe he hP
  | univ l hl hT hTs hP => exact .univ l (by omega) hT hTs hP
  | pi PA PB hl hT hTp hA hB _ _ hresp hP ihA ihB =>
    exact .pi PA PB hl hT hTp hA hB ihA ihB hresp hP

/-! ## Weak-head expansion -/

section
variable {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC

omit hC in
/-- Reducible types are closed under weak-head expansion. -/
theorem TyBU.headTy {K : Nat} {U : URel ζ K} {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {T T' : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop} {u : Level 0}
    (h : TyBU E K U Γ T P) (hT' : E[Γ] ⊢ T' : .sort u) (hred : E ⊢ T' ⤳* T) :
    TyBU E K U Γ T' P := by
  have D := whredS_sort hE hΓ hT' hred
  have hTT : E[Γ] ⊢ T ≡ T' typ := .ofDefEq D.symm
  cases h with
  | prop hT hP =>
    have := sort_uniq hE hΓ D.right hT
    subst this
    exact .prop hT' fun t t' => (hP t t').trans ⟨hTT.conv, hTT.symm.conv⟩
  | ne hl hT hTe he hP =>
    have := sort_uniq hE hΓ D.right hT
    subst this
    exact .ne hl hT' (hred.trans hTe) he fun t t' =>
      (hP t t').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | univ l hl hT hTs hP =>
    have := sort_uniq hE hΓ D.right hT
    subst this
    exact .univ l hl hT' (hred.trans hTs) fun A A' =>
      (hP A A').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | pi PA PB hl hT hTp hA hB hdom hcod hresp hP =>
    have := sort_uniq hE hΓ D.right hT
    subst this
    exact .pi PA PB hl hT' (hred.trans hTp) hA hB hdom hcod hresp fun f f' =>
      (hP f f').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)

omit hC in
theorem TyB.headTy {K n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {T T' : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} {u : Level 0} (h : TyB E K Γ T P)
    (hT' : E[Γ] ⊢ T' : .sort u) (hred : E ⊢ T' ⤳* T) : TyB E K Γ T' P := by
  rw [TyB_eq] at h ⊢
  exact TyBU.headTy hE hΓ h hT' hred

theorem UnivB.head {l : Level 0} {n : Nat} {Γ : Ctx ζ 0 0 n} {t s A' : Expr ζ 0 n}
    (h : UnivB E l Γ s A') (hred : E ⊢ t ⤳* s) (ht : E[Γ] ⊢ t : .sort l) :
    UnivB E l Γ t A' := by
  intro m Δ ρ hρ
  obtain ⟨P, h1, h2⟩ := h Δ ρ hρ
  exact ⟨P, TyB.headTy hE hρ.wf h1 (hρ.defeq ht) (WHRedS.ren hC ρ hred), h2⟩

/-- The element relation is closed under weak-head expansion on the left. -/
theorem TyBU.head {K : Nat} {U : URel ζ K}
    (hUh : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (t s A' : Expr ζ 0 n),
      U l hl Γ s A' → E ⊢ t ⤳* s → E[Γ] ⊢ t : .sort l → U l hl Γ t A')
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyBU E K U Γ T P) : E[Γ] ⊢ ok → ∀ {t s s' : Expr ζ 0 n}, E ⊢ t ⤳* s →
      E[Γ] ⊢ t : T → P s s' → P t s' := by
  induction h with
  | prop hT hP =>
    intro hΓ t s s' hred ht hs
    rw [hP] at hs ⊢
    exact (WHRedS.defeq hE hΓ hred ht).trans hs
  | ne hl hT hTe he hP =>
    intro hΓ t s s' hred ht hs
    rw [hP] at hs ⊢
    exact ⟨(WHRedS.defeq hE hΓ hred ht).trans hs.1, hs.2.head hred⟩
  | @univ n Γ T l hl P hT hTs hP =>
    intro hΓ t s s' hred ht hs
    rw [hP] at hs ⊢
    have ht' : E[Γ] ⊢ t : .sort l := (TypeEq.ofDefEq (whredS_sort hE hΓ hT hTs)).conv ht
    exact ⟨(WHRedS.defeq hE hΓ hred ht).trans hs.1, hUh l hl _ t s s' hs.2.1 hred ht',
      hs.2.2.head hred⟩
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB hdom hcod hresp hP _ ihB =>
    intro hΓ t s s' hred ht hs
    rw [hP] at hs ⊢
    refine ⟨(WHRedS.defeq hE hΓ hred ht).trans hs.1, fun Δ ρ a a' hρ ha => ?_⟩
    have hTpi := TypeEq.ofDefEq (whredS_sort hE hΓ hT hTp)
    have htpi : E[Δ] ⊢ ren ρ t : .forallE (ren ρ A) (B.subst (renS ρ).lift) :=
      hρ.defeq (hTpi.conv ht)
    have haA : E[Δ] ⊢ a : ren ρ A := ((hdom Δ ρ hρ).typed ha).left
    exact ihB Δ ρ a a' hρ ha hρ.wf (WHRedS.app (WHRedS.ren hC ρ hred))
      (app_congr htpi haA) (hs.2 Δ ρ a a' hρ ha)

theorem TyB.head {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ T P) (hΓ : E[Γ] ⊢ ok)
    {t s s' : Expr ζ 0 n} (hred : E ⊢ t ⤳* s) (ht : E[Γ] ⊢ t : T) (hs : P s s') : P t s' := by
  rw [TyB_eq] at h
  exact TyBU.head hE hC (U := fun l _ {_} Γ A A' => UnivB E l Γ A A')
    (fun _ _ _ _ _ _ _ h hred ht => UnivB.head hE hC h hred ht) h hΓ
    hred ht hs

/-- Weak-head expansion on both sides. -/
theorem TyB.head2 {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ T P) (hΓ : E[Γ] ⊢ ok)
    {t s t' s' : Expr ζ 0 n} (hred : E ⊢ t ⤳* s) (ht : E[Γ] ⊢ t : T) (hred' : E ⊢ t' ⤳* s')
    (ht' : E[Γ] ⊢ t' : T) (hs : P s s') : P t t' :=
  TyB.head hE hC h hΓ hred ht
    (TyB.symm hE hC h hΓ (TyB.head hE hC h hΓ hred' ht' (TyB.symm hE hC h hΓ hs)))

end

/-! ## Reflection of neutrals -/

section
variable {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC

/-- `≡` terms that reduce to comparable neutrals are related. -/
theorem TyBU.reflect {K : Nat} {U : URel ζ K}
    (hUr : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (t t' : Expr ζ 0 n),
      E[Γ] ⊢ ok → E[Γ] ⊢ t ≡ t' : .sort l → NeR E Γ t t' → U l hl Γ t t')
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyBU E K U Γ T P) : E[Γ] ⊢ ok → ∀ {t t' : Expr ζ 0 n}, E[Γ] ⊢ t ≡ t' : T →
      NeR E Γ t t' → P t t' := by
  induction h with
  | prop hT hP => intro _ t t' d _; exact (hP t t').2 d
  | ne hl hT hTe he hP => intro _ t t' d hn; exact (hP t t').2 ⟨d, hn⟩
  | univ l hl hT hTs hP =>
    intro hΓ t t' d hn
    have d' := (TypeEq.ofDefEq (whredS_sort hE hΓ hT hTs)).conv d
    exact (hP t t').2 ⟨d, hUr l hl _ t t' hΓ d' hn, NeCompat.of_neR hn⟩
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB hdom hcod hresp hP _ ihB =>
    intro hΓ t t' d hn
    refine (hP t t').2 ⟨d, fun Δ ρ a a' hρ ha => ?_⟩
    have hTpi := TypeEq.ofDefEq (whredS_sort hE hΓ hT hTp)
    have dpi : E[Δ] ⊢ ren ρ t ≡ ren ρ t' : .forallE (ren ρ A) (B.subst (renS ρ).lift) :=
      hρ.defeq (hTpi.conv d)
    have haa := (hdom Δ ρ hρ).typed ha
    exact ihB Δ ρ a a' hρ ha hρ.wf (app_congr dpi haa) ((hn.ren hC hρ).app haa)

omit hE in
theorem UnivB.reflect {l : Level 0} {n : Nat} {Γ : Ctx ζ 0 0 n} {t t' : Expr ζ 0 n}
    (d : E[Γ] ⊢ t ≡ t' : .sort l) (hn : NeR E Γ t t') : UnivB E l Γ t t' := by
  intro m Δ ρ hρ
  have dρ : E[Δ] ⊢ ren ρ t ≡ ren ρ t' : .sort l := hρ.defeq d
  have hnρ := hn.ren hC hρ
  obtain ⟨e, e', h1, h2, h3⟩ := hnρ
  have hTT : E[Δ] ⊢ ren ρ t ≡ ren ρ t' typ := .ofDefEq dρ
  by_cases hl0 : l = .zero
  · subst hl0
    refine ⟨fun s s' => E[Δ] ⊢ s ≡ s' : ren ρ t, ?_, ?_⟩
    · rw [TyB_eq]; exact .prop dρ.left fun _ _ => Iff.rfl
    · rw [TyB_eq]
      exact .prop dρ.right fun _ _ => ⟨hTT.conv, hTT.symm.conv⟩
  · refine ⟨fun s s' => E[Δ] ⊢ s ≡ s' : ren ρ t ∧ NeR E Δ s s', ?_, ?_⟩
    · rw [TyB_eq]; exact .ne hl0 dρ.left h1 h3.isNe.1 fun _ _ => Iff.rfl
    · rw [TyB_eq]
      exact .ne hl0 dρ.right h2 h3.isNe.2 fun _ _ =>
        and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl

theorem TyB.reflect {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ T P) (hΓ : E[Γ] ⊢ ok)
    {t t' : Expr ζ 0 n} (d : E[Γ] ⊢ t ≡ t' : T) (hn : NeR E Γ t t') : P t t' := by
  rw [TyB_eq] at h
  exact TyBU.reflect hE hC (fun _ _ _ _ _ _ _ d hn => UnivB.reflect hC d hn) h hΓ d hn

end

/-! ## Inversions -/

section
variable {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC

/-- The elements of a reducible proposition: all proofs are related. -/
theorem TyB.prop_inv {K n : Nat} {Γ : Ctx ζ 0 0 n} {X : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ X P) (hΓ : E[Γ] ⊢ ok)
    (hX : E[Γ] ⊢ X : .prop) : ∀ t t', P t t' ↔ E[Γ] ⊢ t ≡ t' : X := by
  have h0 : TyB E K Γ X fun t t' => E[Γ] ⊢ t ≡ t' : X := by
    rw [TyB_eq]; exact .prop hX fun _ _ => Iff.rfl
  exact TyB.det hE hC h h0 hΓ

/-- The elements of a reducible sort are the related types of its level. -/
theorem TyB.sort_inv {K n : Nat} {Γ : Ctx ζ 0 0 n} {l : Level 0}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB E K Γ (.sort l) P) (hΓ : E[Γ] ⊢ ok) :
    ∀ A A', P A A' ↔ E[Γ] ⊢ A ≡ A' : .sort l ∧ UnivB E l Γ A A' ∧ NeCompat E Γ A A' := by
  rw [TyB_eq] at h
  cases h with
  | prop hT _ =>
    exact absurd (sort_uniq hE hΓ .sortDF hT) (Level.succ_ne_zero l)
  | ne _ _ hT he _ =>
    have := WhNf.det hC (.sort l) (.ne he) .refl hT
    subst this; cases he
  | univ l' hl' _ hT hP =>
    have := WhNf.det hC (.sort l) (.sort l') .refl hT
    cases this
    exact hP
  | pi PA PB _ _ hT _ _ _ _ _ _ =>
    have := WhNf.det hC (.sort l) (.forallE _ _) .refl hT
    cases this

end

end NaturalModel.Norm
