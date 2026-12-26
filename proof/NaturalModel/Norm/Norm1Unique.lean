import NaturalModel.Norm.Norm1Main

/-!
# Uniqueness of normal forms from the spine injectivity of neutrals

Syntactic uniqueness over core environments: normal forms `≡` at a type
are equal, by mutual induction on `Ne`/`Nf`, from

* the typing of normal forms in well-formed contexts (`Ne.typedAt`, `Nf.typedAt`; this is why
  `Nf.marker` asks for an inhabitant),
* the inversion of a normal form up to conversion of its type (`Nf.shape`),
* the injectivity of sorts and Π-types (Metalean's `TypeEq.sort_inj`, `TypeEq.forallE_inj`),
* the no-confusion of sorts, Π-types and neutrals (`Norm1NoConf.lean`),
* the open step `NeSpine E`: neutrals `≡` at a type are equal or are applications with `≡` heads
  and `≡` arguments (spine injectivity).
-/

namespace NaturalModel.Norm

open Metalean

variable {ζ : Sigs} {E : Env ζ}

/-! ## Normal forms are typed -/

section
variable (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC

mutual

theorem Ne.typedAt : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {e T : Expr ζ 0 n}, Ne E Γ e T →
    E[Γ] ⊢ ok → E[Γ] ⊢ e : T
  | _, _, _, _, .var v, hΓ => hΓ.var v
  | _, _, _, _, .opaque η ls, _ => by
    obtain ⟨_, hu⟩ := (hE.entryWF η).constType (Γ := _) ls
    exact .constDF hu
  | _, _, _, _, .app hf ha, hΓ => app_congr_fn hΓ (Ne.typedAt hf hΓ) (Nf.typedAt ha hΓ)
  | _, _, _, _, .recr (η := η) .., _ => (hC.not_ind η).elim
  | _, _, _, _, .proj (η := η) .., _ => (hC.not_ind η).elim
  | _, _, _, _, .recrP (η := η) .., _ => (hC.not_ind η).elim
  | _, _, _, _, .conv h hA, hΓ => .defeqDF hA (Ne.typedAt h hΓ)

theorem Nf.typedAt : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {v A : Expr ζ 0 n}, Nf E Γ v A →
    E[Γ] ⊢ ok → E[Γ] ⊢ v : A
  | _, _, _, _, .neInd (η := η) .., _ => (hC.not_ind η).elim
  | _, _, _, _, .neSort h, hΓ => Ne.typedAt h hΓ
  | _, _, _, _, .neNe _ _ h, hΓ => Ne.typedAt h hΓ
  | _, _, _, _, .sort _, _ => (fun _ => .sortDF) hE
  | _, _, _, _, .pi hA hB, hΓ =>
    have hA' := Nf.typedAt hA hΓ
    .forallEDF hA' (Nf.typedAt hB (hΓ.snoc ⟨_, hA'⟩)) (Nf.typedAt hB (hΓ.snoc ⟨_, hA'⟩))
  | _, _, _, _, .lam hA hB _ hb, hΓ =>
    have hA' := Nf.typedAt hA hΓ
    .lamDF hA' hB hB (Nf.typedAt hb (hΓ.snoc ⟨_, hA'⟩)) (Nf.typedAt hb (hΓ.snoc ⟨_, hA'⟩))
  | _, _, _, _, .ind (η := η) .., _ => (hC.not_ind η).elim
  | _, _, _, _, .ctor (η := η) .., _ => (hC.not_ind η).elim
  | _, _, _, _, .marker _ hh, _ => marker_typed hh
  | _, _, _, _, .conv h hA, hΓ => .defeqDF hA (Nf.typedAt h hΓ)

end

end


/-! ## Inversion of normal forms up to conversion of the type -/

/-- The shapes of a normal form of the core, with its type up to `≡`. -/
def NfShape (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (w A : Expr ζ 0 n) : Prop :=
  (∃ T, Ne E Γ w T ∧ E[Γ] ⊢ T ≡ A typ ∧
      ((∃ l, T = .sort l) ∨ ∃ l, l ≠ .zero ∧ Ne E Γ T (.sort l))) ∨
    (∃ l, w = .sort l ∧ E[Γ] ⊢ .sort (.succ l) ≡ A typ) ∨
    (∃ (A₁ : Expr ζ 0 n) (B₁ : Expr ζ 0 (n + 1)) (l₁ l₂ : Level 0), w = .forallE A₁ B₁ ∧
      Nf E Γ A₁ (.sort l₁) ∧ Nf E (Γ.snoc A₁) B₁ (.sort l₂) ∧
      E[Γ] ⊢ .sort (.imax l₁ l₂) ≡ A typ) ∨
    (∃ (A₁ : Expr ζ 0 n) (b B : Expr ζ 0 (n + 1)) (l₁ l₂ : Level 0), w = .lam A₁ b ∧
      Nf E Γ A₁ (.sort l₁) ∧ E[Γ.snoc A₁] ⊢ B : .sort l₂ ∧ l₂ ≠ .zero ∧
      Nf E (Γ.snoc A₁) b B ∧ E[Γ] ⊢ .forallE A₁ B ≡ A typ) ∨
    (∃ p, w = marker E Γ p ∧ Nf E Γ p .prop ∧ E[Γ] ⊢ p ≡ A typ)

theorem NfShape.conv {n : Nat} {Γ : Ctx ζ 0 0 n} {w A A' : Expr ζ 0 n} (h : NfShape E Γ w A)
    (hA : E[Γ] ⊢ A ≡ A' typ) : NfShape E Γ w A' := by
  rcases h with ⟨T, h1, h2, h3⟩ | ⟨l, h1, h2⟩ | ⟨A₁, B₁, l₁, l₂, h1, h2, h3, h4⟩ |
    ⟨A₁, b, B, l₁, l₂, h1, h2, h3, h4, h5, h6⟩ | ⟨p, h1, h2, h3⟩
  · exact .inl ⟨T, h1, h2.trans hA, h3⟩
  · exact .inr (.inl ⟨l, h1, h2.trans hA⟩)
  · exact .inr (.inr (.inl ⟨A₁, B₁, l₁, l₂, h1, h2, h3, h4.trans hA⟩))
  · exact .inr (.inr (.inr (.inl ⟨A₁, b, B, l₁, l₂, h1, h2, h3, h4, h5, h6.trans hA⟩)))
  · exact .inr (.inr (.inr (.inr ⟨p, h1, h2, h3.trans hA⟩)))

section
variable (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC

theorem Nf.shape : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {w A : Expr ζ 0 n}, Nf E Γ w A →
    E[Γ] ⊢ ok → NfShape E Γ w A
  | _, _, _, _, .neInd (η := η) .., _ => (hC.not_ind η).elim
  | _, _, _, _, .neSort (l := l) h, _ => .inl ⟨_, h, .ofDefEq (.sortDF (l := l)), .inl ⟨l, rfl⟩⟩
  | _, _, _, _, .neNe hl hA h, hΓ =>
    .inl ⟨_, h, .ofDefEq (Ne.typedAt hE hC hA hΓ), .inr ⟨_, hl, hA⟩⟩
  | _, _, _, _, .sort l, _ => .inr (.inl ⟨l, rfl, .ofDefEq .sortDF⟩)
  | _, _, _, _, .pi hA hB, _ => .inr (.inr (.inl ⟨_, _, _, _, rfl, hA, hB, .ofDefEq .sortDF⟩))
  | _, _, _, _, .lam hA hB hl hb, hΓ =>
    have hA' := Nf.typedAt hE hC hA hΓ
    .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, hA, hB, hl, hb,
      .ofDefEq (.forallEDF hA' hB hB)⟩)))
  | _, _, _, _, .ind (η := η) .., _ => (hC.not_ind η).elim
  | _, _, _, _, .ctor (η := η) .., _ => (hC.not_ind η).elim
  | _, _, _, _, .marker hp _, hΓ =>
    .inr (.inr (.inr (.inr ⟨_, rfl, hp, .ofDefEq (Nf.typedAt hE hC hp hΓ)⟩)))
  | _, _, _, _, .conv h hA, hΓ => (Nf.shape h hΓ).conv (.ofDefEq hA)

end

theorem Ne.app_inv' : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {e T : Expr ζ 0 n}, Ne E Γ e T →
    ∀ {f a : Expr ζ 0 n}, e = .app f a →
      ∃ (A : Expr ζ 0 n) (B : Expr ζ 0 (n + 1)), Ne E Γ f (.forallE A B) ∧ Nf E Γ a A
  | _, _, _, _, .var _, _, _, h => nomatch h
  | _, _, _, _, .opaque _ _, _, _, h => nomatch h
  | _, _, _, _, .app hf ha, _, _, h => by cases h; exact ⟨_, _, hf, ha⟩
  | _, _, _, _, .recr .., _, _, h => nomatch h
  | _, _, _, _, .proj .., _, _, h => by
    rw [Inductive.IsStructure.projTerm_eq_recr] at h
    cases h
  | _, _, _, _, .recrP .., _, _, h => nomatch h
  | _, _, _, _, .conv h' _, _, _, h => Ne.app_inv' h' h

theorem Ne.app_inv {n : Nat} {Γ : Ctx ζ 0 0 n} {f a T : Expr ζ 0 n} (h : Ne E Γ (.app f a) T) :
    ∃ (A : Expr ζ 0 n) (B : Expr ζ 0 (n + 1)), Ne E Γ f (.forallE A B) ∧ Nf E Γ a A :=
  h.app_inv' rfl

/-! ## Separation lemmas -/

section
variable (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
include hE hΓ

/-- A sort is not a proposition. -/
theorem sort_not_prop {X p : Expr ζ 0 n} {u : Level 0} (hp : E[Γ] ⊢ p : .prop)
    (hX : E[Γ] ⊢ X : .sort u) (h : E[Γ] ⊢ X ≡ p typ) : u = .zero := by
  have D := TypeEq.defeq_of_sort hE hΓ h.symm hp
  exact (TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ D.right hX)).symm

theorem sort_ne_prop {p : Expr ζ 0 n} {u : Level 0} (hp : E[Γ] ⊢ p : .prop)
    (h : E[Γ] ⊢ .sort u ≡ p typ) : False :=
  Level.succ_ne_zero u (sort_not_prop hE hΓ hp .sortDF h)

theorem forallE_ne_prop {p A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0}
    (hp : E[Γ] ⊢ p : .prop) (hA : E[Γ] ⊢ A : .sort l₁) (hB : E[Γ.snoc A] ⊢ B : .sort l₂)
    (hl : l₂ ≠ .zero) (h : E[Γ] ⊢ .forallE A B ≡ p typ) : False :=
  hl (level_imax_eq_zero (sort_not_prop hE hΓ hp (.forallEDF hA hB hB) h))

omit hE in
/-- The body of a λ from the equality of two λ's with the same domain. -/
theorem lam_body {A : Expr ζ 0 n} {b b' B : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0}
    (hA : E[Γ] ⊢ A : .sort l₁) (hB : E[Γ.snoc A] ⊢ B : .sort l₂) (hb : E[Γ.snoc A] ⊢ b : B)
    (hb' : E[Γ.snoc A] ⊢ b' : B) (D : E[Γ] ⊢ .lam A b ≡ .lam A b' : .forallE A B) :
    E[Γ.snoc A] ⊢ b ≡ b' : B := by
  have hok : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨_, hA⟩
  have hw := SubstWF.wk (E := E) A hΓ
  have hσ := SubstWF.lift ⟨_, hA⟩ hw
  have hx : E[Γ.snoc A] ⊢ .var (Fin.last n) : A.subst Subst.wk := by
    rw [Expr.subst_wk]; exact hok.varLast
  have hAw : E[Γ.snoc A] ⊢ A.subst Subst.wk : .sort l₁ := by
    rw [Expr.subst_wk]; exact hA.wk A
  have hinst : ∀ e : Expr ζ 0 (n + 1), (e.subst Subst.wk.lift).inst (.var (Fin.last n)) = e := by
    intro e
    rw [subst_lift_inst]
    have : (Subst.wk : Subst ζ 0 n (n + 1)).extend (.var (Fin.last n)) = Subst.id := by
      funext v
      cases v using Fin.lastCases with
      | last => simp [Subst.id]
      | cast v => simp [Subst.wk, Subst.id]
    rw [this, Expr.subst_id]
  have beta : ∀ c : Expr ζ 0 (n + 1), E[Γ.snoc A] ⊢ c : B →
      E[Γ.snoc A] ⊢ .app ((Expr.lam A c).subst Subst.wk) (.var (Fin.last n)) ≡ c : B := by
    intro c hc
    have hB' := hB.substitution hσ
    have hc' := hc.substitution hσ
    have h := Defeq.beta hAw hB' hc' hx (hB'.substitution (SubstWF.inst hok hx))
      (hc'.substitution (SubstWF.inst hok hx))
    rw [hinst, hinst] at h
    exact h
  have happ := app_congr_fn hok (D.substitution hw) hx
  have hcod : ((B.subst Subst.wk.lift).inst (.var (Fin.last n))) = B := hinst B
  rw [hcod] at happ
  exact (beta b hb).symm.trans (happ.trans (beta b' hb'))

end


/-! ## Uniqueness -/

/-- The open step of the uniqueness proof: neutrals `≡` at a type that is not a proposition
are equal, or are applications with `≡` heads and `≡` arguments (spine injectivity). At a
proposition the statement would be false (two proof variables are `≡` by proof irrelevance);
normal forms contain no neutral of propositional type. -/
structure NeSpine (E : Env ζ) : Prop where
  spine : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (e e' T T' X : Expr ζ 0 n) (l : Level 0), E[Γ] ⊢ ok →
    Ne E Γ e T → E[Γ] ⊢ T : .sort l → l ≠ .zero → Ne E Γ e' T' → E[Γ] ⊢ e ≡ e' : X →
      e = e' ∨ ∃ f a f' a', e = .app f a ∧ e' = .app f' a' ∧ (∃ Y, E[Γ] ⊢ f ≡ f' : Y) ∧
        ∃ Z, E[Γ] ⊢ a ≡ a' : Z

/-- The head of an application at a type that is not a proposition is not a proof. -/
theorem pi_sort_ne_zero (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {f a A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} {l : Level 0} (hf : E[Γ] ⊢ f : .forallE A B)
    (ha : E[Γ] ⊢ a : A) (hT : E[Γ] ⊢ B.inst a : .sort l) (hl : l ≠ .zero) :
    ∃ u, E[Γ] ⊢ .forallE A B : .sort u ∧ u ≠ .zero := by
  obtain ⟨_, hu⟩ := hf.regular
  obtain ⟨l₁, l₂, hA, hB, _⟩ := Defeq.forallE_ty_inv hu
  have hBa : E[Γ] ⊢ B.inst a : .sort l₂ := hB.substitution (SubstWF.inst hΓ ha)
  have h2 := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hBa hT)
  subst h2
  exact ⟨_, .forallEDF hA hB hB, fun h => hl (level_imax_eq_zero h)⟩

section
variable (hE : EnvWF E) (hC : CoreSigs ζ) (hS : NeSpine E)
include hE hC hS

mutual

/-- Neutrals at a type that is not a proposition, `≡` at some type, are equal. -/
theorem Ne.uniq : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {e T : Expr ζ 0 n}, Ne E Γ e T → E[Γ] ⊢ ok →
    ∀ {l : Level 0}, E[Γ] ⊢ T : .sort l → l ≠ .zero →
    ∀ {e' T' X : Expr ζ 0 n}, Ne E Γ e' T' → E[Γ] ⊢ e ≡ e' : X → e = e'
  | _, Γ, _, _, .var v, hΓ, _, hT, hl, _, _, _, h', d => by
    rcases hS.spine Γ _ _ _ _ _ _ hΓ (.var v) hT hl h' d with heq | ⟨_, _, _, _, h1, _⟩
    · exact heq
    · exact nomatch h1
  | _, Γ, _, _, .opaque η ls, hΓ, _, hT, hl, _, _, _, h', d => by
    rcases hS.spine Γ _ _ _ _ _ _ hΓ (.opaque η ls) hT hl h' d with heq | ⟨_, _, _, _, h1, _⟩
    · exact heq
    · exact nomatch h1
  | _, Γ, _, _, .app hf ha, hΓ, _, hT, hl, _, _, _, h', d => by
    rcases hS.spine Γ _ _ _ _ _ _ hΓ (.app hf ha) hT hl h' d with
      heq | ⟨f₁, a₁, f', a', h1, rfl, ⟨_, hff⟩, ⟨_, haa⟩⟩
    · exact heq
    · cases h1
      obtain ⟨A', B', hf', ha'⟩ := Ne.app_inv h'
      have hfA := Ne.typedAt hE hC hf hΓ
      have haA := Nf.typedAt hE hC ha hΓ
      obtain ⟨u, hu, hu0⟩ := pi_sort_ne_zero hE hΓ hfA haA hT hl
      have hfeq := Ne.uniq hf hΓ hu hu0 hf' hff
      subst hfeq
      have hfA' := Ne.typedAt hE hC hf' hΓ
      obtain ⟨hAA', _, -⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hfA hfA')
      have hcong := (Defeq.uniqTy hE hΓ haa.left haA).conv haa
      rw [Nf.uniq ha hΓ (ha'.convTE hAA'.symm) hcong]
  | _, _, _, _, .recr (η := η) .., _, _, _, _, _, _, _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .proj (η := η) .., _, _, _, _, _, _, _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .recrP (η := η) .., _, _, _, _, _, _, _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .conv h hA, hΓ, _, hT, hl, _, _, _, h', d => by
    have hll := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hA.right hT)
    subst hll
    exact Ne.uniq h hΓ hA.left hl h' d

/-- Normal forms `≡` at a type are equal. -/
theorem Nf.uniq : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {v A : Expr ζ 0 n}, Nf E Γ v A → E[Γ] ⊢ ok →
    ∀ {w : Expr ζ 0 n}, Nf E Γ w A → E[Γ] ⊢ v ≡ w : A → v = w
  | _, _, _, _, .neInd (η := η) .., _, _, _, _ => (fun _ => (hC.not_ind η).elim) hS
  | _, _, _, _, .neSort hN, hΓ, _, hw, d => by
    rcases Nf.shape hE hC hw hΓ with ⟨T, hwN, _, _⟩ | ⟨l', rfl, _⟩ |
      ⟨A₂, B₂, _, _, rfl, _, _, _⟩ | ⟨A₂, b₂, B₂, _, _, rfl, _, _, _, _, hT⟩ |
      ⟨p', rfl, hp', hT⟩
    · exact Ne.uniq hN hΓ .sortDF (Level.succ_ne_zero _) hwN d
    · exact (noConf_ne_sort hE hC hΓ hN (.ofDefEq d)).elim
    · exact (noConf_ne_pi hE hC hΓ hN (.ofDefEq d)).elim
    · exact (noConf_sort_pi hE hΓ hT.symm).elim
    · exact (sort_ne_prop hE hΓ (Nf.typedAt hE hC hp' hΓ) hT.symm).elim
  | _, _, _, _, .neNe hl hA hN, hΓ, _, hw, d => by
    rcases Nf.shape hE hC hw hΓ with ⟨T, hwN, _, _⟩ | ⟨l', rfl, hT⟩ |
      ⟨A₂, B₂, _, _, rfl, _, _, hT⟩ | ⟨A₂, b₂, B₂, _, _, rfl, _, _, _, _, hT⟩ |
      ⟨p', rfl, hp', hT⟩
    · exact Ne.uniq hN hΓ (Ne.typedAt hE hC hA hΓ) hl hwN d
    · exact (noConf_ne_sort hE hC hΓ hA hT.symm).elim
    · exact (noConf_ne_sort hE hC hΓ hA hT.symm).elim
    · exact (noConf_ne_pi hE hC hΓ hA hT.symm).elim
    · exact (hl (sort_not_prop hE hΓ (Nf.typedAt hE hC hp' hΓ) (Ne.typedAt hE hC hA hΓ)
        hT.symm)).elim
  | _, _, _, _, .sort l, hΓ, _, hw, d => by
    rcases Nf.shape hE hC hw hΓ with ⟨T, hwN, _, _⟩ | ⟨l', rfl, _⟩ |
      ⟨A₂, B₂, _, _, rfl, _, _, _⟩ | ⟨A₂, b₂, B₂, _, _, rfl, _, _, _, _, hT⟩ |
      ⟨p', rfl, hp', hT⟩
    · exact (noConf_ne_sort hE hC hΓ hwN (.ofDefEq d.symm)).elim
    · rw [TypeEq.sort_inj hE hΓ (.ofDefEq d)]
    · exact (noConf_sort_pi hE hΓ (.ofDefEq d)).elim
    · exact (noConf_sort_pi hE hΓ hT.symm).elim
    · exact (sort_ne_prop hE hΓ (Nf.typedAt hE hC hp' hΓ) hT.symm).elim
  | _, _, _, _, .pi hA₁ hB₁, hΓ, _, hw, d => by
    rcases Nf.shape hE hC hw hΓ with ⟨T, hwN, _, _⟩ | ⟨l', rfl, _⟩ |
      ⟨A₂, B₂, _, _, rfl, hA₂, hB₂, _⟩ | ⟨A₂, b₂, B₂, _, _, rfl, _, _, _, _, hT⟩ |
      ⟨p', rfl, hp', hT⟩
    · exact (noConf_ne_pi hE hC hΓ hwN (.ofDefEq d.symm)).elim
    · exact (noConf_sort_pi hE hΓ (.ofDefEq d.symm)).elim
    · obtain ⟨hAi, hBi, -⟩ := TypeEq.forallE_inj hE hΓ (.ofDefEq d)
      have hA₁ty := Nf.typedAt hE hC hA₁ hΓ
      have hAeq := TypeEq.defeq_of_sort hE hΓ hAi hA₁ty
      have hA₂' := hA₂.convTE (Defeq.uniqTy hE hΓ (Nf.typedAt hE hC hA₂ hΓ) hAeq.right)
      have hAA := Nf.uniq hA₁ hΓ hA₂' hAeq
      subst hAA
      have hok : E[_] ⊢ ok := hΓ.snoc ⟨_, hA₁ty⟩
      have hB₁ty := Nf.typedAt hE hC hB₁ hok
      have hBeq := TypeEq.defeq_of_sort hE hok hBi hB₁ty
      have hB₂' := hB₂.convTE (Defeq.uniqTy hE hok (Nf.typedAt hE hC hB₂ hok) hBeq.right)
      rw [Nf.uniq hB₁ hok hB₂' hBeq]
    · exact (noConf_sort_pi hE hΓ hT.symm).elim
    · exact (sort_ne_prop hE hΓ (Nf.typedAt hE hC hp' hΓ) hT.symm).elim
  | _, _, _, _, .lam hA₁ hB hl₂ hb, hΓ, _, hw, d => by
    have hA₁ty := Nf.typedAt hE hC hA₁ hΓ
    rcases Nf.shape hE hC hw hΓ with ⟨T, _, hT, hTs⟩ | ⟨l', rfl, hT⟩ |
      ⟨A₂, B₂, _, _, rfl, _, _, hT⟩ | ⟨A₂, b₂, B₂, _, _, rfl, hA₂, hB₂, _, hb₂, hT⟩ |
      ⟨p', rfl, hp', hT⟩
    · rcases hTs with ⟨l', rfl⟩ | ⟨l', _, hTne⟩
      · exact (noConf_sort_pi hE hΓ hT).elim
      · exact (noConf_ne_pi hE hC hΓ hTne hT).elim
    · exact (noConf_sort_pi hE hΓ hT).elim
    · exact (noConf_sort_pi hE hΓ hT).elim
    · obtain ⟨hAi, hBi, -⟩ := TypeEq.forallE_inj hE hΓ hT
      have hAeq := TypeEq.defeq_of_sort hE hΓ hAi.symm hA₁ty
      have hA₂' := hA₂.convTE (Defeq.uniqTy hE hΓ (Nf.typedAt hE hC hA₂ hΓ) hAeq.right)
      have hAA := Nf.uniq hA₁ hΓ hA₂' hAeq
      subst hAA
      have hok : E[_] ⊢ ok := hΓ.snoc ⟨_, hA₁ty⟩
      have hb₂' := hb₂.convTE hBi
      have hbody := lam_body hΓ hA₁ty hB (Nf.typedAt hE hC hb hok)
        (Nf.typedAt hE hC hb₂' hok) d
      rw [Nf.uniq hb hok hb₂' hbody]
    · exact (forallE_ne_prop hE hΓ (Nf.typedAt hE hC hp' hΓ) hA₁ty hB hl₂ hT.symm).elim
  | _, _, _, _, .ind (η := η) .., _, _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .ctor (η := η) .., _, _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .marker hp _, hΓ, _, hw, d => by
    have hpty := Nf.typedAt hE hC hp hΓ
    rcases Nf.shape hE hC hw hΓ with ⟨T, _, hT, hTs⟩ | ⟨l', rfl, hT⟩ |
      ⟨A₂, B₂, _, _, rfl, _, _, hT⟩ | ⟨A₂, b₂, B₂, _, _, rfl, hA₂, hB₂, hl₂', _, hT⟩ |
      ⟨p', rfl, hp', hT⟩
    · rcases hTs with ⟨l', rfl⟩ | ⟨l', hl', hTne⟩
      · exact (sort_ne_prop hE hΓ hpty hT).elim
      · exact (hl' (sort_not_prop hE hΓ hpty (Ne.typedAt hE hC hTne hΓ) hT)).elim
    · exact (sort_ne_prop hE hΓ hpty hT).elim
    · exact (sort_ne_prop hE hΓ hpty hT).elim
    · exact (forallE_ne_prop hE hΓ hpty (Nf.typedAt hE hC hA₂ hΓ) hB₂ hl₂' hT).elim
    · have hpeq := TypeEq.defeq_of_sort hE hΓ hT.symm hpty
      rw [Nf.uniq hp hΓ hp' hpeq]
  | _, _, _, _, .conv hv hAA, hΓ, _, hw, d =>
    Nf.uniq hv hΓ (hw.conv hAA.symm) ((TypeEq.ofDefEq hAA).symm.conv d)

end

/-- **Uniqueness of normal forms** over core environments, from the spine injectivity. -/
theorem normCoreUnique_of_spine : NormCoreUnique E :=
  ⟨fun _ _ _ _ hΓ hv hw d => Nf.uniq hE hC hS hv hΓ hw d⟩

end

/-- **NormCoreStatement** from the spine injectivity of neutrals. -/
theorem normCore_of_spine
    (h : ∀ {ζ : Sigs} (E : Env ζ), CoreEnv E → EnvWF E → NeSpine E) : NormCoreStatement :=
  normCore_of_unique fun E hC hE => normCoreUnique_of_spine hE hC.sigs (h E hC hE)

/-- `≡` on a core environment is equality of normal forms, from the spine injectivity. -/
theorem defeq_iff_of_spine {E : Env ζ} (hC : CoreEnv E) (hE : EnvWF E) (hS : NeSpine E)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {A t u : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : A)
    (hu : E[Γ] ⊢ u : A) :
    E[Γ] ⊢ t ≡ u : A ↔ NormResult.nf E Γ A t = NormResult.nf E Γ A u :=
  defeq_iff_of_unique hC hE (normCoreUnique_of_spine hE hC.sigs hS) hΓ ht hu

/-- Non-vacuity of `NeSpine`: in the empty environment and the context `X : Type, x : X`, the
variable `x` is a neutral at the type `X` of sort `Type` (not a proposition), `≡` to itself;
the hypotheses of the field `spine` are met and its conclusion holds there. -/
theorem neSpine_hyps :
    let Γ : Ctx .nil 0 0 2 := (Tele.nil.snoc (.sort Level.one)).snoc (.var 0)
    CtxWF Env.nil Γ ∧ Ne Env.nil Γ (.var 1) (.var 0) ∧
      Defeq Env.nil Γ (.var 0) (.var 0) (.sort Level.one) ∧ Level.one ≠ (.zero : Level 0) ∧
      Defeq Env.nil Γ (.var 1) (.var 1) (.var 0) := by
  intro Γ
  have hΓ₁ : CtxWF Env.nil (Tele.nil.snoc (.sort Level.one) : Ctx .nil 0 0 1) :=
    (Tele.Forall.nil).snoc ⟨_, .sortDF⟩
  have hX : Defeq Env.nil (Tele.nil.snoc (.sort Level.one) : Ctx .nil 0 0 1) (.var 0) (.var 0)
      (.sort Level.one) := hΓ₁.var 0
  have hΓ : CtxWF Env.nil Γ := hΓ₁.snoc ⟨_, hX⟩
  have g0 : Ctx.get (0 : Fin 2) Γ = .sort Level.one := rfl
  have g1 : Ctx.get (1 : Fin 2) Γ = .var 0 := rfl
  have h0 := hΓ.var 0
  have h1 := hΓ.var 1
  have n1 : Ne Env.nil Γ (.var 1) (Ctx.get (1 : Fin 2) Γ) := .var 1
  rw [g0] at h0
  rw [g1] at h1 n1
  exact ⟨hΓ, n1, h0, level_one_ne_zero, h1⟩

end NaturalModel.Norm
