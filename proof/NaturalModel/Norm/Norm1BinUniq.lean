import NaturalModel.Norm.Norm1BinFund
import NaturalModel.Norm.Norm1Unique

/-!
# Uniqueness of normal forms from the binary relation

The fundamental lemma of the binary relation (`fundId`) reads the spine of a neutral off its
`≡`-class at a base type: two weak-head neutrals `≡` at a weak-head neutral type of a level
other than `0`, or at a sort, have the same head and pairwise `≡` arguments (`spine_ne`,
`spine_sort`), since a neutral is its own weak-head normal form and the relation compares the
spines of weak-head normal forms. The same argument separates weak-head neutrals from sorts and
Π-types (`noConf_isNe_sort`, `noConf_isNe_pi`).

Uniqueness of normal forms is proved along injective typed renamings `ρ : Ω → Γ`
(`Nf.uniqRen`, `Ne.uniqRen`): normal forms of `Γ` whose images are `≡` in `Ω` are equal, by
mutual structural recursion on `Ne` and `Nf` (the recursion of `Norm1Unique.lean`, with the
spine comparison `NeEq` in place of the open step `NeSpine`, and `ρ` lifted under binders). The
renamings are needed for `NeSpine` at Π-types (`Norm1BinSpine.lean`); at the identity renaming
this is `Nf.uniqB`. Hence `NormCoreStatement` holds (`normCoreStatement`), and `≡` on the core is
equality of normal forms (`defeq_iff_coreEnv`).
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs} {E : Env ζ}

/-- Neutral forms are weak-head neutrals. -/
theorem Ne.isNe (hC : CoreSigs ζ) : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {e T : Expr ζ 0 n},
    Ne E Γ e T → IsNe e
  | _, _, _, _, .var v => .var v
  | _, _, _, _, .opaque η ls => .opaque η ls
  | _, _, _, _, .app hf _ => .app _ (Ne.isNe hC hf)
  | _, _, _, _, .recr (η := η) .. => (hC.not_ind η).elim
  | _, _, _, _, .proj (η := η) .. => (hC.not_ind η).elim
  | _, _, _, _, .recrP (η := η) .. => (hC.not_ind η).elim
  | _, _, _, _, .conv h _ => Ne.isNe hC h

/-! ## Renamings under a binder -/

theorem renS_lift {m n : Nat} (ρ : Ren m n) :
    ((renS ρ).lift : Subst ζ 0 (m + 1) (n + 1)) = renS ρ.lift := by
  funext v
  cases v using Fin.lastCases with
  | last => simp [renS]
  | cast v => simp [renS, Expr.wk]

theorem ren_lift {m n : Nat} (ρ : Ren m n) (e : Expr ζ 0 (m + 1)) :
    e.subst (renS ρ).lift = ren ρ.lift e := by
  rw [renS_lift]

theorem TRen.lift {m n : Nat} {Δ : Ctx ζ 0 0 n} {Γ : Ctx ζ 0 0 m} {ρ : Ren m n}
    (h : TRen E Δ Γ ρ) {A : Expr ζ 0 m} (hok : E[Δ.snoc (ren ρ A)] ⊢ ok) :
    TRen E (Δ.snoc (ren ρ A)) (Γ.snoc A) ρ.lift where
  wf := hok
  get v := by
    cases v using Fin.lastCases with
    | last =>
      rw [Ren.lift_last, Ctx.get_last, Ctx.get_last, ← ren_lift]
      simp [ren]
    | cast v =>
      rw [Ren.lift_castSucc, Ctx.get_castSucc, Ctx.get_castSucc, h.get v, ← ren_lift]
      simp [ren]

theorem Ren.lift_injective {m n : Nat} {ρ : Ren m n} (h : Function.Injective ρ) :
    Function.Injective ρ.lift := by
  intro v w hvw
  cases v using Fin.lastCases with
  | last =>
    cases w using Fin.lastCases with
    | last => rfl
    | cast w =>
      rw [Ren.lift_last, Ren.lift_castSucc] at hvw
      exact absurd (congrArg Fin.val hvw) (by simp; omega)
  | cast v =>
    cases w using Fin.lastCases with
    | last =>
      rw [Ren.lift_last, Ren.lift_castSucc] at hvw
      exact absurd (congrArg Fin.val hvw) (by simp; omega)
    | cast w =>
      rw [Ren.lift_castSucc, Ren.lift_castSucc] at hvw
      rw [h (Fin.castSucc_injective _ hvw)]

/-! ## Spines and no-confusion of weak-head neutrals, from the binary relation -/

section
variable (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC

theorem noConf_isNe_sort {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok) {e : Expr ζ 0 n}
    {l u : Level 0} (he : IsNe e) (d : E[Δ] ⊢ e ≡ .sort l : .sort u) : False := by
  obtain ⟨_, _, w, w', h1, hw, h2, hw', h3⟩ := VOut.sort_inv hE hC hΔ (fundId hE hC hΔ d)
  have e1 := WhNf.det hC (.ne he) hw .refl h1
  have e2 := WhNf.det hC (.sort l) hw' .refl h2
  subst e1 e2
  have := (h3 (.inl he)).isNe.2
  cases this

theorem noConf_isNe_pi {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok) {e A : Expr ζ 0 n}
    {B : Expr ζ 0 (n + 1)} {u : Level 0} (he : IsNe e) (d : E[Δ] ⊢ e ≡ .forallE A B : .sort u) :
    False := by
  obtain ⟨_, _, w, w', h1, hw, h2, hw', h3⟩ := VOut.sort_inv hE hC hΔ (fundId hE hC hΔ d)
  have e1 := WhNf.det hC (.ne he) hw .refl h1
  have e2 := WhNf.det hC (.forallE A B) hw' .refl h2
  subst e1 e2
  have := (h3 (.inl he)).isNe.2
  cases this

/-- Weak-head neutrals `≡` at a weak-head neutral type of a level other than `0` have
comparable spines. -/
theorem spine_ne {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A e e' : Expr ζ 0 n}
    {l : Level 0} (hl : l ≠ .zero) (hAn : IsNe A) (hAt : E[Γ] ⊢ A : .sort l) (he : IsNe e)
    (he' : IsNe e') (d : E[Γ] ⊢ e ≡ e' : A) : NeEq E Γ e e' := by
  obtain ⟨K, P, h1, _, h3⟩ := fundId hE hC hΓ d
  rw [TyB_eq] at h1
  cases h1 with
  | prop hT _ => exact absurd (sort_uniq hE hΓ hAt hT) hl
  | ne _ _ _ _ hP =>
    obtain ⟨_, w, w', g1, g2, g3⟩ := (hP e e').1 h3
    have e1 := WhNf.det hC (.ne he) (.ne g3.isNe.1) .refl g1
    have e2 := WhNf.det hC (.ne he') (.ne g3.isNe.2) .refl g2
    subst e1 e2
    exact g3
  | univ l' _ _ hT _ =>
    have := WhNf.det hC (.ne hAn) (.sort l') .refl hT
    subst this; cases hAn
  | pi PA PB _ _ hTp _ _ _ _ _ _ =>
    have := WhNf.det hC (.ne hAn) (.forallE _ _) .refl hTp
    subst this; cases hAn

/-- Weak-head neutrals `≡` at a sort have comparable spines. -/
theorem spine_sort {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e e' : Expr ζ 0 n}
    {l : Level 0} (he : IsNe e) (he' : IsNe e') (d : E[Γ] ⊢ e ≡ e' : .sort l) :
    NeEq E Γ e e' := by
  obtain ⟨_, _, w, w', h1, hw, h2, hw', h3⟩ := VOut.sort_inv hE hC hΓ (fundId hE hC hΓ d)
  have e1 := WhNf.det hC (.ne he) hw .refl h1
  have e2 := WhNf.det hC (.ne he') hw' .refl h2
  subst e1 e2
  exact h3 (.inl he)

end

/-! ## Uniqueness along injective typed renamings -/

/-- The shapes of a neutral. -/
theorem Ne.shape (hC : CoreSigs ζ) : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {e T : Expr ζ 0 n},
    Ne E Γ e T → (∃ v, e = .var v) ∨ (∃ (k : Nat) (η : Head ζ (.const .opaque k))
      (ls : Fin k → Level 0), e = .const η ls) ∨ ∃ f a, e = .app f a
  | _, _, _, _, .var v => .inl ⟨v, rfl⟩
  | _, _, _, _, .opaque η ls => .inr (.inl ⟨_, η, ls, rfl⟩)
  | _, _, _, _, .app _ _ => .inr (.inr ⟨_, _, rfl⟩)
  | _, _, _, _, .recr (η := η) .. => (hC.not_ind η).elim
  | _, _, _, _, .proj (η := η) .. => (hC.not_ind η).elim
  | _, _, _, _, .recrP (η := η) .. => (hC.not_ind η).elim
  | _, _, _, _, .conv h _ => Ne.shape hC h

theorem NeEq.var_inv {n : Nat} {Γ : Ctx ζ 0 0 n} {x y : Var n}
    (h : NeEq E Γ (.var x) (.var y)) : x = y := by
  cases h; rfl

section
variable (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC

mutual

/-- Neutrals whose images under an injective typed renaming have comparable spines are
equal. -/
theorem Ne.uniqRen : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {e T : Expr ζ 0 n}, Ne E Γ e T →
    E[Γ] ⊢ ok → ∀ {e' T' : Expr ζ 0 n}, Ne E Γ e' T' → ∀ {m : Nat} {Ω : Ctx ζ 0 0 m}
    {ρ : Ren n m}, TRen E Ω Γ ρ → Function.Injective ρ →
      NeEq E Ω (ren ρ e) (ren ρ e') → e = e'
  | _, _, _, _, .var v, _, e', _, h', _, _, ρ, _, hinj, h => by
    rcases Ne.shape hC h' with ⟨v', rfl⟩ | ⟨k, η, ls, rfl⟩ | ⟨f, a, rfl⟩
    · simp only [ren, Expr.subst, renS] at h
      rw [hinj (NeEq.var_inv h)]
    · simp only [ren, Expr.subst, renS] at h; cases h
    · simp only [ren, Expr.subst, renS] at h; cases h
  | _, _, _, _, .opaque η ls, _, e', _, h', _, _, ρ, _, hinj, h => by
    rcases Ne.shape hC h' with ⟨v', rfl⟩ | ⟨k, η', ls', rfl⟩ | ⟨f, a, rfl⟩
    · simp only [ren, Expr.subst, renS] at h; cases h
    · simp only [ren, Expr.subst] at h
      cases h
      rfl
    · simp only [ren, Expr.subst] at h; cases h
  | _, Γ, _, _, .app hf ha, hΓ, e', _, h', _, Ω, ρ, hρ, hinj, h => by
    rcases Ne.shape hC h' with ⟨v', rfl⟩ | ⟨k, η', ls', rfl⟩ | ⟨f', a', rfl⟩
    · simp only [ren, Expr.subst, renS] at h; cases h
    · simp only [ren, Expr.subst] at h; cases h
    · have h2 : NeEq E Ω (.app (ren ρ _) (ren ρ _)) (.app (ren ρ f') (ren ρ a')) := h
      cases h2 with
      | app hff haa =>
        obtain ⟨A', B', hf', ha'⟩ := Ne.app_inv h'
        have hfeq := Ne.uniqRen hf hΓ hf' hρ hinj hff
        subst hfeq
        have hfA := Ne.typedAt hE hC hf hΓ
        have haA := Nf.typedAt hE hC ha hΓ
        have hfA' := Ne.typedAt hE hC hf' hΓ
        obtain ⟨hAA', _, -⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hfA hfA')
        have haAρ := hρ.defeq haA
        have hcong := (Defeq.uniqTy hE hρ.wf haa.left haAρ).conv haa
        rw [Nf.uniqRen ha hΓ (ha'.convTE hAA'.symm) hρ hinj hcong]
  | _, _, _, _, .recr (η := η) .., _, _, _, _, _, _, _, _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .proj (η := η) .., _, _, _, _, _, _, _, _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .recrP (η := η) .., _, _, _, _, _, _, _, _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .conv h _, hΓ, _, _, h', _, _, _, hρ, hinj, hn => Ne.uniqRen h hΓ h' hρ hinj hn

/-- Normal forms whose images under an injective typed renaming are `≡` are equal. -/
theorem Nf.uniqRen : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {v A : Expr ζ 0 n}, Nf E Γ v A →
    E[Γ] ⊢ ok → ∀ {w : Expr ζ 0 n}, Nf E Γ w A → ∀ {m : Nat} {Ω : Ctx ζ 0 0 m}
    {ρ : Ren n m}, TRen E Ω Γ ρ → Function.Injective ρ →
      E[Ω] ⊢ ren ρ v ≡ ren ρ w : ren ρ A → v = w
  | _, _, _, _, .neInd (η := η) .., _, _, _, _, _, _, _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .neSort hN, hΓ, _, hw, _, _, ρ, hρ, hinj, d => by
    rcases Nf.shape hE hC hw hΓ with ⟨T, hwN, _, _⟩ | ⟨l', rfl, _⟩ |
      ⟨A₂, B₂, _, _, rfl, _, _, _⟩ | ⟨A₂, b₂, B₂, _, _, rfl, _, _, _, _, hT⟩ |
      ⟨p', rfl, hp', hT⟩
    · exact Ne.uniqRen hN hΓ hwN hρ hinj (spine_sort hE hC hρ.wf
        ((Ne.isNe hC hN).rename ρ) ((Ne.isNe hC hwN).rename ρ) d)
    · exact (noConf_isNe_sort hE hC hρ.wf ((Ne.isNe hC hN).rename ρ) d).elim
    · exact (noConf_isNe_pi hE hC hρ.wf ((Ne.isNe hC hN).rename ρ) d).elim
    · exact (noConf_sort_pi hE hΓ hT.symm).elim
    · exact (sort_ne_prop hE hΓ (Nf.typedAt hE hC hp' hΓ) hT.symm).elim
  | _, _, _, _, .neNe hl hA hN, hΓ, _, hw, _, _, ρ, hρ, hinj, d => by
    rcases Nf.shape hE hC hw hΓ with ⟨T, hwN, _, _⟩ | ⟨l', rfl, hT⟩ |
      ⟨A₂, B₂, _, _, rfl, _, _, hT⟩ | ⟨A₂, b₂, B₂, _, _, rfl, _, _, _, _, hT⟩ |
      ⟨p', rfl, hp', hT⟩
    · exact Ne.uniqRen hN hΓ hwN hρ hinj (spine_ne hE hC hρ.wf hl
        ((Ne.isNe hC hA).rename ρ) (hρ.defeq (Ne.typedAt hE hC hA hΓ))
        ((Ne.isNe hC hN).rename ρ) ((Ne.isNe hC hwN).rename ρ) d)
    · exact (noConf_ne_sort hE hC hΓ hA hT.symm).elim
    · exact (noConf_ne_sort hE hC hΓ hA hT.symm).elim
    · exact (noConf_ne_pi hE hC hΓ hA hT.symm).elim
    · exact (hl (sort_not_prop hE hΓ (Nf.typedAt hE hC hp' hΓ) (Ne.typedAt hE hC hA hΓ)
        hT.symm)).elim
  | _, _, _, _, .sort l, hΓ, _, hw, _, _, ρ, hρ, hinj, d => by
    rcases Nf.shape hE hC hw hΓ with ⟨T, hwN, _, _⟩ | ⟨l', rfl, _⟩ |
      ⟨A₂, B₂, _, _, rfl, _, _, _⟩ | ⟨A₂, b₂, B₂, _, _, rfl, _, _, _, _, hT⟩ |
      ⟨p', rfl, hp', hT⟩
    · exact (noConf_isNe_sort hE hC hρ.wf ((Ne.isNe hC hwN).rename ρ) d.symm).elim
    · rw [TypeEq.sort_inj hE hρ.wf (.ofDefEq d)]
    · exact (noConf_sort_pi hE hρ.wf (.ofDefEq d)).elim
    · exact (noConf_sort_pi hE hΓ hT.symm).elim
    · exact (sort_ne_prop hE hΓ (Nf.typedAt hE hC hp' hΓ) hT.symm).elim
  | _, _, _, _, .pi (A := A₁) (B := B₁) (l₁ := l₁) (l₂ := l₂) hA₁ hB₁, hΓ, _, hw, _, Ω, ρ, hρ,
      hinj, d => by
    rcases Nf.shape hE hC hw hΓ with ⟨T, hwN, _, _⟩ | ⟨l', rfl, _⟩ |
      ⟨A₂, B₂, _, _, rfl, hA₂, hB₂, _⟩ | ⟨A₂, b₂, B₂, _, _, rfl, _, _, _, _, hT⟩ |
      ⟨p', rfl, hp', hT⟩
    · exact (noConf_isNe_pi hE hC hρ.wf ((Ne.isNe hC hwN).rename ρ) d.symm).elim
    · exact (noConf_sort_pi hE hρ.wf (.ofDefEq d.symm)).elim
    · have d' : E[Ω] ⊢ .forallE (ren ρ A₁) (ren ρ.lift B₁) ≡
          .forallE (ren ρ A₂) (ren ρ.lift B₂) : .sort (.imax l₁ l₂) := by
        rw [← ren_lift, ← ren_lift]; exact d
      obtain ⟨hAi, hBi, -⟩ := TypeEq.forallE_inj hE hρ.wf (.ofDefEq d')
      have hA₁ty := Nf.typedAt hE hC hA₁ hΓ
      have hA₂ty := Nf.typedAt hE hC hA₂ hΓ
      have hAeq := TypeEq.defeq_of_sort hE hρ.wf hAi (hρ.defeq hA₁ty)
      have hs₁ := sort_uniq hE hρ.wf hAeq.right (hρ.defeq hA₂ty)
      subst hs₁
      have hAA := Nf.uniqRen hA₁ hΓ hA₂ hρ hinj hAeq
      subst hAA
      have hok : E[_] ⊢ ok := hΓ.snoc ⟨_, hA₁ty⟩
      have hokΩ : E[Ω.snoc (ren ρ A₁)] ⊢ ok := hρ.wf.snoc ⟨_, hρ.defeq hA₁ty⟩
      have hρl := hρ.lift hokΩ
      have hB₁ty := Nf.typedAt hE hC hB₁ hok
      have hB₂ty := Nf.typedAt hE hC hB₂ hok
      have hBeq := TypeEq.defeq_of_sort hE hokΩ hBi (hρl.defeq hB₁ty)
      have hs₂ := sort_uniq hE hokΩ hBeq.right (hρl.defeq hB₂ty)
      subst hs₂
      rw [Nf.uniqRen hB₁ hok hB₂ hρl (Ren.lift_injective hinj) hBeq]
    · exact (noConf_sort_pi hE hΓ hT.symm).elim
    · exact (sort_ne_prop hE hΓ (Nf.typedAt hE hC hp' hΓ) hT.symm).elim
  | _, _, _, _, .lam (A := A₁) (b := b) (B := B) hA₁ hB hl₂ hb, hΓ, _, hw, _, Ω, ρ, hρ, hinj,
      d => by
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
      have hAA := Nf.uniqRen hA₁ hΓ hA₂' hρ hinj (hρ.defeq hAeq)
      subst hAA
      have hok : E[_] ⊢ ok := hΓ.snoc ⟨_, hA₁ty⟩
      have hokΩ : E[Ω.snoc (ren ρ A₁)] ⊢ ok := hρ.wf.snoc ⟨_, hρ.defeq hA₁ty⟩
      have hρl := hρ.lift hokΩ
      have hb₂' := hb₂.convTE hBi
      have d' : E[Ω] ⊢ .lam (ren ρ A₁) (ren ρ.lift b) ≡ .lam (ren ρ A₁) (ren ρ.lift b₂) :
          .forallE (ren ρ A₁) (ren ρ.lift B) := by
        rw [← ren_lift, ← ren_lift, ← ren_lift]; exact d
      have hbody := lam_body hρ.wf (hρ.defeq hA₁ty) (hρl.defeq hB)
        (hρl.defeq (Nf.typedAt hE hC hb hok)) (hρl.defeq (Nf.typedAt hE hC hb₂' hok)) d'
      rw [Nf.uniqRen hb hok hb₂' hρl (Ren.lift_injective hinj) hbody]
    · exact (forallE_ne_prop hE hΓ (Nf.typedAt hE hC hp' hΓ) hA₁ty hB hl₂ hT.symm).elim
  | _, _, _, _, .ind (η := η) .., _, _, _, _, _, _, _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .ctor (η := η) .., _, _, _, _, _, _, _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .marker hp _, hΓ, _, hw, _, _, _, hρ, hinj, _ => by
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
      rw [Nf.uniqRen hp hΓ hp' hρ hinj (hρ.defeq hpeq)]
  | _, _, _, _, .conv hv hAA, hΓ, _, hw, _, _, _, hρ, hinj, d =>
    Nf.uniqRen hv hΓ (hw.conv hAA.symm) hρ hinj ((hρ.typeEq (.ofDefEq hAA)).symm.conv d)

end

/-- **Uniqueness of normal forms**: normal forms `≡` at a type are equal. -/
theorem Nf.uniqB {n : Nat} {Γ : Ctx ζ 0 0 n} {v A : Expr ζ 0 n} (hv : Nf E Γ v A)
    (hΓ : E[Γ] ⊢ ok) {w : Expr ζ 0 n} (hw : Nf E Γ w A) (d : E[Γ] ⊢ v ≡ w : A) : v = w :=
  Nf.uniqRen hE hC hv hΓ hw (TRen.id hΓ) (fun _ _ h => h) (by simpa using d)

/-- **Uniqueness of normal forms** over core environments, without hypotheses. -/
theorem normCoreUnique : NormCoreUnique E :=
  ⟨fun _ _ _ _ hΓ hv hw d => Nf.uniqB hE hC hv hΓ hw d⟩

end

/-- **NormCoreStatement**: normalization (existence and uniqueness of normal forms) over every
well-formed environment of definitions and opaque constants. -/
theorem normCoreStatement : NormCoreStatement :=
  normCore_of_unique fun _ hC hE => normCoreUnique hE hC.sigs

/-- `≡` on a well-formed core environment is equality of normal forms. -/
theorem defeq_iff_coreEnv {E : Env ζ} (hC : CoreEnv E) (hE : EnvWF E) {n : Nat}
    {Γ : Ctx ζ 0 0 n} {A t u : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : A)
    (hu : E[Γ] ⊢ u : A) :
    E[Γ] ⊢ t ≡ u : A ↔ NormResult.nf E Γ A t = NormResult.nf E Γ A u :=
  defeq_iff_of_unique hC hE (normCoreUnique hE hC.sigs) hΓ ht hu

end NaturalModel.Norm
