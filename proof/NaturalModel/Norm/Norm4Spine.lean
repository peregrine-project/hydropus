import NaturalModel.Norm.Norm4Faith
import NaturalModel.Norm.Norm1BinSpine

/-!
# The spines of related neutrals in the relation

`TyBU.spine_ext` for the binary relation with inductive types (`TyB2`): two
related weak-head neutrals at a type whose sort is not `0` have related spines (`NeEqX`) after
an injective typed renaming, a composite of weakenings (`TyB2.spine_ext`). At a Π-type the
relation compares the neutrals through their applications to a fresh variable, which is related
to itself by the fundamental lemma (`fundId2`, from the open recursor steps `IndRecrValid`)
and the determinacy of the relation (`TyB2.det`). Structure types are excluded (their relation is
η); every other case of the relation compares spines.

Consequences: neutral terms whose application spines are headed by different constants, or by a
constant and a variable, are not convertible at a type whose sort is not `0`, at any type
(`neutral_const_apart`). This is the constant-head step of the `false` direction at closed levels
(`Norm4ConstInj.lean`), and, with a strengthening of `≡`, the injectivity of neutrals at
function types (`Norm4Strengthen.lean`).
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs} {E : Env ζ}

/-! ## The constant at the head of an application spine -/

/-- The constant heading an application spine, with its levels; `none` for any other head. -/
def spineConst {ℓ : Nat} :
    {n : Nat} → Expr ζ ℓ n → Option (Σ (k : ConstKind) (nl : Nat), Head ζ (.const k nl) × (Fin nl → Level ℓ))
  | _, .app f _ => spineConst f
  | _, .const (kind := k) (nlevels := nl) η ls => some ⟨k, nl, η, ls⟩
  | _, _ => none

theorem spineConst_ren {m n : Nat} (ρ : Ren m n) : ∀ (e : Expr ζ 0 m),
    spineConst (ren ρ e) = spineConst e
  | .app f a => by
    show spineConst (Expr.app (ren ρ f) (ren ρ a)) = _
    simp only [spineConst]
    exact spineConst_ren ρ f
  | .var _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lam _ _ => rfl
  | .forallE _ _ => rfl
  | .letE _ _ _ => rfl
  | .ind _ _ _ _ _ => rfl
  | .ctor _ _ _ _ _ _ _ => rfl
  | .recr _ _ _ _ _ _ _ _ _ => rfl
  | .quot _ _ _ _ => rfl
  | .quotMk _ _ _ _ _ => rfl
  | .quotLift _ _ _ _ _ _ _ _ _ => rfl
  | .quotInd _ _ _ _ _ _ _ => rfl

/-- Related neutral spines have one head constant (or none). -/
theorem NeEqX.spineConst_eq {n : Nat} {Γ : Ctx ζ 0 0 n} {x y : Expr ζ 0 n}
    (h : NeEqX E Γ x y) : spineConst x = spineConst y := by
  induction h with
  | var => rfl
  | «opaque» => rfl
  | app _ _ ih => exact ih
  | recr => rfl
  | recrP => rfl
  | recrE => rfl

/-! ## Spines -/

section
variable (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRecrValid E)
  (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
include hE hN hR hns

/-- **Related weak-head neutrals at a type whose sort is not `0` have related spines** after an
injective typed renaming (the identity at neutral types, sorts and inductive types, weakenings
at Π-types), over an environment without structures. -/
theorem TyB2.spine_ext {K n : Nat} {Γ : Ctx ζ 0 0 n} {X : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyB2U E K (fun l _ {_} Γ A A' => UnivB2 E l Γ A A') Γ X P) : E[Γ] ⊢ ok →
    ∀ {l : Level 0}, E[Γ] ⊢ X : .sort l → l ≠ .zero → ∀ {e e' : Expr ζ 0 n}, IsNeX E e →
      IsNeX E e' → P e e' → ∃ (m : Nat) (Ω : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Ω Γ ρ ∧
        Function.Injective ρ ∧ NeEqX E Ω (ren ρ e) (ren ρ e') := by
  induction h with
  | prop hT _ =>
    intro hΓ l hX hl
    exact absurd (sort_uniq hE hΓ hX hT) hl
  | ne _ _ _ _ hP =>
    intro hΓ l _ _ e e' he he' hee
    obtain ⟨w, w', g1, g2, g3⟩ := ((hP e e').1 hee).2
    have e1 := WhNfX.det (.ne he) (.ne g3.isNe.1) .refl g1
    have e2 := WhNfX.det (.ne he') (.ne g3.isNe.2) .refl g2
    subst e1 e2
    exact ⟨_, _, Ren.id, TRen.id hΓ, fun _ _ h => h, by simpa using g3⟩
  | univ l' hl' _ _ hP =>
    intro hΓ l _ _ e e' he he' hee
    obtain ⟨w, w', h1, hw, h2, hw', h3⟩ := ((hP e e').1 hee).2.2
    have e1 := WhNfX.det (.ne he) hw .refl h1
    have e2 := WhNfX.det (.ne he') hw' .refl h2
    subst e1 e2
    exact ⟨_, _, Ren.id, TRen.id hΓ, fun _ _ h => h, by simpa using h3 (.inl he)⟩
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB hdom hcod hresp hP _ ihB =>
    intro hΓ l _ _ e e' he he' hee
    have hok : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨_, hA⟩
    have hw := TRen.wk (E := E) hok
    have hx : E[Γ.snoc A] ⊢ .var (Fin.last n) : ren (Ren.wkFrom n) A := by
      rw [ren_wkFrom]
      have := hok.var (Fin.last n)
      rwa [Ctx.get_last] at this
    have hxx : PA (Γ.snoc A) (Ren.wkFrom n) (.var (Fin.last n)) (.var (Fin.last n)) := by
      obtain ⟨K', Q, hQ, -, hq⟩ := fundId2 hE hN (indRulesValid_of_recr hE hN hR) hok hx
      have hd : TyB2 E K (Γ.snoc A) (ren (Ren.wkFrom n) A) (PA (Γ.snoc A) (Ren.wkFrom n)) := by
        rw [TyB2_eq]; exact hdom _ _ hw
      exact (TyB2.det hE hQ hd hok _ _).1 hq
    have happ := ((hP e e').1 hee).2 _ _ _ _ hw hxx
    have hBs : E[Γ.snoc A] ⊢ cod B (Ren.wkFrom n) (.var (Fin.last n)) : .sort l₂ := by
      rw [cod_wk_var]; exact hB
    obtain ⟨m, Ω, ρ, hρ, hinj, hne⟩ := ihB _ _ _ _ hw hxx hok hBs hl
      (.app _ (he.rename _)) (.app _ (he'.rename _)) happ
    have h2 : NeEqX E Ω (.app (ren ρ (ren (Ren.wkFrom n) e)) (ren ρ (.var (Fin.last n))))
        (.app (ren ρ (ren (Ren.wkFrom n) e')) (ren ρ (.var (Fin.last n)))) := hne
    cases h2 with
    | app hff _ =>
      rw [ren_ren, ren_ren] at hff
      exact ⟨m, Ω, Ren.comp ρ (Ren.wkFrom n), hρ.comp hw,
        Function.Injective.comp hinj (Ren.wkFrom_injective n), hff⟩
  | ind PF _ _ _ hT _ _ hP _ =>
    intro hΓ l _ _ e e' he he' hee
    cases ((hP e e').1 hee).2 with
    | ctor h1 _ _ _ _ _ =>
      have := WhNfX.det (.ne he) (.ctor _ _ _ _ _ _ _) .refl h1
      subst this
      cases he
    | ne hne =>
      obtain ⟨w, w', g1, g2, g3⟩ := hne
      have e1 := WhNfX.det (.ne he) (.ne g3.isNe.1) .refl g1
      have e2 := WhNfX.det (.ne he') (.ne g3.isNe.2) .refl g2
      subst e1 e2
      exact ⟨_, _, Ren.id, TRen.id hΓ, fun _ _ h => h, by simpa using g3⟩
  | struct hst =>
    exact (hns _ _ _ hst).elim

/-- **Neutral terms with different head constants are not convertible** at a type whose sort is
not `0`, over an environment without structures, from the open recursor steps
(`IndRecrValid`): their spines would be related after a renaming, and related spines have one
head constant. -/
theorem neutral_const_apart {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {x y A : Expr ζ 0 n}
    {l : Level 0} (hx : IsNeX E x) (hy : IsNeX E y) (hc : spineConst x ≠ spineConst y)
    (hA : E[Γ] ⊢ A : .sort l) (hl : l ≠ .zero) (h : E[Γ] ⊢ x ≡ y : A) : False := by
  obtain ⟨K, P, h1, _, h3⟩ := fundId2 hE hN (indRulesValid_of_recr hE hN hR) hΓ h
  rw [TyB2_eq] at h1
  obtain ⟨m, Ω, ρ, -, -, hne⟩ := TyB2.spine_ext hE hN hR hns h1 hΓ hA hl hx hy h3
  have := hne.spineConst_eq
  rw [spineConst_ren, spineConst_ren] at this
  exact hc this

end

end NaturalModel.Norm
