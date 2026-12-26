import NaturalModel.Norm.Norm1BinUniq

/-!
# The spine injectivity of neutrals (`NeSpine`) as a theorem

Run 1 stated `NeSpine` (spine injectivity of neutrals at non-propositional types) as the open
step of uniqueness. Here it is proved (`neSpine`), in the stronger form `e = e'`.

At a Π-type the binary relation compares neutrals through their applications to a fresh
variable, so the spines are compared in an extended context. `TyBU.spine_ext`: two related weak-head
neutrals at a type whose sort is not `0` have comparable spines after an injective typed
renaming (a composite of weakenings); `Ne.uniqRen` (`Norm1BinUniq.lean`) then gives `e = e'`.
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs} {E : Env ζ}

theorem Ren.wkFrom_injective (m : Nat) : Function.Injective (Ren.wkFrom m : Ren m (m + 1)) := by
  intro v w h
  simp only [Ren.wkFrom, Fin.is_lt, dite_true] at h
  exact Fin.castSucc_injective _ h

/-! ## The spine of related neutrals at a non-propositional type -/

theorem cod_wk_var {n : Nat} (B : Expr ζ 0 (n + 1)) :
    cod B (Ren.wkFrom n) (.var (Fin.last n)) = B := by
  simp only [cod]
  rw [subst_lift_inst]
  have hid : (renS (Ren.wkFrom n) : Subst ζ 0 n (n + 1)).extend (.var (Fin.last n)) =
      Subst.id := by
    funext v
    cases v using Fin.lastCases with
    | last => simp [Subst.id]
    | cast v => simp [Subst.id, renS, Ren.wkFrom]
  rw [hid, Expr.subst_id]

section
variable (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC

/-- Related weak-head neutrals at a type whose sort is not `0` have comparable spines after an
injective typed renaming (the identity at neutral types and sorts, weakenings at Π-types). -/
theorem TyBU.spine_ext {K n : Nat} {Γ : Ctx ζ 0 0 n} {X : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyBU E K (fun l _ {_} Γ A A' => UnivB E l Γ A A') Γ X P) : E[Γ] ⊢ ok →
    ∀ {l : Level 0}, E[Γ] ⊢ X : .sort l → l ≠ .zero → ∀ {e e' : Expr ζ 0 n}, IsNe e →
      IsNe e' → P e e' → ∃ (m : Nat) (Ω : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Ω Γ ρ ∧
        Function.Injective ρ ∧ NeEq E Ω (ren ρ e) (ren ρ e') := by
  induction h with
  | prop hT _ =>
    intro hΓ l hX hl
    exact absurd (sort_uniq hE hΓ hX hT) hl
  | ne _ _ _ _ hP =>
    intro hΓ l _ _ e e' he he' hee
    obtain ⟨_, w, w', g1, g2, g3⟩ := (hP e e').1 hee
    have e1 := WhNf.det hC (.ne he) (.ne g3.isNe.1) .refl g1
    have e2 := WhNf.det hC (.ne he') (.ne g3.isNe.2) .refl g2
    subst e1 e2
    exact ⟨_, _, Ren.id, TRen.id hΓ, fun _ _ h => h, by simpa using g3⟩
  | univ l' hl' _ _ hP =>
    intro hΓ l _ _ e e' he he' hee
    obtain ⟨_, _, w, w', h1, hw, h2, hw', h3⟩ := (hP e e').1 hee
    have e1 := WhNf.det hC (.ne he) hw .refl h1
    have e2 := WhNf.det hC (.ne he') hw' .refl h2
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
    have hxx : PA (Γ.snoc A) (Ren.wkFrom n) (.var (Fin.last n)) (.var (Fin.last n)) :=
      TyBU.reflect hE hC (fun _ _ _ _ _ _ _ d hn => UnivB.reflect hC d hn) (hdom _ _ hw) hok hx
        ⟨_, _, .refl, .refl, .var _⟩
    have happ := ((hP e e').1 hee).2 _ _ _ _ hw hxx
    have hBs : E[Γ.snoc A] ⊢ cod B (Ren.wkFrom n) (.var (Fin.last n)) : .sort l₂ := by
      rw [cod_wk_var]; exact hB
    obtain ⟨m, Ω, ρ, hρ, hinj, hne⟩ := ihB _ _ _ _ hw hxx hok hBs hl
      (.app _ (he.rename _)) (.app _ (he'.rename _)) happ
    have h2 : NeEq E Ω (.app (ren ρ (ren (Ren.wkFrom n) e)) (ren ρ (.var (Fin.last n))))
        (.app (ren ρ (ren (Ren.wkFrom n) e')) (ren ρ (.var (Fin.last n)))) := hne
    cases h2 with
    | app hff _ =>
      rw [ren_ren, ren_ren] at hff
      exact ⟨m, Ω, Ren.comp ρ (Ren.wkFrom n), hρ.comp hw,
        Function.Injective.comp hinj (Ren.wkFrom_injective n), hff⟩

/-- **The spine injectivity of neutrals** (run 1's open step `NeSpine`), in the stronger form:
neutrals `≡` at a type whose sort is not `0` are equal. -/
theorem neSpine : NeSpine E where
  spine Γ e e' T T' X l hΓ he hT hl he' d := by
    left
    obtain ⟨K, P, h1, _, h3⟩ := fundId hE hC hΓ d
    have hTX := Defeq.uniqTy hE hΓ (Ne.typedAt hE hC he hΓ) d.left
    have hX : E[Γ] ⊢ X : .sort l := (TypeEq.defeq_of_sort hE hΓ hTX hT).right
    rw [TyB_eq] at h1
    obtain ⟨m, Ω, ρ, hρ, hinj, hne⟩ :=
      TyBU.spine_ext hE hC h1 hΓ hX hl (Ne.isNe hC he) (Ne.isNe hC he') h3
    exact Ne.uniqRen hE hC he hΓ he' hρ hinj hne

end

/-! ## Weak-head reduction is complete for `≡` at base types -/

section
variable (hE : EnvWF E) (hC : CoreSigs ζ)
include hE hC

/-- At a weak-head neutral type of a level other than `0`, `≡` terms reduce to weak-head
neutrals with comparable spines. -/
theorem neR_of_defeq {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A t t' : Expr ζ 0 n}
    {l : Level 0} (hl : l ≠ .zero) (hAn : IsNe A) (hAt : E[Γ] ⊢ A : .sort l)
    (d : E[Γ] ⊢ t ≡ t' : A) : NeR E Γ t t' := by
  obtain ⟨K, P, h1, _, h3⟩ := fundId hE hC hΓ d
  rw [TyB_eq] at h1
  cases h1 with
  | prop hT _ => exact absurd (sort_uniq hE hΓ hAt hT) hl
  | ne _ _ _ _ hP => exact ((hP t t').1 h3).2
  | univ l' _ _ hT _ =>
    have := WhNf.det hC (.ne hAn) (.sort l') .refl hT
    subst this; cases hAn
  | pi PA PB _ _ hTp _ _ _ _ _ _ =>
    have := WhNf.det hC (.ne hAn) (.forallE _ _) .refl hTp
    subst this; cases hAn

/-- At a sort, `≡` types have weak-head normal forms, which have comparable spines when one of
them is neutral. -/
theorem neCompat_of_defeq {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A A' : Expr ζ 0 n}
    {l : Level 0} (d : E[Γ] ⊢ A ≡ A' : .sort l) : NeCompat E Γ A A' :=
  (VOut.sort_inv hE hC hΓ (fundId hE hC hΓ d)).2.2

end

/-! ## Witnesses -/

/-- `Prop` is a binary reducible type below the bound `1`. -/
theorem tyB_sort0 {E : Env ζ} {n : Nat} (Γ : Ctx ζ 0 0 n) :
    TyB E 1 Γ (.sort .zero) fun A A' => E[Γ] ⊢ A ≡ A' : .sort .zero ∧ UnivB E .zero Γ A A' ∧
      NeCompat E Γ A A' :=
  tyB_sort .zero (by simp [lev])

/-- `Type` is a binary reducible type below the bound `2`. -/
theorem tyB_sort1 {E : Env ζ} {n : Nat} (Γ : Ctx ζ 0 0 n) :
    TyB E 2 Γ (.sort Level.one) fun A A' => E[Γ] ⊢ A ≡ A' : .sort Level.one ∧
      UnivB E Level.one Γ A A' ∧ NeCompat E Γ A A' :=
  tyB_sort Level.one (by simp [lev])

/-- A Π-type between neutral types, `X → Y` in `X : Type, Y : Type`, is binary reducible in
the empty environment (by the fundamental lemma). -/
theorem tyB_pi_ne :
    ∃ K P, TyB Env.nil K (ctxXY : Ctx .nil 0 0 2) (.forallE (.var 0) (.var 1 : Expr .nil 0 2).wk)
      P := by
  have hE : EnvWF (Env.nil : Env .nil) := .nil
  have hC : CoreSigs Sigs.nil := .nil
  have hX : Env.nil[(ctxXY : Ctx .nil 0 0 2)] ⊢ .var 0 : .sort Level.one := by
    have h := ctxXY_ok.var (E := Env.nil) 0
    rwa [ctxXY_get] at h
  have hY : Env.nil[(ctxXY : Ctx .nil 0 0 2).snoc (.var 0)] ⊢ (.var 1 : Expr .nil 0 2).wk :
      .sort Level.one := by
    have h := (ctxXY_ok.var (E := Env.nil) 1).wk (.var 0)
    rwa [ctxXY_get] at h
  have h := fundId hE hC ctxXY_ok (Defeq.forallEDF hX hY hY)
  obtain ⟨_, hU, _⟩ := VOut.sort_inv hE hC ctxXY_ok h
  obtain ⟨P, h1, _⟩ := hU.at_id ctxXY_ok
  exact ⟨_, P, h1⟩

end NaturalModel.Norm
