import EraseProof.Core.Route6.Card3L
import Metalean.Typing.InstLevel

/-!
# Substitution along a binderwise conversion of telescopes

`ctor_type_teleTypeEq_of_lookup` gives, for a constructor of the program, the translated
binders `Θ` of its Lean type binderwise convertible (`TeleTypeEq`) to Metalean's parameters
followed by its fields in Lean's order, each binder in the context of the binders before it. To
close these conversions at the recursor's parameters and at inhabitants of the earlier fields, a
substitution well typed for one telescope must be well typed for the other, and each binder's
conversion must survive the substitution of the binders before it.

* `TeleTypeEq.substWF`: a substitution well typed for `Γ ++ Δ` is well typed for `Γ ++ Δ'` when
  `Δ` and `Δ'` convert binderwise (by induction on the telescope; the last variable is converted
  by `TypeEq.substitution` at the substitution's restriction).
* `TeleTypeEq.snoc_subst`: the last binders of two binderwise convertible telescopes, closed
  by a substitution well typed for the earlier binders, convert.

* `TeleTypeEq.prefix`: the conversion at a position holds over the telescope of the binders
  before it, which converts binderwise to the other telescope's.
* `TeleTypeEq.exists_subst`: a substitution for `Γ ++ Δ` from inhabitants of the binders of `Δ`
  or of `Δ'`, binder by binder.
* `typeEq_instLevel`, `TeleTypeEq.instLevel`: stability under the instantiation of universe
  parameters (the constructor's type is stated at its own universe parameters, the recursor at
  any levels).

Counterpart: PCUIC's `substitution_wf_local` and `subst_conv` (`MR P/PCUICSubstitution.v`) along
a context, and `conv_context` (`MR P/PCUICContextConversion.v`).
-/

open Metalean (EnvWF Defeq TypeEq Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ}

/-- **A substitution well typed for one telescope is well typed for a binderwise convertible
one.** -/
theorem TeleTypeEq.substWF {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} {Δ Δ' : Metalean.Ctx ζ ℓ n m}, TeleTypeEq E Γ Δ Δ' →
      ∀ {k : Nat} {Γ₂ : Metalean.Ctx ζ ℓ 0 k} {σ : Metalean.Subst ζ ℓ m k},
        E[Γ₂] ⊢ σ ⊣ Γ ++ Δ → E[Γ₂] ⊢ σ ⊣ Γ ++ Δ' := by
  intro m Δ Δ' h
  induction h with
  | nil => exact fun hσ => hσ
  | @snoc m₀ Δ₀ Δ₀' t t' hΔ ht ih =>
    intro k Γ₂ σ hσ
    have hσ' : E[Γ₂] ⊢ σ ⊣ (Γ ++ Δ₀).snoc t := hσ
    have hw : E[Γ₂] ⊢ Metalean.Subst.wk.comp σ ⊣ Γ ++ Δ₀ := Metalean.SubstEq.wk_comp hσ'
    have hT := TypeEq.substitution hw ht
    have hw' := ih hw
    show E[Γ₂] ⊢ σ ⊣ (Γ ++ Δ₀').snoc t'
    intro v
    cases v using Fin.lastCases with
    | last =>
      have h1 := hσ' (Fin.last _)
      simp only [Metalean.Ctx.get_last, Metalean.Expr.wk_subst] at h1 ⊢
      exact hT.conv h1
    | cast v =>
      have h1 := hw' v
      simpa [Metalean.Expr.wk_subst] using h1

/-- **The last binders of binderwise convertible telescopes convert under a substitution of the
earlier binders.** -/
theorem TeleTypeEq.snoc_subst {ℓ n m k : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {Δ Δ' : Metalean.Ctx ζ ℓ n m} {t t' : Metalean.Expr ζ ℓ m}
    (h : TeleTypeEq E Γ (Δ.snoc t) (Δ'.snoc t')) {Γ₂ : Metalean.Ctx ζ ℓ 0 k}
    {σ : Metalean.Subst ζ ℓ m k} (hσ : E[Γ₂] ⊢ σ ⊣ Γ ++ Δ) :
    E[Γ₂] ⊢ t.subst σ ≡ t'.subst σ typ := by
  cases h with
  | snoc _ ht => exact TypeEq.substitution hσ ht

/-- **The binders before a position, with the conversion at the position**: the entries at
position `p` of two binderwise convertible telescopes convert in `Γ` extended by a telescope `Δp`
whose entries are those of `Δ` before `p`, and `Δp` converts binderwise to the telescope `Δp'` of
the entries of `Δ'` before `p` (`TeleTypeEq.entry` with the prefix telescopes identified). -/
theorem TeleTypeEq.prefix {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} {Δ Δ' : Metalean.Ctx ζ ℓ n m}, TeleTypeEq E Γ Δ Δ' →
      ∀ {p : Nat} (hn : n ≤ p) (hp : p < m),
        ∃ Δp Δp' : Metalean.Ctx ζ ℓ n p, TeleTypeEq E Γ Δp Δp' ∧
          E[Γ ++ Δp] ⊢ Δ.entry hn hp ≡ Δ'.entry hn hp typ ∧
          ∀ (q : Nat) (hq : n ≤ q) (hqp : q < p),
            Δp.entry hq hqp = Δ.entry hq (Nat.lt_trans hqp hp) ∧
              Δp'.entry hq hqp = Δ'.entry hq (Nat.lt_trans hqp hp)
  | _, _, _, .nil, p, hn, hp => absurd hp (by omega)
  | _, _, _, .snoc (m := m₀) (Δ := Δ) (Δ' := Δ') (t := t) (t' := t') hΔ ht, p, hn, hp => by
    by_cases hpm : p = m₀
    · subst hpm
      refine ⟨Δ, Δ', hΔ, by simpa only [Metalean.Ctx.entry_snoc_self] using ht, fun q hq hqp => ?_⟩
      rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hqp, Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hqp]
      exact ⟨rfl, rfl⟩
    · obtain ⟨Δp, Δp', hpp, h, hent⟩ := TeleTypeEq.prefix hΔ hn (by omega : p < m₀)
      refine ⟨Δp, Δp', hpp, ?_, fun q hq hqp => ?_⟩
      · rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega),
          Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]
        exact h
      · rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega),
          Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]
        exact hent q hq hqp

/-- Conversion of types is stable under the instantiation of universe parameters
(`Metalean.Defeq.instLevel`). -/
theorem typeEq_instLevel {ℓ ℓ' n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {t t' : Metalean.Expr ζ ℓ n}
    (ls : Metalean.Param ℓ → Metalean.Level ℓ') (h : E[Γ] ⊢ t ≡ t' typ) :
    E[Γ{ls}] ⊢ t{ls} ≡ t'{ls} typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    obtain ⟨u, h⟩ := h
    exact TypeEq.ofDefEq (u := u{ls}) (h.instLevel ls)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Binderwise conversion of telescopes is stable under the instantiation of universe
parameters.** -/
theorem TeleTypeEq.instLevel {ℓ ℓ' n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (ls : Metalean.Param ℓ → Metalean.Level ℓ') :
    ∀ {m : Nat} {Δ Δ' : Metalean.Ctx ζ ℓ n m}, TeleTypeEq E Γ Δ Δ' →
      TeleTypeEq E (Γ{ls}) (Δ{ls}) (Δ'{ls})
  | _, _, _, .nil => .nil
  | _, _, _, .snoc hΔ ht => by
    refine .snoc (TeleTypeEq.instLevel ls hΔ) ?_
    have := typeEq_instLevel ls ht
    rwa [Metalean.Ctx.instL_append] at this

/-- **A substitution for a telescope from inhabitants binder by binder, on either side of a
binderwise conversion.** Given a substitution `σ₀` well typed for `Γ₀` and, at every position and
for every substitution of the earlier binders that extends `σ₀`, an inhabitant of the binder of
`Δ'` or of the binder of `Δ` at that substitution, there is a substitution well typed for
`Γ₀ ++ Δ` that extends `σ₀` (an inhabitant of the binder of `Δ'` is one of `Δ`'s by
`TypeEq.substitution` along the conversion). The inhabitants need no typing premise on the
substitution: a sort is inhabited at every substitution, and a recursive field of arity zero of an
inductive without indices at every substitution that sends the parameters to given ones. -/
theorem TeleTypeEq.exists_subst {ℓ n k : Nat} {Γ₀ : Metalean.Ctx ζ ℓ 0 n}
    {Γ : Metalean.Ctx ζ ℓ 0 k} {σ₀ : Metalean.Subst ζ ℓ n k} (hσ₀ : E[Γ] ⊢ σ₀ ⊣ Γ₀) :
    ∀ {m : Nat} {Δ Δ' : Metalean.Ctx ζ ℓ n m}, TeleTypeEq E Γ₀ Δ Δ' →
      (∀ {p : Nat} (hn : n ≤ p) (hp : p < m) (σ : Metalean.Subst ζ ℓ p k),
        (∀ v : Fin n, σ (v.castLE hn) = σ₀ v) →
        (∃ x, E[Γ] ⊢ x : (Δ'.entry hn hp).subst σ) ∨
          (∃ x, E[Γ] ⊢ x : (Δ.entry hn hp).subst σ)) →
      ∃ (hm : n ≤ m) (σ : Metalean.Subst ζ ℓ m k),
        E[Γ] ⊢ σ ⊣ Γ₀ ++ Δ ∧ ∀ v : Fin n, σ (v.castLE hm) = σ₀ v
  | _, _, _, .nil, _ => ⟨Nat.le_refl _, σ₀, hσ₀, fun _ => rfl⟩
  | _, _, _, .snoc (m := m₀) (Δ := Δ) (Δ' := Δ') (t := t) (t' := t') hΔ ht, H => by
    obtain ⟨hm, σ, hσ, hσv⟩ := TeleTypeEq.exists_subst hσ₀ hΔ (fun {p} hn hp σ hv => by
      have := H hn (Nat.lt_succ_of_lt hp) σ hv
      rwa [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hp, Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hp]
        at this)
    have hx : ∃ x, E[Γ] ⊢ x : t.subst σ := by
      rcases H hm (Nat.lt_succ_self _) σ hσv with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [Metalean.Ctx.entry_snoc_self] at hx
        exact ⟨x, (TypeEq.substitution hσ ht).symm.conv hx⟩
      · rw [Metalean.Ctx.entry_snoc_self] at hx
        exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hx
    refine ⟨Nat.le_succ_of_le hm, σ.extend x, Metalean.SubstEq.extend hx hσ, fun v => ?_⟩
    have hv : v.castLE (Nat.le_succ_of_le hm) = (v.castLE hm).castSucc := rfl
    rw [hv, Metalean.Subst.extend_castSucc]
    exact hσv v

/-- **`TeleTypeEq.exists_subst` with an invariant on the substitutions of the earlier binders**
(for a telescope that starts with the parameters, the invariant records that they are sent to the
given ones). The choice of an inhabitant may use that the substituted binder of `Δ'` is a
type. -/
theorem TeleTypeEq.exists_subst_inv {ℓ n k : Nat} {Γ₀ : Metalean.Ctx ζ ℓ 0 n}
    {Γ : Metalean.Ctx ζ ℓ 0 k} {σ₀ : Metalean.Subst ζ ℓ n k}
    {Inv : (p : Nat) → Metalean.Subst ζ ℓ p k → Prop} (hσ₀ : E[Γ] ⊢ σ₀ ⊣ Γ₀) (h0 : Inv n σ₀) :
    ∀ {m : Nat} {Δ Δ' : Metalean.Ctx ζ ℓ n m}, TeleTypeEq E Γ₀ Δ Δ' →
      (∀ {p : Nat} (hn : n ≤ p) (hp : p < m) (σ : Metalean.Subst ζ ℓ p k), Inv p σ →
        (∃ u, E[Γ] ⊢ (Δ'.entry hn hp).subst σ : .sort u) →
        ∃ x, ((E[Γ] ⊢ x : (Δ'.entry hn hp).subst σ) ∨ (E[Γ] ⊢ x : (Δ.entry hn hp).subst σ)) ∧
          Inv (p + 1) (σ.extend x)) →
      ∃ σ : Metalean.Subst ζ ℓ m k, E[Γ] ⊢ σ ⊣ Γ₀ ++ Δ ∧ Inv m σ
  | _, _, _, .nil, _ => ⟨σ₀, hσ₀, h0⟩
  | _, _, _, .snoc (m := m₀) (Δ := Δ) (Δ' := Δ') (t := t) (t' := t') hΔ ht, H => by
    obtain ⟨σ, hσ, hinv⟩ := TeleTypeEq.exists_subst_inv hσ₀ h0 hΔ (fun {p} hn hp σ hv hty => by
      have := H hn (Nat.lt_succ_of_lt hp) σ hv
        (by rwa [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hp])
      rwa [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hp, Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hp]
        at this)
    have hm : n ≤ m₀ := Tele.le Δ
    obtain ⟨x, hx, hinv'⟩ := H hm (Nat.lt_succ_self _) σ hinv
      (by rw [Metalean.Ctx.entry_snoc_self]; exact (TypeEq.substitution hσ ht).right)
    rw [Metalean.Ctx.entry_snoc_self, Metalean.Ctx.entry_snoc_self] at hx
    have hx' : E[Γ] ⊢ x : t.subst σ := by
      rcases hx with hx | hx
      · exact (TypeEq.substitution hσ ht).symm.conv hx
      · exact hx
    exact ⟨σ.extend x, Metalean.SubstEq.extend hx' hσ, hinv'⟩

end Middle.Feat.BrecOn
