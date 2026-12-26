import EraseProof.Core.Route6.Card3L
import EraseProof.Bridge.Cong

/-!
# One entry of a telescope replaced, `TeleTypeEq` kept (A24)

`CtorTeleSorts` (`Card4G.lean`) quantifies the telescope `Θ` existentially: any telescope whose
entries are equal types to those of the constructor's (`TeleTypeEq`). Its fourth disjunct asks a
field's entry of `Θ` to be the weakening of a closed inhabited type. The Lean side can put such a
type there when it is an equal type to the entry it replaces: `TeleTypeEq` compares each entry in
the left telescope's prefix only, so replacing one entry of the right telescope does not touch the
others.

* `Ctx.setE`: the telescope with its entry at position `p` replaced by `X`.
* `Ctx.entry_setE_self`, `Ctx.entry_setE_of_ne`: its entries.
* `Ctx.eq_of_entry`: telescopes with the same entries are equal (so the prefix of the left
  telescope that `TeleTypeEq.prefix` gives is the one `TeleTypeEq.setE` asks about).
* `TeleTypeEq.setE`, `TeleTypeEq.setE_of_prefix`: `TeleTypeEq` kept when the new entry is an
  equal type to the old one, in the left telescope's prefix.
* `TeleTypeEq.ctxConv`, `TeleTypeEq.transport`: the appended contexts convert, so a judgment in
  `Γ ++ Θ` holds in `Γ ++ Δ` (the right telescope's entries are judged in its own prefix by the
  translation; `TeleTypeEq.setE` asks the conversion in the left prefix).
-/

open Metalean (EnvWF Defeq TypeEq Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ}

/-- The telescope `Δ` with its entry at position `p` replaced by `X` (unchanged when `p` is not a
position of `Δ`). -/
def Ctx.setE {ℓ b p : Nat} (X : Metalean.Expr ζ ℓ p) :
    {m : Nat} → Metalean.Ctx ζ ℓ b m → Metalean.Ctx ζ ℓ b m
  | _, .nil => .nil
  | _, .snoc (b := c) Δ t => if h : p = c then .snoc Δ (h ▸ X) else .snoc (Ctx.setE X Δ) t

theorem Ctx.entry_setE_self {ℓ b p : Nat} (X : Metalean.Expr ζ ℓ p) :
    ∀ {m : Nat} (Δ : Metalean.Ctx ζ ℓ b m) (hb : b ≤ p) (hp : p < m),
      (Ctx.setE X Δ).entry hb hp = X
  | _, .nil, _, hp => absurd hp (by omega)
  | _, .snoc (b := c) Δ t, hb, hp => by
    by_cases h : p = c
    · subst h
      simp only [Ctx.setE, dite_true, Metalean.Ctx.entry_snoc_self]
    · have hlt : p < c := by omega
      simp only [Ctx.setE, h, dite_false]
      rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hlt]
      exact Ctx.entry_setE_self X Δ hb hlt

theorem Ctx.entry_setE_of_ne {ℓ b p q : Nat} (X : Metalean.Expr ζ ℓ p) (hpq : q ≠ p) :
    ∀ {m : Nat} (Δ : Metalean.Ctx ζ ℓ b m) (hb : b ≤ q) (hq : q < m),
      (Ctx.setE X Δ).entry hb hq = Δ.entry hb hq
  | _, .nil, _, hq => absurd hq (by omega)
  | _, .snoc (b := c) Δ t, hb, hq => by
    by_cases h : p = c
    · subst h
      have hlt : q < p := by omega
      simp only [Ctx.setE, dite_true]
      rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hlt, Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hlt]
    · simp only [Ctx.setE, h, dite_false]
      by_cases hqc : q = c
      · subst hqc
        rw [Metalean.Ctx.entry_snoc_self, Metalean.Ctx.entry_snoc_self]
      · have hlt : q < c := by omega
        rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hlt, Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hlt]
        exact Ctx.entry_setE_of_ne X hpq Δ hb hlt

/-- **Telescopes with the same entries are equal.** -/
theorem Ctx.eq_of_entry {ℓ b m : Nat} (Δ₁ Δ₂ : Metalean.Ctx ζ ℓ b m)
    (h : ∀ (q : Nat) (hb : b ≤ q) (hq : q < m), Δ₁.entry hb hq = Δ₂.entry hb hq) : Δ₁ = Δ₂ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = b + k := ⟨m - b, by have := Δ₁.le; omega⟩
  exact Metalean.Ctx.ext Δ₁ Δ₂ h

/-- **`TeleTypeEq` with one entry of the right telescope replaced**: if, in every prefix `Δp`
with the left telescope's entries before `p`, the new entry `X` is an equal type to every type
that is the left entry at `p` and an equal type to the old entry, then the replaced telescope is
still in `TeleTypeEq` with the left one. -/
theorem TeleTypeEq.setE {ℓ n p : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} (X : Metalean.Expr ζ ℓ p) :
    ∀ {m : Nat} {Δ Θ : Metalean.Ctx ζ ℓ n m}, TeleTypeEq E Γ Δ Θ →
      (∀ (Δp : Metalean.Ctx ζ ℓ n p) (t t' : Metalean.Expr ζ ℓ p) (hn : n ≤ p) (hp : p < m),
        (∀ (q : Nat) (hq : n ≤ q) (hqp : q < p),
          Δp.entry hq hqp = Δ.entry hq (Nat.lt_trans hqp hp)) →
        Δ.entry hn hp = t → Θ.entry hn hp = t' → E[Γ ++ Δp] ⊢ t ≡ t' typ →
          E[Γ ++ Δp] ⊢ t ≡ X typ) →
      TeleTypeEq E Γ Δ (Ctx.setE X Θ)
  | _, _, _, .nil, _ => .nil
  | _, _, _, .snoc (m := m₀) (Δ := Δ) (Δ' := Θ) (t := t) (t' := t') hΔ ht, hR => by
    by_cases h : p = m₀
    · subst h
      simp only [Ctx.setE, dite_true]
      refine .snoc hΔ (hR Δ t t' Δ.le (by omega) (fun q hq hqp => ?_) (by simp) (by simp) ht)
      rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hqp]
    · simp only [Ctx.setE, h, dite_false]
      refine .snoc (TeleTypeEq.setE X hΔ fun Δp u u' hn hp hag hd he hu => ?_) ht
      refine hR Δp u u' hn (by omega) (fun q hq hqp => ?_)
        (by rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]; exact hd)
        (by rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]; exact he) hu
      rw [hag q hq hqp, Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]

/-- **`TeleTypeEq.setE` from the conversion in one prefix**: the old entry at `p` is an equal type
to `X` in `Γ ++ Δp₀`, for a telescope `Δp₀` with the left telescope's entries before `p` (as
`TeleTypeEq.prefix` gives one). -/
theorem TeleTypeEq.setE_of_prefix {ℓ n m p : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {Δ Θ : Metalean.Ctx ζ ℓ n m} (h : TeleTypeEq E Γ Δ Θ) (hn : n ≤ p) (hp : p < m)
    (X : Metalean.Expr ζ ℓ p) (Δp₀ : Metalean.Ctx ζ ℓ n p)
    (hag₀ : ∀ (q : Nat) (hq : n ≤ q) (hqp : q < p),
      Δp₀.entry hq hqp = Δ.entry hq (Nat.lt_trans hqp hp))
    (hX : E[Γ ++ Δp₀] ⊢ Θ.entry hn hp ≡ X typ) : TeleTypeEq E Γ Δ (Ctx.setE X Θ) :=
  h.setE X fun Δp t t' _ _ hag _ he hu => by
    have hΔp : Δp = Δp₀ := Ctx.eq_of_entry Δp Δp₀ fun q hq hqp => by
      rw [hag q hq hqp, hag₀ q hq hqp]
    subst hΔp he
    exact hu.trans hX

/-- **`TeleTypeEq` gives context conversion** of the appended contexts. -/
theorem TeleTypeEq.ctxConv {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} {Δ Θ : Metalean.Ctx ζ ℓ n m}, TeleTypeEq E Γ Δ Θ → E[Γ] ⊢ ok →
      EraseProof.CtxConv E (Γ ++ Δ) (Γ ++ Θ)
  | _, _, _, .nil, hΓ => EraseProof.DCong.CtxConv.refl hΓ
  | _, _, _, .snoc hΔ ht, hΓ => EraseProof.DCong.CtxConv.snoc (hΔ.ctxConv hΓ) ht

/-- **A judgment in `Γ ++ Θ` holds in `Γ ++ Δ`** when `TeleTypeEq E Γ Δ Θ` and `Γ ++ Δ` is
well-formed. -/
theorem TeleTypeEq.transport {ℓ n m : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {Δ Θ : Metalean.Ctx ζ ℓ n m} (h : TeleTypeEq E Γ Δ Θ) (hΓ : E[Γ] ⊢ ok) (hΓΔ : E[Γ ++ Δ] ⊢ ok)
    {a b T : Metalean.Expr ζ ℓ m} (hab : E[Γ ++ Θ] ⊢ a ≡ b : T) : E[Γ ++ Δ] ⊢ a ≡ b : T :=
  EraseProof.DCong.CtxConv.transport hΓΔ (h.ctxConv hΓ) hab

end Middle.Feat.BrecOn
