import EraseProof.Core.Route6.Card5C
import EraseProof.Core.Route6.Card5P
import EraseProof.Core.Route6.Card5R

/-!
# The conversion of a closed field's entry in the left prefix (A24)

`ctorTeleSorts_of_closed` (`Route6/Card5K.lean`) asks, at the closed field, the conversion of
`Θ`'s entry to `A₀.wkClosed` in a prefix with the left telescope's entries. `closed_field_conv`
gives it from what `trM_peelForalls_entryC` supplies at a constructor of the program: the entry is
a translation of the field's closed Lean type `A` in a context with `Θ`'s entries before it,
`Θ` is well-formed (`pi_tele_ok`), and `A` has a typed closed translation `A₀`. The steps: the
context is `Θ`'s prefix (`ok_entry_typ`, `Ctx.eq_of_entry`), where the entry is a type and
converts to `A₀.wkClosed` (`trM_typeEq_closed`); `TeleTypeEq.prefix` and `TeleTypeEq.transport`
move the conversion to the left prefix (`typeEq_transport`).
-/

open Lean Erasure EraseProof Metalean

namespace Middle.Feat.BrecOn

variable {ζ : Sigs} {E : Metalean.Env ζ}

/-- **`TeleTypeEq.transport` for equal types.** -/
theorem typeEq_transport {ℓ n m : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {Δ Θ : Metalean.Ctx ζ ℓ n m} (h : TeleTypeEq E Γ Δ Θ) (hΓ : E[Γ] ⊢ ok) (hΓΔ : E[Γ ++ Δ] ⊢ ok)
    {a b : Metalean.Expr ζ ℓ m} (hab : E[Γ ++ Θ] ⊢ a ≡ b typ) : E[Γ ++ Δ] ⊢ a ≡ b typ := by
  induction hab using Relation.TransGen.trans_induction_on with
  | single hs =>
    obtain ⟨u, hd⟩ := hs
    exact TypeEq.ofDefEq (u := u) (TeleTypeEq.transport h hΓ hΓΔ hd)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The conversion of a closed field's entry to its closed translation, in the left prefix.** -/
theorem closed_field_conv (hE : EnvWF E) {B : Binds ζ} {lps : List Name}
    (hord : ∀ c {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {m : Nat} {L Θ : Metalean.Ctx ζ lps.length 0 m}
    (hΘ : TeleTypeEq E .nil L Θ) (hLok : E[L] ⊢ ok) (hΘok : E[Θ] ⊢ ok)
    {p : Nat} (hp : p < m) {Γ' : Metalean.Ctx ζ lps.length 0 p}
    (hag : ∀ (r : Nat) (h0 : 0 ≤ r) (hr : r < p), Γ'.entry h0 hr = Θ.entry h0 (Nat.lt_trans hr hp))
    {Δ'' : MLCtx ζ lps.length p} {A : Lean.Expr}
    (hA : TrM E B lps Γ' Δ'' A (Θ.entry (Nat.zero_le _) hp))
    {A₀ : Metalean.Expr ζ lps.length 0} (hA₀ : TrM E B lps .nil List.nil A A₀)
    {u₀ : Metalean.Level lps.length} (hA₀u : E[.nil] ⊢ A₀ : .sort u₀) :
    ∃ Δp₀ : Metalean.Ctx ζ lps.length 0 p,
      (∀ (r : Nat) (h0 : 0 ≤ r) (hr : r < p), Δp₀.entry h0 hr = L.entry h0 (Nat.lt_trans hr hp)) ∧
      E[(.nil : Metalean.Ctx ζ lps.length 0 0) ++ Δp₀] ⊢ Θ.entry (Nat.zero_le _) hp ≡
        A₀.wkClosed typ := by
  obtain ⟨Θp, hagΘ, hokΘp, ⟨u, hu⟩⟩ := ok_entry_typ Θ hΘok p (Nat.zero_le _) hp
  obtain rfl : Γ' = Θp := Ctx.eq_of_entry Γ' Θp fun r h0 hr => by rw [hag, hagΘ]
  have hconvΘ := trM_typeEq_closed hE hord hokΘp hA hu hA₀ hA₀u
  obtain ⟨Δp, Δp', hpp, -, hent⟩ := TeleTypeEq.prefix hΘ (Nat.zero_le _) hp
  obtain rfl : Δp' = Γ' := Ctx.eq_of_entry Δp' Γ' fun r h0 hr => by
    rw [(hent r h0 hr).2, hagΘ]
  obtain ⟨Lp, hagL, hokLp, -⟩ := ok_entry_typ L hLok p (Nat.zero_le _) hp
  obtain rfl : Δp = Lp := Ctx.eq_of_entry Δp Lp fun r h0 hr => by
    rw [(hent r h0 hr).1, hagL]
  refine ⟨Δp, hagL, ?_⟩
  refine typeEq_transport hpp .nil (by rw [Tele.nil_append]; exact hokLp) ?_
  rw [Tele.nil_append]
  exact hconvΘ

end Middle.Feat.BrecOn
