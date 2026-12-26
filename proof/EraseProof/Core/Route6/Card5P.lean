import EraseProof.Core.Route6.Card4H
import EraseProof.Core.Route6.A13

/-!
# `trM_peelForalls_entry` with the context of the entry (A24)

`trM_peelForalls_entry` (`Card4H.lean`) gives each binder's translation in some context `Γ'`.
`trM_peelForalls_entryC` adds which: `Γ'` has the entries of `Γ ++ Θ` before the binder. With it,
the conversion of a closed field's translation to its closed translation (`trM_typeEq_closed`)
is a judgment in `Θ`'s prefix, which `TeleTypeEq.transport` moves to the left telescope's prefix
for `ctorTeleSorts_of_closed`.
-/

open Metalean

namespace Middle.Feat.BrecOn

variable {ζ : Sigs} {E : Env ζ}

/-- **`trM_peelForalls_entry` with the context of each entry**: the entries of `Γ'` are those of
`Γ ++ Θ` before the binder. -/
theorem trM_peelForalls_entryC {B : EraseProof.Binds ζ} {lps : List Lean.Name} :
    ∀ (k : Nat) {n : Nat} {Γ : Ctx ζ lps.length 0 n}
      {Δ : EraseProof.MLCtx ζ lps.length n} {e body : Lean.Expr} {T : Expr ζ lps.length n}
      {q : Nat},
      EraseProof.peelForalls k e = some body → EraseProof.TrM E B lps Γ Δ e T → LastVars Δ q →
      ∃ (m : Nat) (Θ : Ctx ζ lps.length n m) (C : Expr ζ lps.length m)
        (Δ' : EraseProof.MLCtx ζ lps.length m),
        m = n + k ∧ T = Ctx.pi C Θ ∧ EraseProof.TrM E B lps (Γ ++ Θ) Δ' body C ∧
        ∀ (j : Nat) (x : Lean.Name) (A b : Lean.Expr) (bi : Lean.BinderInfo),
          EraseProof.peelForalls j e = some (.forallE x A b bi) →
          ∀ (p : Nat) (_ : p = n + j) (h1 : n ≤ p) (h2 : p < m),
            ∃ (Γ' : Ctx ζ lps.length 0 p) (Δ'' : EraseProof.MLCtx ζ lps.length p),
              EraseProof.TrM E B lps Γ' Δ'' A (Θ.entry (p := p) h1 h2) ∧ LastVars Δ'' (q + j) ∧
              ∀ (r : Nat) (h0 : 0 ≤ r) (hr : r < p),
                Γ'.entry h0 hr = (Γ ++ Θ).entry h0 (Nat.lt_trans hr h2)
  | 0, n, Γ, Δ, e, body, T, q, hp, he, _ => by
    rw [EraseProof.OracleInfer.peelForalls_zero] at hp
    cases hp
    exact ⟨n, .nil, T, Δ, rfl, rfl, he, fun j x A b bi _ p hp h1 h2 => absurd h2 (by omega)⟩
  | k + 1, n, Γ, Δ, e, body, T, q, hp, he, hq => by
    obtain ⟨x, A, b, bi, rfl, hp'⟩ := EraseProof.OracleInfer.peelForalls_succ hp
    obtain ⟨A', b', rfl, hA, hb⟩ := EraseProof.SrcDefeq.trM_forallE_inv he
    obtain ⟨m, Θ', C, Δ', hm, rfl, hC, hent⟩ := trM_peelForalls_entryC k hp' hb hq.pushLam
    refine ⟨m, (Tele.nil.snoc A' : Ctx ζ lps.length n (n + 1)) ++ Θ', C, Δ', by omega, ?_, ?_,
      ?_⟩
    · show Expr.forallE A' (Tele.foldr Expr.forallE C Θ') =
        Tele.foldr Expr.forallE C ((Tele.nil.snoc A' : Ctx ζ lps.length n (n + 1)) ++ Θ')
      rw [Tele.foldr_append]
      rfl
    · rw [← Tele.append_assoc]
      exact hC
    · intro j x₀ A₀ b₀ bi₀ hj p hpe h1 h2
      cases j with
      | zero =>
        rw [EraseProof.OracleInfer.peelForalls_zero] at hj
        cases hj
        subst hpe
        refine ⟨Γ, Δ, ?_, hq, fun r h0 hr => (Ctx.entry_append_left Γ _ h0 hr _).symm⟩
        rw [Ctx.entry_append_left _ _ _ (by omega), Ctx.entry_snoc_self]
        exact hA
      | succ j =>
        obtain ⟨x₁, A₁, b₁, bi₁, heq, hj'⟩ := EraseProof.OracleInfer.peelForalls_succ hj
        cases heq
        obtain ⟨Γ', Δ'', hent', hq', hag⟩ := hent j x₀ A₀ b₀ bi₀ hj' p (by omega) (by omega) h2
        refine ⟨Γ', Δ'', ?_, by rw [show q + (j + 1) = q + 1 + j by omega]; exact hq',
          fun r h0 hr => ?_⟩
        · rw [Ctx.entry_append_right _ _ _ (by omega) _]
          exact hent'
        · rw [hag r h0 hr, ← Tele.append_assoc]
          rfl

/-- **A typed `Π`-telescope has a well-formed context**: `Ctx.pi b Δ` typed in `Γ` gives
`Γ ++ Δ` well-formed and `b` typed there (`lam_tele_inv` for `Π`). -/
theorem pi_tele_ok {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    ∀ {m : Nat} (Δ : Ctx ζ ℓ n m) (b : Expr ζ ℓ m) {A : Expr ζ ℓ n},
      E[Γ] ⊢ Ctx.pi b Δ : A → E[Γ ++ Δ] ⊢ ok ∧ ∃ B, E[Γ ++ Δ] ⊢ b : B
  | _, .nil, _, _, h => ⟨hΓ, _, h⟩
  | _, .snoc Δ t, b, _, h => by
    obtain ⟨hok, B, hB⟩ := pi_tele_ok hΓ Δ (.forallE t b) h
    obtain ⟨_, _, ht, hb, -⟩ := Defeq.forallE_ty_inv hB
    exact ⟨hok.snoc ⟨_, ht⟩, _, hb⟩

/-- **The entries of a well-formed context are types in their prefix**: the prefix before `p`
(a context with the entries before `p`) is well-formed and the entry at `p` is a type in it. -/
theorem ok_entry_typ {ℓ : Nat} :
    ∀ {m : Nat} (Δ : Ctx ζ ℓ 0 m), E[Δ] ⊢ ok → ∀ (p : Nat) (h0 : 0 ≤ p) (hp : p < m),
      ∃ Δp : Ctx ζ ℓ 0 p, (∀ (r : Nat) (h0' : 0 ≤ r) (hr : r < p),
          Δp.entry h0' hr = Δ.entry h0' (Nat.lt_trans hr hp)) ∧
        E[Δp] ⊢ ok ∧ E[Δp] ⊢ Δ.entry h0 hp typ
  | _, .nil, _, _, _, hp => absurd hp (by omega)
  | _, .snoc (b := c) Δ t, hok, p, h0, hp => by
    cases hok with
    | snoc hok' ht =>
      by_cases h : p = c
      · subst h
        refine ⟨Δ, fun r h0' hr => ?_, hok', ?_⟩
        · rw [Ctx.entry_snoc_of_lt _ _ _ _ hr]
        · rw [Ctx.entry_snoc_self]; exact ht
      · obtain ⟨Δp, hag, hokp, htyp⟩ := ok_entry_typ Δ hok' p h0 (by omega)
        refine ⟨Δp, fun r h0' hr => ?_, hokp, ?_⟩
        · rw [hag r h0' hr, Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]
        · rw [Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]; exact htyp

end Middle.Feat.BrecOn
