import CaseTrees.Indexed.Correct

open Metalean.OldSet

/-!
# Uniqueness of the elaboration of indexed case trees

`ielab_unique_clauses`: two terms satisfying all clauses agree definitionally on every clause
instance. `ielab_unique_sem`: in the set model, a term satisfying all clauses has the denotation of
the elaborated term at every valuation of the context, under the hypothesis `SemCover` of M1
(`CaseTrees/Correct.lean`) for the clauses `iclauses` (every valuation of the context is the
denotation of the patterns of some clause, forced index patterns included). `semCover_of_exact`
(`CaseTrees/Cover.lean`) proves `SemCover` for the
clauses of M1's case trees, i.e. for inductive types without indices (`ind_cover`); the indexed
case (an element of `D ps is` is a constructor value whose result index equals `is`, so that the
valuation factors through the unifier) is not proved, and `SemCover` stays a hypothesis here.
-/

namespace CaseTrees.Indexed

open Metalean

variable {ζ : Sigs} {ℓ : Nat} {E : Env ζ}

/-- Two terms that satisfy all clauses agree, definitionally, on every clause instance. -/
theorem ielab_unique_clauses (hE : EnvWF E) {Q : EqPkg E ℓ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ct : ICT ζ ℓ n} {T g : Expr ζ ℓ n} (h : ITyped E Q Γ ct T) (hΓ : E[Γ] ⊢ ok)
    (hcl : ∀ q ∈ iclauses E Γ ct, E[q.Δ] ⊢ g.subst q.σ ≡ q.rhs : T.subst q.σ) :
    ∀ q ∈ iclauses E Γ ct, E[q.Δ] ⊢ g.subst q.σ ≡ (ielab E Q ct).subst q.σ : T.subst q.σ :=
  fun q hq => (hcl q hq).trans (ielab_clause hE h hΓ q hq).2.2.symm

/-- **Uniqueness, in the set model**, under the named hypothesis `SemCover` (exhaustiveness of
the clauses in the interpretation). -/
theorem ielab_unique_sem {ε : Atom ζ ℓ → ZFSet} {ν : Param ℓ → Nat}
    (hdecl : SemDecls E ε ν) (hrule : SemDeclRules E ε ν)
    (hE : EnvWF E) {Q : EqPkg E ℓ} {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ct : ICT ζ ℓ n}
    {T g : Expr ζ ℓ n} (h : ITyped E Q Γ ct T) (hΓ : E[Γ] ⊢ ok)
    (hcl : ∀ q ∈ iclauses E Γ ct, E[q.Δ] ⊢ g.subst q.σ ≡ q.rhs : T.subst q.σ)
    (hcover : SemCover ε ν Γ (iclauses E Γ ct)) :
    ∀ γ : Fin n → ZFSet, ε[ν] ⊨ γ : Γ → ε[ν; γ]⟦g⟧ = ε[ν; γ]⟦ielab E Q ct⟧ := by
  intro γ hγ
  obtain ⟨q, hq, δ, hδ, rfl⟩ := hcover γ hγ
  have h := (soundness hdecl hrule hE (ielab_unique_clauses hE h hΓ hcl q hq) δ hδ).eq
  simpa only [Expr.denote_subst] using h

end CaseTrees.Indexed
