import EraseProof.Machine.TabRes

/-!
# Head β-reduction with fixed arguments

`HStepA` is one β-step at the head of an application spine whose arguments, from the contracted one
on, evaluate under `SrcEvalMA` to themselves only (`FixedMA`). `HeadBetaA` is its reflexive transitive
closure. A term whose head is no λ has no reduct but itself (`HeadBetaA.eq_of_head`);
`HeadBetaA.app_inv` inverts the reduction of an application; `HStepA.spine`: a head step is
preserved by application to fixed arguments.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-- One head β-step of a λ-headed spine whose arguments evaluate to themselves only. -/
inductive HStepA (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) : Lean.Expr → Lean.Expr → Prop
  | beta {n : Name} {A b a : Lean.Expr} {bi : BinderInfo} :
      FixedMA σ C a → HStepA σ C (.app (.lam n A b bi) a) (b.instantiate1' a)
  | app {f f' a : Lean.Expr} : HStepA σ C f f' → FixedMA σ C a → HStepA σ C (.app f a) (.app f' a)

/-- Head β-reduction: a sequence of `HStepA`s. -/
inductive HeadBetaA (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) : Lean.Expr → Lean.Expr → Prop
  | refl {e : Lean.Expr} : HeadBetaA σ C e e
  | step {e e' X : Lean.Expr} : HStepA σ C e e' → HeadBetaA σ C e' X → HeadBetaA σ C e X

/-- A head step starts from an application whose head is a λ. -/
theorem HStepA.head {e e' : Lean.Expr} (h : HStepA σ C e e') :
    ∃ f a, e = .app f a ∧ ∃ n A b bi, e.getAppFn = .lam n A b bi := by
  induction h with
  | beta => exact ⟨_, _, rfl, _, _, _, _, rfl⟩
  | app _ _ ih =>
    obtain ⟨-, -, -, n, A, b, bi, h⟩ := ih
    exact ⟨_, _, rfl, n, A, b, bi, by simpa [Lean.Expr.getAppFn] using h⟩

/-- A term whose head is not a λ has no head β-reduct but itself. -/
theorem HeadBetaA.eq_of_head {e X : Lean.Expr} (h : HeadBetaA σ C e X)
    (he : ∀ f a, e = .app f a → ∀ n A b bi, e.getAppFn ≠ .lam n A b bi) : X = e := by
  cases h with
  | refl => rfl
  | step hs _ =>
    obtain ⟨f, a, rfl, n, A, b, bi, h⟩ := hs.head
    exact absurd h (he f a rfl n A b bi)

/-- `HeadBetaA.app_inv`, for a term that is an application. -/
theorem HeadBetaA.app_inv' {e X : Lean.Expr} (h : HeadBetaA σ C e X) : ∀ {F a : Lean.Expr}, e = .app F a →
    X = .app F a ∨ (FixedMA σ C a ∧ ((∃ XF, HeadBetaA σ C F XF ∧ X = .app XF a) ∨
      ∃ n A b bi, HeadBetaA σ C F (.lam n A b bi) ∧ HeadBetaA σ C (b.instantiate1' a) X)) := by
  induction h with
  | refl => intro F a hx; exact .inl hx
  | step hs _ ih =>
    intro F a hx
    subst hx
    cases hs with
    | beta hfix => exact .inr ⟨hfix, .inr ⟨_, _, _, _, .refl, by assumption⟩⟩
    | app hF hfix =>
      refine .inr ⟨hfix, ?_⟩
      rcases ih rfl with rfl | ⟨-, ⟨XF, hXF, rfl⟩ | ⟨n, A, b, bi, hl, hX⟩⟩
      · exact .inl ⟨_, .step hF .refl, rfl⟩
      · exact .inl ⟨XF, .step hF hXF, rfl⟩
      · exact .inr ⟨n, A, b, bi, .step hF hl, hX⟩

/-- Head β-reducts of an application: itself, or (the argument fixed) an application of a reduct
of the head, or a reduct of the β-reduct once the head has reduced to a λ. -/
theorem HeadBetaA.app_inv {F a X : Lean.Expr} (h : HeadBetaA σ C (.app F a) X) :
    X = .app F a ∨ (FixedMA σ C a ∧ ((∃ XF, HeadBetaA σ C F XF ∧ X = .app XF a) ∨
      ∃ n A b bi, HeadBetaA σ C F (.lam n A b bi) ∧ HeadBetaA σ C (b.instantiate1' a) X)) :=
  h.app_inv' rfl

/-- A head step under fixed arguments. -/
theorem HStepA.spine {F F' : Lean.Expr} (h : HStepA σ C F F') :
    ∀ {rest : List Lean.Expr}, (∀ a ∈ rest, FixedMA σ C a) →
      HStepA σ C (mkAppN F rest.toArray) (mkAppN F' rest.toArray) := by
  intro rest
  induction rest using List.reverseRecOn with
  | nil => intro _; rw [mkAppN_eq_foldl, mkAppN_eq_foldl]; exact h
  | append_singleton rest a ih =>
    intro hfix
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← mkAppN_eq_foldl, ← mkAppN_eq_foldl]
    exact .app (ih fun x hx => hfix x (List.mem_append_left _ hx))
      (hfix a (List.mem_append_right _ (List.mem_singleton_self a)))

end EraseProof.Machine
