import NaturalModel.Norm.Norm4ConstInj

/-!
# `neInj` at function types from a strengthening of `≡`

At a Π-type the relation compares two variable-headed terms through their applications to
fresh variables, so their spines are related in an extended context (`TyB2.spine_ext`): after an
injective typed renaming `ρ : Γ → Ω`, a composite of weakenings. `neInj` concludes in `Γ`. The
missing piece is a strengthening of Metalean's definitional equality, stated here as the open step
`StrengthenDefeq`: two terms typed in `Γ` whose renamings along an injective typed renaming are
convertible in `Ω` are convertible in `Γ`. Metalean has weakening (`Defeq.substitution`) but not
this converse; it is a consequence of normalization.

From it, `neInj_closed_all` is `neInj` at closed levels at every type that is not a proposition,
function types included (run 1's `neInj_closed` excluded them), over an environment without
structures and with the open recursor steps `IndRecrValid`.
-/

namespace NaturalModel.Norm

open Metalean CLAccept

variable {ζ : Sigs}

/-- **Strengthening of Metalean's definitional equality** (closed levels) along injective typed
renamings: terms typed in `Γ` whose renamings are `≡` in `Ω` are `≡` in `Γ`. -/
def StrengthenDefeq (E : Env ζ) : Prop :=
  ∀ {n m : Nat} {Γ : Ctx ζ 0 0 n} {Ω : Ctx ζ 0 0 m} {ρ : Ren n m}, TRen E Ω Γ ρ →
    Function.Injective ρ → ∀ {a b A B : Expr ζ 0 n} {T : Expr ζ 0 m}, E[Γ] ⊢ a : A →
      E[Γ] ⊢ b : B → E[Ω] ⊢ ren ρ a ≡ ren ρ b : T → ∃ T', E[Γ] ⊢ a ≡ b : T'

/-- **Witness of `StrengthenDefeq`'s hypotheses and conclusion** at the identity renaming, in
every environment. -/
theorem strengthenDefeq_id_witness {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {a b T : Expr ζ 0 n} (h : E[Γ] ⊢ a ≡ b : T) :
    TRen E Γ Γ Ren.id ∧ Function.Injective (Ren.id : Ren n n) ∧ (∃ A, E[Γ] ⊢ a : A) ∧
      (∃ B, E[Γ] ⊢ b : B) ∧ E[Γ] ⊢ ren Ren.id a ≡ ren Ren.id b : T ∧ ∃ T', E[Γ] ⊢ a ≡ b : T' :=
  ⟨TRen.id hΓ, fun _ _ h => h, ⟨_, h.left⟩, ⟨_, h.right⟩, by simpa using h, ⟨_, h⟩⟩

theorem VarHead.ren {m n : Nat} (ρ : Ren m n) : ∀ {x : Expr ζ 0 m}, VarHead x → VarHead (ren ρ x)
  | .var _, _ => trivial
  | .app f _, h => by
    show VarHead (Expr.app (Norm.ren ρ f) _)
    exact VarHead.ren ρ (x := f) h

theorem neEqX_var_inv {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {x y : Expr ζ 0 n}
    (h : NeEqX E Γ x y) {v : Var n} (hx : x = .var v) : y = .var v := by
  cases h <;> cases hx; rfl

theorem neEqX_app_inv {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {x y : Expr ζ 0 n}
    (h : NeEqX E Γ x y) {f a : Expr ζ 0 n} (hx : x = .app f a) :
    ∃ f' a' T, y = .app f' a' ∧ NeEqX E Γ f f' ∧ E[Γ] ⊢ a ≡ a' : T := by
  cases h with
  | app hff haa =>
    cases hx
    exact ⟨_, _, _, rfl, hff, haa⟩
  | _ => cases hx

theorem ren_eq_var {m n : Nat} {ρ : Ren m n} {y : Expr ζ 0 m} (hy : VarHead y) {w : Var n}
    (h : ren ρ y = .var w) : ∃ v, y = .var v ∧ ρ v = w := by
  cases y with
  | var v => exact ⟨v, rfl, by cases h; rfl⟩
  | app f a => cases h
  | _ => exact hy.elim

theorem ren_eq_app {m n : Nat} {ρ : Ren m n} {y : Expr ζ 0 m} (hy : VarHead y)
    {f a : Expr ζ 0 n} (h : ren ρ y = .app f a) :
    ∃ f₂ a₂, y = .app f₂ a₂ ∧ ren ρ f₂ = f ∧ ren ρ a₂ = a := by
  cases y with
  | var v => cases h
  | app f₂ a₂ =>
    simp only [ren_app, Expr.app.injEq] at h
    exact ⟨f₂, a₂, rfl, h.1, h.2⟩
  | _ => exact hy.elim

section
variable {E : Env ζ} (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRecrValid E)
  (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
  (hS : StrengthenDefeq E)
include hE hN hR hns hS

/-- **`neInj` at closed levels at every type that is not a proposition**, function types
included, over an environment without structures, from the open recursor steps
(`IndRecrValid`) and the strengthening of `≡` (`StrengthenDefeq`). -/
theorem neInj_closed_all {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {x y A : Expr ζ 0 n}
    (hx : VarHead x) (hy : VarHead y) (h : E[Γ] ⊢ x ≡ y : A) (hnp : ¬ E[Γ] ⊢ A : .prop) :
    (∃ v, x = .var v ∧ y = .var v) ∨
      ∃ (f₁ a₁ f₂ a₂ T T' : Expr ζ 0 n), x = .app f₁ a₁ ∧ y = .app f₂ a₂ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : T ∧ E[Γ] ⊢ a₁ ≡ a₂ : T' := by
  obtain ⟨l, hA⟩ := Defeq.regular h
  have hl : l ≠ .zero := by
    rintro rfl
    exact hnp hA
  obtain ⟨K, P, h1, _, h3⟩ := fundId2 hE hN (indRulesValid_of_recr hE hN hR) hΓ h
  rw [TyB2_eq] at h1
  obtain ⟨m, Ω, ρ, hρ, hinj, hne⟩ :=
    TyB2.spine_ext hE hN hR hns h1 hΓ hA hl hx.isNeX hy.isNeX h3
  cases x with
  | var v =>
    have hy' := neEqX_var_inv hne (v := ρ v) rfl
    obtain ⟨w, rfl, hw⟩ := ren_eq_var hy hy'
    exact .inl ⟨v, rfl, by rw [hinj hw]⟩
  | app f₁ a₁ =>
    obtain ⟨f', a', T, hy', hff, haa⟩ := neEqX_app_inv hne (f := ren ρ f₁) (a := ren ρ a₁) rfl
    obtain ⟨f₂, a₂, rfl, rfl, rfl⟩ := ren_eq_app hy hy'
    obtain ⟨t₁, t', hf₁, ha₁, -⟩ := h.left.app_inv
    obtain ⟨t₂, t'', hf₂, ha₂, -⟩ := h.right.app_inv
    have hf : E[Ω] ⊢ ren ρ f₁ ≡ ren ρ f₂ : ren ρ (.forallE t₁ t') :=
      neEqX_varHead_defeq hE hρ.wf (VarHead.ren ρ (x := f₁) hx) hff
        (hf₁.substitution hρ.substWF) (hf₂.substitution hρ.substWF)
    obtain ⟨T₁, hT₁⟩ := hS hρ hinj hf₁ hf₂ hf
    obtain ⟨T₂, hT₂⟩ := hS hρ hinj ha₁ ha₂ haa
    exact .inr ⟨f₁, a₁, f₂, a₂, T₁, T₂, rfl, rfl, hT₁, hT₂⟩
  | _ => exact hx.elim

end

/-- **The open steps at closed levels over faithful bindings, given the strengthening of `≡`**:
`NeqStepsPC` without `neInj`, which is a theorem there (`neInj_closed_all`). -/
structure NeqStepsPK (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env) : Prop where
  constInjInd : ∀ {d : Nat} {c c' : ConLeche.Name} {us us' : List ConLeche.Level} {tw : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d},
    CtxOK E B (.ofNames []) Γ tys → TrX B (.ofNames []) d d (.const c us) x →
    TrX B (.ofNames []) d d (.const c' us') y → c ≠ c' →
    ConLeche.unfoldDefinition env (.const c us) = none →
    ConLeche.unfoldDefinition env (.const c' us') = none →
    ¬ (RigidC env c ∧ RigidC env c') →
    ConLeche.RulesG.Infer env .io d (.const c us) tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop → False
  constLvInj : ∀ {d : Nat} {c : ConLeche.Name} {us us' : List ConLeche.Level} {h : CHead ζ}
    {ls ls' : Fin h.nl → Level (LvCtx.ofNames []).ℓ} {tw : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr} {A : Expr ζ (LvCtx.ofNames []).ℓ d},
    CtxOK E B (.ofNames []) Γ tys → B.const c = some h →
    TrLs (.ofNames []) us h.nl = some ls → TrLs (.ofNames []) us' h.nl = some ls' → ls ≠ ls' →
    ConLeche.unfoldDefinition env (.const c us) = none →
    ConLeche.RulesG.Infer env .io d (.const c us) tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    E[Γ] ⊢ (h.term ls).wkClosed ≡ (h.term ls').wkClosed : A → ¬ E[Γ] ⊢ A : .prop → False
  otherConvPC : ∀ {d : Nat} {a b wa wb : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ (LvCtx.ofNames []).ℓ d},
    ConLeche.whnf .verified false env d a = .ok wa →
    ConLeche.whnf .verified false env d b = .ok wb →
    BridgePair E B (LvCtx.ofNames []) Γ tys wa wb x y A → E[Γ] ⊢ x ≡ y : A →
    ¬ E[Γ] ⊢ A : .prop → ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb) →
    ¬ (ConstHead wa ∧ ConstHead wb) → ¬ SpinesApart env wa wb →
    ¬ IsLam wa → ¬ IsLam wb → ConLeche.RulesG.DefEq env d wa wb

section
variable {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env} (hE : EnvWF E) (hN : NFASigs ζ)
  (hR : IndRecrValid E)
  (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
  (hSt : StrengthenDefeq E)
include hE hN hR hns hSt

theorem neqStepsPC_of_K (hK : NeqStepsPK E B env) : NeqStepsPC E B env where
  neInj hΓ _ _ _ _ hx hy hxy hnp := neInj_closed_all hE hN hR hns hSt hΓ.wf hx hy hxy hnp
  constInjInd := hK.constInjInd
  constLvInj := hK.constLvInj
  otherConvPC := hK.otherConvPC

/-- **The `false` direction at closed levels over faithful bindings from `NeqStepsPK`**: a `false`
run with a refutation derivation (`AlgNeqP`) refutes the conversion at every type; the open
steps are the strengthening of `≡`, the open recursor steps, the non-rigid constant heads and the
remaining weak-head forms. -/
theorem isDefEqCore_false_sound_closedK (hF : Faithful B env)
    (hEC : EnvCorr E B (.ofNames []) env) (hO : Open E B (.ofNames []) env)
    (hK : NeqStepsPK E B env) {d : Nat} {a b : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d} (hp : BridgePair E B (.ofNames []) Γ tys a b x y A)
    (hD : AlgNeqP env d a b) : ∀ A', ¬ E[Γ] ⊢ x ≡ y : A' :=
  isDefEqCore_false_sound_closedPC hE hN hR hns hF hEC hO (neqStepsPC_of_K hE hN hR hns hSt hK)
    hp hD

end

/-- `NeqStepsPK` is weaker than `NeqStepsPC` (its fields are three of `NeqStepsPC`'s), so the
witnesses of those fields carry over (`neqStepsPC_of_neqStepsP`). -/
theorem neqStepsPK_of_PC {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hS : NeqStepsPC E B env) : NeqStepsPK E B env :=
  ⟨hS.constInjInd, hS.constLvInj, hS.otherConvPC⟩

end NaturalModel.Norm
