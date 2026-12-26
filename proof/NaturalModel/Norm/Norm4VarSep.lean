import NaturalModel.Norm.Norm4Strengthen
import Metalean.Injectivity.Inversion
import NaturalModel.Norm.Norm1NoConf
import NaturalModel.Norm.Norm4ParamApart

/-!
# Variables applied to arguments are neither sorts nor Π-types

A variable applied to arguments (`VarHead`) reflects a spine in Metalean's domain model
(`Metalean/Injectivity/`) at every type it has (`varHead_reflects`, upstream's `Reflects`): its
value at a sort is a neutral layer (`.ne` or `.propNe`, `Reflects.sort`). A sort and a Π-type
have values with the head layers `.sort` and `.pi`. Since convertible types have equal values
(`typeValue_eq`), a variable applied to arguments is not convertible with a sort or a Π-type, in
every well-formed environment and at every level context (`varHead_not_sort`,
`varHead_not_forallE`). `noConf_ne_sort` is the same argument for neutrals of a core
environment.
-/
namespace NaturalModel.Norm

open Metalean CLAccept

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- A variable applied to arguments reflects a spine at every type it has (upstream's `Reflects`
at the valuation `valuation E Δ`), in every well-formed environment and at every level context. -/
theorem varHead_reflects (hE : EnvWF E) {n : Nat} {Δ : Ctx ζ ℓ 0 n} (hΔ : E[Δ] ⊢ ok) :
    ∀ {e : Expr ζ ℓ n}, VarHead e → ∀ {A : Expr ζ ℓ n}, E[Δ] ⊢ e : A →
      ∃ z, Reflects E Δ (valuation E Δ) e z A
  | .var _, _, _, ht => ⟨_, .var hE hΔ ht⟩
  | .app f _, h, _, ht => by
    obtain ⟨_, _, hf', ha', hB⟩ := ht.app_inv
    obtain ⟨_, hz⟩ := varHead_reflects hE hΔ (e := f) h hf'
    exact ⟨_, .conv hE hΔ (.app hE (admissible hΔ) hz ha') hB.symm⟩

/-- **A variable applied to arguments is not a sort** (type equality), in every well-formed
environment and at every level context. -/
theorem varHead_not_sort (hE : EnvWF E) {n : Nat} {Δ : Ctx ζ ℓ 0 n} (hΔ : E[Δ] ⊢ ok)
    {e : Expr ζ ℓ n} {l : Level ℓ} (hv : VarHead e) (h : E[Δ] ⊢ e ≡ .sort l typ) : False := by
  obtain ⟨_, hu⟩ := h.left
  obtain ⟨_, hz⟩ := varHead_reflects hE hΔ hv hu
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  unfold value at e
  rw [hz.sort] at e
  simp [eval_eq E Δ (.sort _), evaluate] at e
  split at e <;> simp at e

/-- **A variable applied to arguments is not a Π-type** (type equality), in every well-formed
environment and at every level context. -/
theorem varHead_not_forallE (hE : EnvWF E) {n : Nat} {Δ : Ctx ζ ℓ 0 n} (hΔ : E[Δ] ⊢ ok)
    {e A : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} (hv : VarHead e)
    (h : E[Δ] ⊢ e ≡ .forallE A B typ) : False := by
  obtain ⟨_, hu⟩ := h.left
  obtain ⟨_, hz⟩ := varHead_reflects hE hΔ hv hu
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  unfold value at e
  rw [hz.sort] at e
  simp [eval_eq E Δ (.forallE _ _), evaluate, eval_pi, pi] at e
  split at e <;> simp at e

/-- **A variable applied to arguments is not convertible with a sort** at any type. -/
theorem varHead_sort_apart (hE : EnvWF E) {n : Nat} {Δ : Ctx ζ ℓ 0 n} (hΔ : E[Δ] ⊢ ok)
    {e T : Expr ζ ℓ n} {l : Level ℓ} (hv : VarHead e) (h : E[Δ] ⊢ e ≡ .sort l : T) : False := by
  have hT : E[Δ] ⊢ T ≡ .sort (.succ l) typ := Defeq.uniqTy hE hΔ h.right Defeq.sortDF
  obtain ⟨k, hTk⟩ := TypeEq.sort_uniq hE hΔ hT
  exact varHead_not_sort hE hΔ hv (TypeEq.ofDefEq ((TypeEq.ofDefEq hTk).conv h))

/-- **A variable applied to arguments is not convertible with a Π-type** at any type. -/
theorem varHead_forallE_apart (hE : EnvWF E) {n : Nat} {Δ : Ctx ζ ℓ 0 n} (hΔ : E[Δ] ⊢ ok)
    {e T A : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} (hv : VarHead e)
    (h : E[Δ] ⊢ e ≡ .forallE A B : T) : False := by
  obtain ⟨⟨u, hA⟩, ⟨v, hB⟩⟩ := Defeq.forallE_inv h.right
  have hT : E[Δ] ⊢ T ≡ .sort (.imax u v) typ :=
    Defeq.uniqTy hE hΔ h.right (Defeq.forallEDF hA hB hB)
  obtain ⟨k, hTk⟩ := TypeEq.sort_uniq hE hΔ hT
  exact varHead_not_forallE hE hΔ hv (TypeEq.ofDefEq ((TypeEq.ofDefEq hTk).conv h))

/-! ## Free-variable spines against sorts and Π-types (con-leche's shapes) -/

/-- A free variable applied to arguments against a sort or a Π-type, in either order. -/
def VarSortApart (a b : CExpr) : Prop :=
  (FvarSpine a ∧ SortOrPi b) ∨ (SortOrPi a ∧ FvarSpine b)

/-- The translation of a sort or a Π-type is not convertible with a variable applied to
arguments. -/
theorem varHead_sortOrPi_apart {B : CBinds ζ} {lps : LvCtx} (hE : EnvWF E) {d : Nat}
    {Γ : Ctx ζ lps.ℓ 0 d} (hΓ : E[Γ] ⊢ ok) {b : CExpr} {x y A : Expr ζ lps.ℓ d}
    (hv : VarHead x) (hb : SortOrPi b) (hy : TrX B lps d d b y) (hxy : E[Γ] ⊢ x ≡ y : A) :
    False := by
  cases b with
  | sort u =>
    obtain ⟨l, -, rfl⟩ := hy.sort_inv
    exact varHead_sort_apart hE hΓ hv hxy
  | forallE ty body =>
    obtain ⟨A', b', -, -, rfl⟩ := hy.forallE_inv
    exact varHead_forallE_apart hE hΓ hv hxy
  | _ => exact hb.elim

/-- **Translations of a free-variable spine and a sort or Π-type are not convertible**, in every
well-formed environment and at every level context. -/
theorem varSortApart_conv {B : CBinds ζ} {lps : LvCtx} (hE : EnvWF E) {d : Nat}
    {Γ : Ctx ζ lps.ℓ 0 d} (hΓ : E[Γ] ⊢ ok) {a b : CExpr} {x y A : Expr ζ lps.ℓ d}
    (hab : VarSortApart a b) (hx : TrX B lps d d a x) (hy : TrX B lps d d b y)
    (hxy : E[Γ] ⊢ x ≡ y : A) : False := by
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact varHead_sortOrPi_apart hE hΓ (trX_varHead hx ha) hb hy hxy
  · exact varHead_sortOrPi_apart hE hΓ (trX_varHead hy hb) ha hx hxy.symm

/-! ## The open steps without the separated shapes -/

/-- **`NeqStepsPP` without the shapes `VarSortApart` separates**: the remaining weak-head forms
(`otherConvPV`) exclude a free-variable spine against a sort or a Π-type. -/
structure NeqStepsPV (E : Env ζ) (B : CBinds ζ) (ks : List ConLeche.Name) (env : ConLeche.Env) :
    Prop where
  neInj : ∀ {d : Nat} {w tw : CExpr} {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d}, CtxOK E B (LvCtx.ofNames ks) Γ tys → FvTys tys d w →
    TrX B (LvCtx.ofNames ks) d d w x →
    ConLeche.RulesG.Infer env .io d w tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    VarHead x → VarHead y → E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop →
      (∃ v, x = .var v ∧ y = .var v) ∨
      ∃ (f₁ a₁ f₂ a₂ T T' : Expr ζ (LvCtx.ofNames ks).ℓ d), x = .app f₁ a₁ ∧ y = .app f₂ a₂ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : T ∧ E[Γ] ⊢ a₁ ≡ a₂ : T'
  constInjInd : ∀ {d : Nat} {c c' : ConLeche.Name} {us us' : List ConLeche.Level} {tw : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d},
    CtxOK E B (.ofNames ks) Γ tys → TrX B (.ofNames ks) d d (.const c us) x →
    TrX B (.ofNames ks) d d (.const c' us') y → c ≠ c' →
    ConLeche.unfoldDefinition env (.const c us) = none →
    ConLeche.unfoldDefinition env (.const c' us') = none →
    ¬ (RigidC env c ∧ RigidC env c') →
    ConLeche.RulesG.Infer env .io d (.const c us) tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop → False
  constLvInj : ∀ {d : Nat} {c : ConLeche.Name} {us us' : List ConLeche.Level} {h : CHead ζ}
    {ls ls' : Fin h.nl → Level (LvCtx.ofNames ks).ℓ} {tw : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr} {A : Expr ζ (LvCtx.ofNames ks).ℓ d},
    CtxOK E B (.ofNames ks) Γ tys → B.const c = some h →
    TrLs (.ofNames ks) us h.nl = some ls → TrLs (.ofNames ks) us' h.nl = some ls' → ls ≠ ls' →
    ConLeche.unfoldDefinition env (.const c us) = none →
    ConLeche.RulesG.Infer env .io d (.const c us) tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    E[Γ] ⊢ (h.term ls).wkClosed ≡ (h.term ls').wkClosed : A → ¬ E[Γ] ⊢ A : .prop → False
  otherConvPV : ∀ {d : Nat} {a b wa wb : CExpr} {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d},
    ConLeche.whnf .verified false env d a = .ok wa →
    ConLeche.whnf .verified false env d b = .ok wb →
    BridgePair E B (LvCtx.ofNames ks) Γ tys wa wb x y A → E[Γ] ⊢ x ≡ y : A →
    ¬ E[Γ] ⊢ A : .prop → ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb) →
    ¬ (ConstHead wa ∧ ConstHead wb) → ¬ SpinesApart env wa wb → ¬ VarSortApart wa wb →
    ¬ IsLam wa → ¬ IsLam wb → ConLeche.RulesG.DefEq env d wa wb

/-- `NeqStepsPV` is weaker than `NeqStepsPP` (`otherConvPV` has one premise more), so the
witnesses of `NeqStepsPP`'s fields are witnesses of its fields. -/
theorem neqStepsPV_of_PP {B : CBinds ζ} {ks : List ConLeche.Name} {env : ConLeche.Env}
    (hS : NeqStepsPP E B ks env) : NeqStepsPV E B ks env where
  neInj := hS.neInj
  constInjInd := hS.constInjInd
  constLvInj := hS.constLvInj
  otherConvPV hwa hwb hp hxy hnp hsp hne hnc hab _ hna hnb :=
    hS.otherConvPP hwa hwb hp hxy hnp hsp hne hnc hab hna hnb

/-- **`NeqStepsPP` from `NeqStepsPV`** in every well-formed environment: the excluded shapes are
discharged by `varSortApart_conv`. -/
theorem neqStepsPP_of_PV (hE : EnvWF E) {B : CBinds ζ} {ks : List ConLeche.Name}
    {env : ConLeche.Env} (hS : NeqStepsPV E B ks env) : NeqStepsPP E B ks env where
  neInj := hS.neInj
  constInjInd := hS.constInjInd
  constLvInj := hS.constLvInj
  otherConvPP {d a b wa wb Γ tys x y A} hwa hwb hp hxy hnp hsp hne hnc hab hna hnb := by
    by_cases hv : VarSortApart wa wb
    · exact (varSortApart_conv hE hp.ctx.wf hv hp.tra hp.trb hxy).elim
    · exact hS.otherConvPV hwa hwb hp hxy hnp hsp hne hnc hab hv hna hnb

/-- **The `false` direction at a level context `ofNames ks` over faithful bindings from
`NeqStepsPV`**. -/
theorem isDefEqCore_false_sound_paramPV {B : CBinds ζ} {env : ConLeche.Env} (hE : EnvWF E)
    (hN : NFASigs ζ) (hR : IndRecrValid E)
    (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
    (hF : Faithful B env) {ks : List ConLeche.Name}
    (hEC : EnvCorr E B (.ofNames ks) env) (hO : Open E B (.ofNames ks) env)
    (hS : NeqStepsPV E B ks env) {d : Nat} {a b : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d} (hp : BridgePair E B (.ofNames ks) Γ tys a b x y A)
    (hD : AlgNeqP env d a b) : ∀ A', ¬ E[Γ] ⊢ x ≡ y : A' :=
  isDefEqCore_false_sound_paramPP hE hN hR hns hF hEC hO (neqStepsPP_of_PV hE hS) hp hD

/-- **`NeqStepsPK` without the shapes `VarSortApart` separates** (closed levels; `neInj` from
the strengthening of `≡`). -/
structure NeqStepsPKV (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env) : Prop where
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
  otherConvPKV : ∀ {d : Nat} {a b wa wb : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ (LvCtx.ofNames []).ℓ d},
    ConLeche.whnf .verified false env d a = .ok wa →
    ConLeche.whnf .verified false env d b = .ok wb →
    BridgePair E B (LvCtx.ofNames []) Γ tys wa wb x y A → E[Γ] ⊢ x ≡ y : A →
    ¬ E[Γ] ⊢ A : .prop → ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb) →
    ¬ (ConstHead wa ∧ ConstHead wb) → ¬ SpinesApart env wa wb → ¬ VarSortApart wa wb →
    ¬ IsLam wa → ¬ IsLam wb → ConLeche.RulesG.DefEq env d wa wb

/-- **`NeqStepsPK` from `NeqStepsPKV`** in every well-formed environment. -/
theorem neqStepsPK_of_KV (hE : EnvWF E) {B : CBinds ζ} {env : ConLeche.Env}
    (hS : NeqStepsPKV E B env) : NeqStepsPK E B env where
  constInjInd := hS.constInjInd
  constLvInj := hS.constLvInj
  otherConvPC {d a b wa wb Γ tys x y A} hwa hwb hp hxy hnp hsp hne hnc hab hna hnb := by
    by_cases hv : VarSortApart wa wb
    · exact (varSortApart_conv hE hp.ctx.wf hv hp.tra hp.trb hxy).elim
    · exact hS.otherConvPKV hwa hwb hp hxy hnp hsp hne hnc hab hv hna hnb

/-- `NeqStepsPKV` is weaker than `NeqStepsPK`. -/
theorem neqStepsPKV_of_K {B : CBinds ζ} {env : ConLeche.Env} (hS : NeqStepsPK E B env) :
    NeqStepsPKV E B env :=
  ⟨hS.constInjInd, hS.constLvInj, fun hwa hwb hp hxy hnp hsp hne hnc hab _ hna hnb =>
    hS.otherConvPC hwa hwb hp hxy hnp hsp hne hnc hab hna hnb⟩

/-- **The `false` direction at closed levels from `NeqStepsPKV`**: the open steps are the
strengthening of `≡`, the open recursor steps, the non-rigid constant heads and the weak-head
forms other than sorts, Π-types, λ-terms, free-variable spines, rigid-constant spines and a
free-variable spine against a sort or a Π-type. -/
theorem isDefEqCore_false_sound_closedKV {B : CBinds ζ} {env : ConLeche.Env} (hE : EnvWF E)
    (hN : NFASigs ζ) (hR : IndRecrValid E)
    (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
    (hSt : StrengthenDefeq E) (hF : Faithful B env)
    (hEC : EnvCorr E B (.ofNames []) env) (hO : Open E B (.ofNames []) env)
    (hK : NeqStepsPKV E B env) {d : Nat} {a b : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d} (hp : BridgePair E B (.ofNames []) Γ tys a b x y A)
    (hD : AlgNeqP env d a b) : ∀ A', ¬ E[Γ] ⊢ x ≡ y : A' :=
  isDefEqCore_false_sound_closedK hE hN hR hns hSt hF hEC hO (neqStepsPK_of_KV hE hK) hp hD

end NaturalModel.Norm
