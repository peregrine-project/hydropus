module

public import MetaleanExt.StructSemantics.Constants

/-!
# Extension of the environment along a prefix

`HeadSem.ExtendsP pre H₀ H`: `H` agrees with `H₀` on the heads of the prefix. `den_map`: a term
typed in `E₀` has the same value in every extension `E` of `E₀`, by induction on the prefix from
`den_snoc`.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

open CategoryTheory

variable {M : StructModel.{w}}

/-- The head semantics of `ζ` read on the old heads of `ζ.snoc sig`. -/
def HeadSem.restrict {ζ : Sigs} {sig : Sig} (H : HeadSem (ζ.snoc sig) M) : HeadSem ζ M where
  const η := H.const η.there
  ind η := H.ind η.there
  ctor η := H.ctor η.there
  recr η := H.recr η.there
  quot η := H.quot η.there
  quotMk η := H.quotMk η.there
  quotLift η := H.quotLift η.there
  quotInd η := H.quotInd η.there

theorem HeadSem.extends_restrict {ζ : Sigs} {sig : Sig} (H : HeadSem (ζ.snoc sig) M) :
    H.restrict.Extends H :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

/-- `H` agrees with `H₀` on the heads of the prefix `pre`. -/
structure HeadSem.ExtendsP {ζ₀ ζ : Sigs} (pre : ζ₀ ⟶ ζ) (H₀ : HeadSem ζ₀ M) (H : HeadSem ζ M) :
    Prop where
  const : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₀ (.const kind nl)),
    H.const (η.map pre) = H₀.const η
  ind : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)), H.ind (η.map pre) = H₀.ind η
  ctor : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)), H.ctor (η.map pre) = H₀.ctor η
  recr : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)), H.recr (η.map pre) = H₀.recr η
  quot : ∀ η : Head ζ₀ .quot, H.quot (η.map pre) = H₀.quot η
  quotMk : ∀ η : Head ζ₀ .quot, H.quotMk (η.map pre) = H₀.quotMk η
  quotLift : ∀ η : Head ζ₀ .quot, H.quotLift (η.map pre) = H₀.quotLift η
  quotInd : ∀ η : Head ζ₀ .quot, H.quotInd (η.map pre) = H₀.quotInd η

namespace HeadSem.ExtendsP

variable {ζ₀ ζ : Sigs}

theorem refl (H : HeadSem ζ M) : ExtendsP (𝟙 ζ) H H :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

theorem step {sig : Sig} {pre : ζ₀ ⟶ ζ} {H₀ : HeadSem ζ₀ M} {H : HeadSem ζ M}
    {H₂ : HeadSem (ζ.snoc sig) M} (h : ExtendsP pre H₀ H) (X : H.Extends H₂) :
    ExtendsP (Sigs.Prefix.step pre) H₀ H₂ where
  const η := (X.const _).trans (h.const η)
  ind η := (X.ind _).trans (h.ind η)
  ctor η := (X.ctor _).trans (h.ctor η)
  recr η := (X.recr _).trans (h.recr η)
  quot η := (X.quot _).trans (h.quot η)
  quotMk η := (X.quotMk _).trans (h.quotMk η)
  quotLift η := (X.quotLift _).trans (h.quotLift η)
  quotInd η := (X.quotInd _).trans (h.quotInd η)

theorem restrict {sig : Sig} {pre : ζ₀ ⟶ ζ} {H₀ : HeadSem ζ₀ M} {H : HeadSem (ζ.snoc sig) M}
    (h : ExtendsP (Sigs.Prefix.step pre) H₀ H) : ExtendsP pre H₀ H.restrict :=
  ⟨h.const, h.ind, h.ctor, h.recr, h.quot, h.quotMk, h.quotLift, h.quotInd⟩

end HeadSem.ExtendsP

theorem Expr.map_step {ζ₀ ζ : Sigs} {sig : Sig} {ℓ n : Nat} (pre : ζ₀ ⟶ ζ) (e : Expr ζ₀ ℓ n) :
    e.map (Sigs.Prefix.step pre : ζ₀ ⟶ ζ.snoc sig) = (e.map pre).map stepP :=
  (Expr.functor ℓ n).map_comp_apply pre (stepP (sig := sig)) e

theorem Ctx.map_step {ζ₀ ζ : Sigs} {sig : Sig} {ℓ a b : Nat} (pre : ζ₀ ⟶ ζ) (Γ : Ctx ζ₀ ℓ a b) :
    Γ.map (Sigs.Prefix.step pre : ζ₀ ⟶ ζ.snoc sig) = (Γ.map pre).map stepP :=
  (Ctx.functor ℓ a b).map_comp_apply pre (stepP (sig := sig)) Γ

theorem Expr.map_refl {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) : e.map (𝟙 ζ) = e :=
  (Expr.functor ℓ n).map_id_apply _ e

theorem Ctx.map_refl {ζ : Sigs} {ℓ a b : Nat} (Γ : Ctx ζ ℓ a b) : Γ.map (𝟙 ζ) = Γ :=
  (Ctx.functor ℓ a b).map_id_apply _ Γ

/-- **Extension of the environment along a prefix.** -/
theorem den_map {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ} (pre : E₀.as ⟶ E.as)
    {H₀ : HeadSem ζ₀ M} {H : HeadSem ζ M} (hX : H₀.ExtendsP pre.sigs H) (hE : EnvWF E)
    {ℓ : Nat} {ν : Param ℓ → Nat} {n : Nat} {Γ : Ctx ζ₀ ℓ 0 n} (hΓ : E₀[Γ] ⊢ ok)
    {e t : Expr ζ₀ ℓ n} (he : E₀[Γ] ⊢ e : t) (γ : Fin n → M.Obj) :
    den E M H ν (Γ.map pre.sigs) (e.map pre.sigs) γ = den E₀ M H₀ ν Γ e γ := by
  induction pre with
  | refl =>
    have hH : H = H₀ := by
      obtain ⟨c, i, k, r, q, qm, ql, qi⟩ := H
      obtain ⟨c', i', k', r', q', qm', ql', qi'⟩ := H₀
      obtain ⟨hc, hi, hk, hr, hq, hqm, hql, hqi⟩ := hX
      have e1 : @c = @c' := by funext kind nl η; exact hc η
      have e2 : @i = @i' := by funext ι η; exact hi η
      have e3 : @k = @k' := by funext ι η; exact hk η
      have e4 : @r = @r' := by funext ι η; exact hr η
      have e5 : q = q' := by funext η; exact hq η
      have e6 : qm = qm' := by funext η; exact hqm η
      have e7 : ql = ql' := by funext η; exact hql η
      have e8 : qi = qi' := by funext η; exact hqi η
      subst e1 e2 e3 e4 e5 e6 e7 e8
      rfl
    subst hH
    exact congrArg₂ (fun Γ e => den _ M H ν Γ e γ) (Ctx.map_refl Γ) (Expr.map_refl e)
  | @step ζ' sig _ E' entry pre' ih =>
    have hE' : EnvWF E' := envWF_of_snoc hE
    have h₁ := ih hX.restrict hE' hΓ he
    have hty := Defeq.map pre' he
    have hΓ' := CtxWF.map pre' hΓ
    have h₂ := den_snoc (ν := ν) hE H.extends_restrict hΓ' hty γ
    change den (E'.snoc entry) M H ν (Γ.map (Sigs.Prefix.step pre'.sigs))
      (e.map (Sigs.Prefix.step pre'.sigs)) γ = _
    rw [Ctx.map_step, Expr.map_step, h₂, h₁]

end Metalean.StructSemantics
