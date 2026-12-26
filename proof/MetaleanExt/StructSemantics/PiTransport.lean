module

public import MetaleanExt.StructSemantics.LamTele

/-!
# Semantic `Π`-types over telescopes: comparison with `den` and transport

* `decode_den_pi`: the value of `Ctx.pi T Δ` decodes to `piLv` of the family of the values of `T`;
* `piLv_substN`: `piLv` along a substitution of the context of a telescope.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat}

/-- **The value of a `Π` over a telescope** is the semantic `Π`-type of the values of the
codomain. -/
theorem decode_den_pi (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ)
    {T : Expr ζ ℓ (n + k)} {u : Level ℓ} (hT : E[Γ ++ Δ] ⊢ T : .sort u)
    (hTsem : ∀ δ, CtxVal E M H ν (Γ ++ Δ) δ → ∃ c, den E M H ν (Γ ++ Δ) T δ = M.tyVal ⟨u.eval ν, c⟩)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) :
    M.decode (den E M H ν Γ (Ctx.pi T Δ) γ) =
      piLv E M H ν Γ Δ (u.eval ν) γ fun tv => M.decodeAt _ (den E M H ν (Γ ++ Δ) T (Fin.append γ tv)) := by
  induction Δ using Tele.addInduction generalizing u with
  | nil =>
    obtain ⟨c, hc⟩ := hTsem γ hγ
    have hc' : den E M H ν Γ T γ = M.tyVal ⟨u.eval ν, c⟩ := hc
    rw [piLv_nil, fin_append_zero]
    change M.decode (den E M H ν Γ T γ) = ⟨_, M.decodeAt _ (den E M H ν Γ T γ)⟩
    rw [hc', M.decode_tyVal, M.decodeAt_tyVal']
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ hT hTsem
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    have hT' : E[Γ ++ Δ] ⊢ Expr.forallE A T : .sort (.imax lA u) := .forallEDF hA hT hT
    change M.decode (den E M H ν Γ (Ctx.pi (.forallE A T) Δ) γ) = _
    rw [ih hΓΔ' hsem' hT' (forallE_sem hE hΓΔ hT hAsem), piLv_snoc, tyLevel_eq hE hΓΔ' hA,
      Level.eval_imax]
    congr 1
    funext tv
    rw [den_forallE_eq hE hΓΔ hT]
    congr 3
    funext x
    rw [Fin.append_snoc]
    rfl

/-- **`piLv` along a substitution** of the context of a telescope. -/
theorem piLv_substN (hE : EnvWF E) {m n : Nat} {Θ : Ctx ζ ℓ 0 m} {Γ : Ctx ζ ℓ 0 n}
    (hΘ : E[Θ] ⊢ ok) {σ : Subst ζ ℓ m n} (hσ : E[Γ] ⊢ σ ⊣ Θ) {k : Nat} {P : Level ℓ → Prop}
    (Δ : Ctx ζ ℓ m (m + k)) (hΔ : TeleWF E P Θ Δ) (hΓΔ : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok)
    (L : Nat) (γ : Fin n → M.Obj) (C : (Fin k → M.Obj) → M.U L) :
    piLv E M H ν Γ (Ctx.substN σ k Δ) L γ C =
      piLv E M H ν Θ Δ L (fun v => den E M H ν Γ (σ v) γ) C := by
  induction Δ using Tele.addInduction generalizing L with
  | nil => rfl
  | snoc k Δ A ih =>
    have .snoc hΔ' ⟨lA, _, hA⟩ := hΔ
    have hsub : Ctx.substN σ (k + 1) (Δ.snoc A) =
        (Ctx.substN σ k Δ).snoc (A.subst (σ.liftN k)) := rfl
    rw [hsub, Tele.append_snoc] at hΓΔ
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    have hA' : E[Γ ++ Ctx.substN σ k Δ] ⊢ A.subst (σ.liftN k) : .sort lA :=
      hA.substitution (SubstEq.liftN hΔ' hσ)
    rw [hsub, piLv_snoc, piLv_snoc, tyLevel_eq hE hΓΔ' hA',
      tyLevel_eq hE (TeleWF.appendCtxWF hΔ' hΘ) hA, ih hΔ' hΓΔ']
    congr 1
    funext tv
    rw [den_subst_liftN hE hΘ hσ hΔ' hΓΔ' hA]

/-- **`piLv` under level instantiation.** -/
theorem piLv_instLevel (hE : EnvWF E) {ℓ' : Nat} (ls : Param ℓ → Level ℓ')
    (ν' : Param ℓ' → Nat) {P : Level ℓ → Prop} {n : Nat} {Γ' : Ctx ζ ℓ 0 n} (hΓ' : E[Γ'] ⊢ ok)
    {k : Nat} (Δ : Ctx ζ ℓ n (n + k)) (hΔ : TeleWF E P Γ' Δ) (L : Nat) (γ : Fin n → M.Obj)
    (C : (Fin k → M.Obj) → M.U L) :
    piLv E M H ν' (Γ'{ls}) (Δ{ls}) L γ C = piLv E M H (Level.eval ν' ∘ ls) Γ' Δ L γ C := by
  induction Δ using Tele.addInduction generalizing L with
  | nil => rfl
  | snoc k Δ A ih =>
    have .snoc hΔ' ⟨lA, _, hA⟩ := hΔ
    have hΓΔ : E[Γ' ++ Δ] ⊢ ok := TeleWF.appendCtxWF hΔ' hΓ'
    have hA' : E[Γ'{ls} ++ Δ{ls}] ⊢ A{ls} : .sort lA{ls} := by
      have h := hA.instLevel ls
      rw [Ctx.instL_append] at h
      exact h
    have hΓΔ' : E[Γ'{ls} ++ Δ{ls}] ⊢ ok := by
      have h := CtxWF.instLevel ls hΓΔ
      rw [Ctx.instL_append] at h
      exact h
    change piLv E M H ν' (Γ'{ls}) ((Δ{ls}).snoc A{ls}) L γ C = _
    rw [piLv_snoc, piLv_snoc, tyLevel_eq hE hΓΔ' hA', tyLevel_eq hE hΓΔ hA, Level.eval_inst,
      ih hΔ']
    congr 1
    funext tv
    have hd : den E M H ν' (Γ'{ls} ++ Δ{ls}) A{ls} (Fin.append γ tv) =
        den E M H (Level.eval ν' ∘ ls) (Γ' ++ Δ) A (Fin.append γ tv) := by
      rw [← Ctx.instL_append]
      exact den_instLevel M H ls ν' hE hΓΔ hA _
    rw [hd]

/-- **`piLv` along a prefix of the environment.** -/
theorem piLv_map {ζ₀ : Sigs} {E₀ : Env ζ₀} (pre : E₀.as ⟶ E.as) {H₀ : HeadSem ζ₀ M}
    (hX : H₀.ExtendsP pre.sigs H) (hE : EnvWF E) (hE₀ : EnvWF E₀) {P : Level ℓ → Prop} {n : Nat}
    {Γ₀ : Ctx ζ₀ ℓ 0 n} (hΓ₀ : E₀[Γ₀] ⊢ ok) {k : Nat} (Δ : Ctx ζ₀ ℓ n (n + k))
    (hΔ : TeleWF E₀ P Γ₀ Δ) (L : Nat) (γ : Fin n → M.Obj) (C : (Fin k → M.Obj) → M.U L) :
    piLv E M H ν (Ctx.map pre.sigs Γ₀) (Ctx.map pre.sigs Δ) L γ C =
      piLv E₀ M H₀ ν Γ₀ Δ L γ C := by
  induction Δ using Tele.addInduction generalizing L with
  | nil => rfl
  | snoc k Δ A ih =>
    have .snoc hΔ' ⟨lA, _, hA⟩ := hΔ
    have hΓΔ : E₀[Γ₀ ++ Δ] ⊢ ok := TeleWF.appendCtxWF hΔ' hΓ₀
    have hA' : E[Ctx.map pre.sigs Γ₀ ++ Ctx.map pre.sigs Δ] ⊢ A.map pre.sigs : .sort lA := by
      have h := Defeq.map pre hA
      rw [Ctx.map_append] at h
      exact h
    have hΓΔ' : E[Ctx.map pre.sigs Γ₀ ++ Ctx.map pre.sigs Δ] ⊢ ok := by
      have h := CtxWF.map pre hΓΔ
      rw [Ctx.map_append] at h
      exact h
    change piLv E M H ν (Ctx.map pre.sigs Γ₀) ((Ctx.map pre.sigs Δ).snoc (A.map pre.sigs)) L γ C = _
    rw [piLv_snoc, piLv_snoc, tyLevel_eq hE hΓΔ' hA', tyLevel_eq hE₀ hΓΔ hA,
      ih hΔ']
    congr 1
    funext tv
    have hd : den E M H ν (Ctx.map pre.sigs Γ₀ ++ Ctx.map pre.sigs Δ) (A.map pre.sigs)
        (Fin.append γ tv) = den E₀ M H₀ ν (Γ₀ ++ Δ) A (Fin.append γ tv) := by
      rw [← Ctx.map_append]
      exact den_map pre hX hE hΓΔ hA _
    rw [hd]

/-! ## Abstractions over telescopes -/

/-- **The value of an abstraction over a telescope** is `lamLv` of the values of the body. -/
theorem den_lam_lamLv (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) {e T : Expr ζ ℓ (n + k)} {u : Level ℓ}
    (he : E[Γ ++ Δ] ⊢ e : T) (hT : E[Γ ++ Δ] ⊢ T : .sort u) (γ : Fin n → M.Obj) :
    den E M H ν Γ (Ctx.lam e Δ) γ =
      lamLv E M H ν Γ Δ (u.eval ν) γ fun tv => den E M H ν (Γ ++ Δ) e (Fin.append γ tv) := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => rw [lamLv_nil, fin_append_zero]; rfl
  | snoc k Δ A ih =>
    rw [Tele.append_snoc] at hΓΔ he hT
    obtain ⟨hΓΔ', lA, hA⟩ : E[Γ ++ Δ] ⊢ ok ∧ ∃ lA, E[Γ ++ Δ] ⊢ A : .sort lA := by
      cases hΓΔ with
      | snoc h1 h2 => exact ⟨h1, h2⟩
    have he' : E[Γ ++ Δ] ⊢ Expr.lam A e : .forallE A T := .lamDF hA hT hT he he
    have hT' : E[Γ ++ Δ] ⊢ Expr.forallE A T : .sort (.imax lA u) := .forallEDF hA hT hT
    change den E M H ν Γ (Ctx.lam (.lam A e) Δ) γ = _
    rw [ih hΓΔ' he' hT', lamLv_snoc, tyLevel_eq hE hΓΔ' hA, Level.eval_imax]
    congr 1
    funext tv
    rw [den_lam_eq hE hΓΔ he hT]
    congr 1
    funext x
    rw [Fin.append_snoc]
    rfl

/-- **`lamLv` along a substitution** of the context of a telescope. -/
theorem lamLv_substN (hE : EnvWF E) {m n : Nat} {Θ : Ctx ζ ℓ 0 m} {Γ : Ctx ζ ℓ 0 n}
    (hΘ : E[Θ] ⊢ ok) {σ : Subst ζ ℓ m n} (hσ : E[Γ] ⊢ σ ⊣ Θ) {k : Nat} {P : Level ℓ → Prop}
    (Δ : Ctx ζ ℓ m (m + k)) (hΔ : TeleWF E P Θ Δ) (hΓΔ : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok)
    (L : Nat) (γ : Fin n → M.Obj) (B : (Fin k → M.Obj) → M.Obj) :
    lamLv E M H ν Γ (Ctx.substN σ k Δ) L γ B =
      lamLv E M H ν Θ Δ L (fun v => den E M H ν Γ (σ v) γ) B := by
  induction Δ using Tele.addInduction generalizing L with
  | nil => rfl
  | snoc k Δ A ih =>
    have .snoc hΔ' ⟨lA, _, hA⟩ := hΔ
    have hsub : Ctx.substN σ (k + 1) (Δ.snoc A) =
        (Ctx.substN σ k Δ).snoc (A.subst (σ.liftN k)) := rfl
    rw [hsub, Tele.append_snoc] at hΓΔ
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    have hA' : E[Γ ++ Ctx.substN σ k Δ] ⊢ A.subst (σ.liftN k) : .sort lA :=
      hA.substitution (SubstEq.liftN hΔ' hσ)
    rw [hsub, lamLv_snoc, lamLv_snoc, tyLevel_eq hE hΓΔ' hA',
      tyLevel_eq hE (TeleWF.appendCtxWF hΔ' hΘ) hA, ih hΔ' hΓΔ']
    congr 1
    funext tv
    rw [den_subst_liftN hE hΘ hσ hΔ' hΓΔ' hA]

/-- **`lamLv` under level instantiation.** -/
theorem lamLv_instLevel (hE : EnvWF E) {ℓ' : Nat} (ls : Param ℓ → Level ℓ')
    (ν' : Param ℓ' → Nat) {P : Level ℓ → Prop} {n : Nat} {Γ' : Ctx ζ ℓ 0 n} (hΓ' : E[Γ'] ⊢ ok)
    {k : Nat} (Δ : Ctx ζ ℓ n (n + k)) (hΔ : TeleWF E P Γ' Δ) (L : Nat) (γ : Fin n → M.Obj)
    (B : (Fin k → M.Obj) → M.Obj) :
    lamLv E M H ν' (Γ'{ls}) (Δ{ls}) L γ B = lamLv E M H (Level.eval ν' ∘ ls) Γ' Δ L γ B := by
  induction Δ using Tele.addInduction generalizing L with
  | nil => rfl
  | snoc k Δ A ih =>
    have .snoc hΔ' ⟨lA, _, hA⟩ := hΔ
    have hΓΔ : E[Γ' ++ Δ] ⊢ ok := TeleWF.appendCtxWF hΔ' hΓ'
    have hA' : E[Γ'{ls} ++ Δ{ls}] ⊢ A{ls} : .sort lA{ls} := by
      have h := hA.instLevel ls
      rw [Ctx.instL_append] at h
      exact h
    have hΓΔ' : E[Γ'{ls} ++ Δ{ls}] ⊢ ok := by
      have h := CtxWF.instLevel ls hΓΔ
      rw [Ctx.instL_append] at h
      exact h
    change lamLv E M H ν' (Γ'{ls}) ((Δ{ls}).snoc A{ls}) L γ B = _
    rw [lamLv_snoc, lamLv_snoc, tyLevel_eq hE hΓΔ' hA', tyLevel_eq hE hΓΔ hA, Level.eval_inst,
      ih hΔ']
    congr 1
    funext tv
    have hd : den E M H ν' (Γ'{ls} ++ Δ{ls}) A{ls} (Fin.append γ tv) =
        den E M H (Level.eval ν' ∘ ls) (Γ' ++ Δ) A (Fin.append γ tv) := by
      rw [← Ctx.instL_append]
      exact den_instLevel M H ls ν' hE hΓΔ hA _
    rw [hd]

/-- **`lamLv` along a prefix of the environment.** -/
theorem lamLv_map {ζ₀ : Sigs} {E₀ : Env ζ₀} (pre : E₀.as ⟶ E.as) {H₀ : HeadSem ζ₀ M}
    (hX : H₀.ExtendsP pre.sigs H) (hE : EnvWF E) (hE₀ : EnvWF E₀) {P : Level ℓ → Prop} {n : Nat}
    {Γ₀ : Ctx ζ₀ ℓ 0 n} (hΓ₀ : E₀[Γ₀] ⊢ ok) {k : Nat} (Δ : Ctx ζ₀ ℓ n (n + k))
    (hΔ : TeleWF E₀ P Γ₀ Δ) (L : Nat) (γ : Fin n → M.Obj) (B : (Fin k → M.Obj) → M.Obj) :
    lamLv E M H ν (Ctx.map pre.sigs Γ₀) (Ctx.map pre.sigs Δ) L γ B =
      lamLv E₀ M H₀ ν Γ₀ Δ L γ B := by
  induction Δ using Tele.addInduction generalizing L with
  | nil => rfl
  | snoc k Δ A ih =>
    have .snoc hΔ' ⟨lA, _, hA⟩ := hΔ
    have hΓΔ : E₀[Γ₀ ++ Δ] ⊢ ok := TeleWF.appendCtxWF hΔ' hΓ₀
    have hA' : E[Ctx.map pre.sigs Γ₀ ++ Ctx.map pre.sigs Δ] ⊢ A.map pre.sigs : .sort lA := by
      have h := Defeq.map pre hA
      rw [Ctx.map_append] at h
      exact h
    have hΓΔ' : E[Ctx.map pre.sigs Γ₀ ++ Ctx.map pre.sigs Δ] ⊢ ok := by
      have h := CtxWF.map pre hΓΔ
      rw [Ctx.map_append] at h
      exact h
    change lamLv E M H ν (Ctx.map pre.sigs Γ₀) ((Ctx.map pre.sigs Δ).snoc (A.map pre.sigs)) L γ B = _
    rw [lamLv_snoc, lamLv_snoc, tyLevel_eq hE hΓΔ' hA', tyLevel_eq hE₀ hΓΔ hA, ih hΔ']
    congr 1
    funext tv
    have hd : den E M H ν (Ctx.map pre.sigs Γ₀ ++ Ctx.map pre.sigs Δ) (A.map pre.sigs)
        (Fin.append γ tv) = den E₀ M H₀ ν (Γ₀ ++ Δ) A (Fin.append γ tv) := by
      rw [← Ctx.map_append]
      exact den_map pre hX hE hΓΔ hA _
    rw [hd]

/-- **`lamLv` only looks at the body on valuations.** -/
theorem lamLv_congr {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat} (Δ : Ctx ζ ℓ n (n + k)) :
    ∀ {L : Nat} (γ : Fin n → M.Obj), CtxVal E M H ν Γ γ → ∀ {B B' : (Fin k → M.Obj) → M.Obj},
      (∀ tv, CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv) → B tv = B' tv) →
      lamLv E M H ν Γ Δ L γ B = lamLv E M H ν Γ Δ L γ B' := by
  induction Δ using Tele.addInduction with
  | nil => intro L γ hγ B B' h; exact h Fin.elim0 (by rw [fin_append_zero]; exact hγ)
  | snoc k Δ A ih =>
    intro L γ hγ B B' h
    rw [lamLv_snoc, lamLv_snoc]
    refine ih γ hγ fun tv htv => M.lam_congr _ _ fun x => h _ ?_
    rw [Tele.append_snoc, Fin.append_snoc]
    exact ⟨by simpa using htv, by simpa using ⟨x, rfl⟩⟩

end Metalean.StructSemantics
