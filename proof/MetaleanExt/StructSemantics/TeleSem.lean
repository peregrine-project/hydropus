module

public import MetaleanExt.StructSemantics.CtxSubst
public import Metalean.Typing.Telescope
public import MetaleanExt.StructSemantics.QuotSound
public import MetaleanExt.StructSemantics.IndInterp
public import MetaleanExt.StructSemantics.IndClassical

/-!
# Telescopes

`den_wkN`: a term weakened past a telescope has its value at the restriction of the valuation.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat}

/-- **Weakening past a telescope.** -/
theorem den_wkN (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e t : Expr ζ ℓ n}
    (he : E[Γ] ⊢ e : t) (γ : Fin n → M.Obj) {k : Nat} (Δ : Ctx ζ ℓ n (n + k)) :
    E[Γ ++ Δ] ⊢ ok → ∀ δ : Fin k → M.Obj,
      den E M H ν (Γ ++ Δ) (e.wkN k) (Fin.append γ δ) = den E M H ν Γ e γ := by
  have F : SubstFacts E M H ν := substFacts hE
  induction Δ using Tele.addInduction with
  | nil =>
    intro _ δ
    have hδ : Fin.append γ δ = γ := by
      funext i
      simp [Fin.append, Fin.addCases, Fin.castLT]
    rw [hδ]
    rfl
  | snoc k Δ s ih =>
    intro hΔ δ
    rw [Tele.append_snoc] at hΔ ⊢
    obtain ⟨hΓΔ, hs⟩ : E[Γ ++ Δ] ⊢ ok ∧ E[Γ ++ Δ] ⊢ s typ := by cases hΔ; constructor <;> assumption
    have hδ : Fin.append γ δ = Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init δ))
        (δ (Fin.last k)) := by
      conv_rhs => rw [← Fin.append_snoc, Fin.snoc_init_self]
    rw [hδ]
    change den E M H ν ((Γ ++ Δ).snoc s) (e.wkN k).wk _ = _
    rw [F.wk hΓΔ hs (Defeq.wkN (Δ := Δ) he), ih hΓΔ]

theorem liftN_natAdd {m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ (k : Nat) (i : Fin k), σ.liftN k (Fin.natAdd m i) = .var (Fin.natAdd n i)
  | 0, i => i.elim0
  | k + 1, i => by
    cases i using Fin.lastCases with
    | last => exact Subst.liftN_last σ k
    | cast j =>
      have h1 : Fin.natAdd m j.castSucc = (Fin.natAdd m j).castSucc := Fin.ext rfl
      rw [h1, Subst.liftN, Subst.lift_castSucc, liftN_natAdd σ k j]
      simp [Expr.wk, Expr.wkFrom]

/-- **Substitution under a telescope.** -/
theorem den_subst_liftN (hE : EnvWF E) {m n : Nat} {Θ : Ctx ζ ℓ 0 m} {Γ : Ctx ζ ℓ 0 n}
    (hΘ : E[Θ] ⊢ ok) {σ : Subst ζ ℓ m n} (hσ : E[Γ] ⊢ σ ⊣ Θ) {k : Nat}
    {P : Level ℓ → Prop} {Δ : Ctx ζ ℓ m (m + k)} (hΔ : TeleWF E P Θ Δ)
    (hΓΔ : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok) {e t : Expr ζ ℓ (m + k)} (he : E[Θ ++ Δ] ⊢ e : t)
    (γ : Fin n → M.Obj) (tv : Fin k → M.Obj) :
    den E M H ν (Γ ++ Ctx.substN σ k Δ) (e.subst (σ.liftN k)) (Fin.append γ tv) =
      den E M H ν (Θ ++ Δ) e (Fin.append (fun v => den E M H ν Γ (σ v) γ) tv) := by
  rw [den_subst hE (TeleWF.appendCtxWF hΔ hΘ) hΓΔ (SubstEq.liftN hΔ hσ) he]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left v =>
    rw [Subst.liftN_castAdd, Fin.append_left]
    exact den_wkN hE (hσ v).left γ _ hΓΔ tv
  | right i =>
    rw [liftN_natAdd, den_var, Fin.append_right, Fin.append_right]

/-- **Valuations of a substituted telescope.** -/
theorem ctxVal_substN (hE : EnvWF E) {m n : Nat} {Θ : Ctx ζ ℓ 0 m} {Γ : Ctx ζ ℓ 0 n}
    (hΘ : E[Θ] ⊢ ok) {σ : Subst ζ ℓ m n} (hσ : E[Γ] ⊢ σ ⊣ Θ) {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν Γ γ) (hσγ : CtxVal E M H ν Θ fun v => den E M H ν Γ (σ v) γ)
    {k : Nat} {P : Level ℓ → Prop} (Δ : Ctx ζ ℓ m (m + k)) (hΔ : TeleWF E P Θ Δ)
    (hΓΔ : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok) (tv : Fin k → M.Obj) :
    CtxVal E M H ν (Γ ++ Ctx.substN σ k Δ) (Fin.append γ tv) ↔
      CtxVal E M H ν (Θ ++ Δ) (Fin.append (fun v => den E M H ν Γ (σ v) γ) tv) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have h1 : Fin.append γ tv = γ := by funext i; simp [Fin.append, Fin.addCases, Fin.castLT]
    have h2 : Fin.append (fun v => den E M H ν Γ (σ v) γ) tv = fun v => den E M H ν Γ (σ v) γ := by
      funext i; simp [Fin.append, Fin.addCases, Fin.castLT]
    rw [h1, h2]
    exact ⟨fun _ => hσγ, fun _ => hγ⟩
  | snoc k Δ t ih =>
    have .snoc hΔ' ⟨u, _, ht⟩ := hΔ
    have hsub : Ctx.substN σ (k + 1) (Δ.snoc t) =
        (Ctx.substN σ k Δ).snoc (t.subst (σ.liftN k)) := rfl
    rw [hsub, Tele.append_snoc] at hΓΔ ⊢
    rw [Tele.append_snoc]
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    have e1 : Fin.append γ tv = Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init tv))
        (tv (Fin.last k)) := by
      conv_lhs => rw [← Fin.snoc_init_self tv, Fin.append_snoc]
    have e2 : Fin.append (fun v => den E M H ν Γ (σ v) γ) tv =
        Fin.snoc (α := fun _ => M.Obj) (Fin.append (fun v => den E M H ν Γ (σ v) γ) (Fin.init tv))
          (tv (Fin.last k)) := by
      conv_lhs => rw [← Fin.snoc_init_self tv, Fin.append_snoc]
    rw [e1, e2]
    simp only [CtxVal, Fin.init_snoc, Fin.snoc_last]
    rw [ih hΔ' hΓΔ', den_subst_liftN hE hΘ hσ hΔ' hΓΔ' ht]

variable (E M H ν) in
/-- The entries of a telescope denote, at every valuation, types of the levels of their typings. -/
def SemTele {n : Nat} (Γ : Ctx ζ ℓ 0 n) : {b : Nat} → Ctx ζ ℓ n b → Prop
  | _, .nil => True
  | _, .snoc Δ A => SemTele Γ Δ ∧ ∃ lA : Level ℓ, E[Γ ++ Δ] ⊢ A : .sort lA ∧
      ∀ δ, CtxVal E M H ν (Γ ++ Δ) δ → ∃ c, den E M H ν (Γ ++ Δ) A δ = M.tyVal ⟨lA.eval ν, c⟩

/-- **Application of a member of a `Π`-telescope** to a valuation of the telescope. -/
theorem mem_appChain_pi (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ)
    {T : Expr ζ ℓ (n + k)} {u : Level ℓ} (hT : E[Γ ++ Δ] ⊢ T : .sort u)
    (hTsem : ∀ δ, CtxVal E M H ν (Γ ++ Δ) δ → ∃ c, den E M H ν (Γ ++ Δ) T δ = M.tyVal ⟨u.eval ν, c⟩)
    {γ : Fin n → M.Obj} {g : M.Obj} (hg : M.Mem g (M.decode (den E M H ν Γ (Ctx.pi T Δ) γ)))
    (tv : Fin k → M.Obj) (htv : CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv)) :
    M.Mem (appChain g tv) (M.decode (den E M H ν (Γ ++ Δ) T (Fin.append γ tv))) := by
  induction Δ using Tele.addInduction generalizing u with
  | nil =>
    have h1 : Fin.append γ tv = γ := by funext i; simp [Fin.append, Fin.addCases, Fin.castLT]
    rw [h1]
    exact hg
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ hT hTsem htv ⊢
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    have e1 : Fin.append γ tv = Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init tv))
        (tv (Fin.last k)) := by
      conv_lhs => rw [← Fin.snoc_init_self tv, Fin.append_snoc]
    rw [e1] at htv ⊢
    have htv0 := htv
    obtain ⟨htv', hlast⟩ := htv
    simp only [Fin.init_snoc, Fin.snoc_last] at htv' hlast
    have hT' : E[Γ ++ Δ] ⊢ Expr.forallE A T : .sort (.imax lA u) := .forallEDF hA hT hT
    have hT'sem : ∀ δ, CtxVal E M H ν (Γ ++ Δ) δ →
        ∃ c, den E M H ν (Γ ++ Δ) (.forallE A T) δ = M.tyVal ⟨(Level.imax lA u).eval ν, c⟩ := by
      intro δ hδ
      rw [den_forallE_eq hE hΓΔ hT]
      obtain ⟨cA, hcA⟩ := hAsem δ hδ
      have hl : (M.decode (den E M H ν (Γ ++ Δ) A δ)).1 = lA.eval ν := by
        rw [hcA, M.decode_tyVal]
      unfold ModelCore.piTy
      rw [Level.eval_imax, ← hl]
      exact ⟨_, rfl⟩
    have h1 := ih hΓΔ' hsem' hT' hT'sem hg (Fin.init tv) htv'
    have h2 := mem_app_forallE hE hΓΔ hT h1 rfl (M.toElt hlast)
    rw [M.enc_toElt] at h2
    change M.Mem (M.app (appChain g (Fin.init tv)) (tv (Fin.last k))) _
    obtain ⟨c, hc⟩ := hTsem _ htv0
    rw [hc, M.decode_tyVal]
    rw [hc, M.decodeAt_tyVal'] at h2
    exact h2

/-- A valuation of `Γ ++ Δ` restricts to a valuation of `Γ`. -/
theorem ctxVal_append_left {n : Nat} {Γ : Ctx ζ ℓ 0 n} (γ : Fin n → M.Obj) {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (tv : Fin k → M.Obj) :
    CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv) → CtxVal E M H ν Γ γ := by
  induction Δ using Tele.addInduction with
  | nil =>
    have h1 : Fin.append γ tv = γ := by funext i; simp [Fin.append, Fin.addCases, Fin.castLT]
    intro h; rw [h1] at h; exact h
  | snoc k Δ A ih =>
    intro h
    rw [Tele.append_snoc] at h
    have e1 : Fin.append γ tv = Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init tv))
        (tv (Fin.last k)) := by
      conv_lhs => rw [← Fin.snoc_init_self tv, Fin.append_snoc]
    rw [e1] at h
    obtain ⟨h', -⟩ := h
    simp only [Fin.init_snoc] at h'
    exact ih (Fin.init tv) h'

/-- Semantic typing of a typed telescope in a sound environment. -/
theorem semTele_of_sound (hE : EnvWF E) (HS : HeadSound E M H ν) {P : Level ℓ → Prop}
    {a : Nat} {Γ₀ : Ctx ζ ℓ 0 a} (hΓ₀ : E[Γ₀] ⊢ ok) :
    ∀ {b : Nat} {Δ : Ctx ζ ℓ a b}, TeleWF E P Γ₀ Δ → SemTele E M H ν Γ₀ Δ := by
  intro b Δ hWF
  induction hWF with
  | nil => trivial
  | snoc hΔ ht ih =>
    obtain ⟨u, -, ht⟩ := ht
    refine ⟨ih, u, ht, fun δ hδ => ?_⟩
    have hm := (soundness_env M H ν hE HS ht (TeleWF.appendCtxWF hΔ hΓ₀) δ hδ).2
    rw [den_sort] at hm
    exact mem_sortVal_iff.1 hm

/-- Semantic typing of a substituted telescope. -/
theorem semTele_substN (hE : EnvWF E) {m n : Nat} {Θ : Ctx ζ ℓ 0 m} {Γ : Ctx ζ ℓ 0 n}
    (hΘ : E[Θ] ⊢ ok) {σ : Subst ζ ℓ m n} (hσ : E[Γ] ⊢ σ ⊣ Θ)
    (hσval : ∀ γ, CtxVal E M H ν Γ γ → CtxVal E M H ν Θ fun v => den E M H ν Γ (σ v) γ)
    {k : Nat} {P : Level ℓ → Prop} (Δ : Ctx ζ ℓ m (m + k)) (hΔ : TeleWF E P Θ Δ)
    (hΓΔ : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok) (hsem : SemTele E M H ν Θ Δ) :
    SemTele E M H ν Γ (Ctx.substN σ k Δ) := by
  induction Δ using Tele.addInduction with
  | nil => trivial
  | snoc k Δ A ih =>
    have .snoc hΔ' ⟨_, _, _⟩ := hΔ
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    have hsub : Ctx.substN σ (k + 1) (Δ.snoc A) =
        (Ctx.substN σ k Δ).snoc (A.subst (σ.liftN k)) := rfl
    rw [hsub, Tele.append_snoc] at hΓΔ
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    rw [hsub]
    refine ⟨ih hΔ' hΓΔ' hsem', lA, hA.substitution (SubstEq.liftN hΔ' hσ), fun δ hδ => ?_⟩
    rw [← Fin.append_castAdd_natAdd (f := δ)] at hδ ⊢
    have hγ := ctxVal_append_left _ _ _ hδ
    rw [den_subst_liftN hE hΘ hσ hΔ' hΓΔ' hA]
    apply hAsem
    exact (ctxVal_substN hE hΘ hσ hγ (hσval _ hγ) Δ hΔ' hΓΔ' _).1 hδ

/-- Semantic typing of telescopes under level instantiation. -/
theorem semTele_instLevel (hE : EnvWF E) {ℓ' : Nat} (ls : Param ℓ → Level ℓ')
    (ν' : Param ℓ' → Nat) {P : Level ℓ → Prop} {a : Nat} {Γ' : Ctx ζ ℓ 0 a} (hΓ' : E[Γ'] ⊢ ok) :
    ∀ {b : Nat} {Δ : Ctx ζ ℓ a b}, TeleWF E P Γ' Δ →
      SemTele E M H (Level.eval ν' ∘ ls) Γ' Δ → SemTele E M H ν' (Γ'{ls}) (Δ{ls}) := by
  intro b Δ hWF
  induction hWF with
  | nil => intro _; trivial
  | @snoc b Δ A hΔ ht ih =>
    intro hsem
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    have hΓΔ : E[Γ' ++ Δ] ⊢ ok := TeleWF.appendCtxWF hΔ hΓ'
    refine ⟨ih hsem', lA{ls}, ?_, fun δ hδ => ?_⟩
    · have h := hA.instLevel ls
      rw [Ctx.instL_append] at h
      exact h
    · change CtxVal E M H ν' (Γ'{ls} ++ Δ{ls}) δ at hδ
      change ∃ c, den E M H ν' (Γ'{ls} ++ Δ{ls}) A{ls} δ = _
      rw [← Ctx.instL_append] at hδ ⊢
      rw [ctxVal_instLevel hE ls ν' hΓΔ] at hδ
      rw [den_instLevel M H ls ν' hE hΓΔ hA, Level.eval_inst]
      exact hAsem δ hδ

/-- Semantic typing of telescopes along a prefix of the environment. -/
theorem semTele_map {ζ₀ : Sigs} {E₀ : Env ζ₀} (pre : E₀.as ⟶ E.as) {H₀ : HeadSem ζ₀ M}
    (hX : H₀.ExtendsP pre.sigs H) (hE : EnvWF E) {P : Level ℓ → Prop} {a : Nat}
    {Γ₀ : Ctx ζ₀ ℓ 0 a} (hΓ₀ : E₀[Γ₀] ⊢ ok) :
    ∀ {b : Nat} {Δ : Ctx ζ₀ ℓ a b}, TeleWF E₀ P Γ₀ Δ →
      SemTele E₀ M H₀ ν Γ₀ Δ → SemTele E M H ν (Ctx.map pre.sigs Γ₀) (Ctx.map pre.sigs Δ) := by
  intro b Δ hWF
  induction hWF with
  | nil => intro _; trivial
  | @snoc b Δ A hΔ ht ih =>
    intro hsem
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    have hΓΔ : E₀[Γ₀ ++ Δ] ⊢ ok := TeleWF.appendCtxWF hΔ hΓ₀
    refine ⟨ih hsem', lA, ?_, fun δ hδ => ?_⟩
    · have h := Defeq.map pre hA
      rw [Ctx.map_append] at h
      exact h
    · change CtxVal E M H ν (Ctx.map pre.sigs Γ₀ ++ Ctx.map pre.sigs Δ) δ at hδ
      change ∃ c, den E M H ν (Ctx.map pre.sigs Γ₀ ++ Ctx.map pre.sigs Δ) (A.map pre.sigs) δ = _
      rw [← Ctx.map_append] at hδ ⊢
      rw [ctxVal_map pre hX hE hΓΔ] at hδ
      rw [den_map pre hX hE hΓΔ hA]
      exact hAsem δ hδ

end Metalean.StructSemantics
