module

public import MetaleanExt.StructSemantics.LamTele

/-!
# Generic facts on telescopes

`appChain_append`, `pi_sem` (the value of a `Π` over a semantically typed telescope is a type of
the level of its typing), `ctxVal_ofTypes`, `semTele_ofTypes`.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat}

/-- Application to a concatenation. -/
theorem appChain_append {m : Nat} (g : M.Obj) (a : Fin m → M.Obj) :
    ∀ {k : Nat} (b : Fin k → M.Obj), appChain g (Fin.append a b) = appChain (appChain g a) b
  | 0, b => by rw [fin_append_zero]; rfl
  | k + 1, b => by
    rw [fin_append_init_snoc]
    change M.app (appChain g (Fin.init (Fin.snoc (α := fun _ => M.Obj) (Fin.append a (Fin.init b))
      (b (Fin.last k))))) (Fin.snoc (α := fun _ => M.Obj) (Fin.append a (Fin.init b))
      (b (Fin.last k)) (Fin.last _)) = M.app (appChain (appChain g a) (Fin.init b)) (b (Fin.last k))
    rw [Fin.init_snoc, appChain_append g a (Fin.init b)]
    rw [show Fin.snoc (α := fun _ => M.Obj) (Fin.append a (Fin.init b)) (b (Fin.last k))
      (Fin.last _) = b (Fin.last k) from Fin.snoc_last (α := fun _ => M.Obj) _ _]

/-- **The value of a `Π` over a semantically typed telescope** is a type of the level of its
typing. -/
theorem pi_sem (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ)
    {T : Expr ζ ℓ (n + k)} {u : Level ℓ} (hT : E[Γ ++ Δ] ⊢ T : .sort u)
    (hTsem : ∀ δ, CtxVal E M H ν (Γ ++ Δ) δ → ∃ c, den E M H ν (Γ ++ Δ) T δ = M.tyVal ⟨u.eval ν, c⟩) :
    ∃ u' : Level ℓ, E[Γ] ⊢ Ctx.pi T Δ : .sort u' ∧
      ∀ γ, CtxVal E M H ν Γ γ → ∃ c, den E M H ν Γ (Ctx.pi T Δ) γ = M.tyVal ⟨u'.eval ν, c⟩ := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => exact ⟨u, hT, hTsem⟩
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ hT hTsem
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    exact ih hΓΔ' hsem' (.forallEDF hA hT hT) (forallE_sem hE hΓΔ hT hAsem)

/-- **Valuations of a telescope of types over a fixed context.** -/
theorem ctxVal_ofTypes (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    ∀ {k : Nat} (ts : Fin k → Expr ζ ℓ n), (∀ i, ∃ l, E[Γ] ⊢ ts i : .sort l) →
      ∀ (γ : Fin n → M.Obj) (v : Fin k → M.Obj),
        CtxVal E M H ν (Γ ++ Ctx.ofTypes ts) (Fin.append γ v) ↔
          CtxVal E M H ν Γ γ ∧ ∀ i, M.Mem (v i) (M.decode (den E M H ν Γ (ts i) γ))
  | 0, _, _, γ, v => by
    rw [fin_append_zero]
    exact ⟨fun h => ⟨h, fun i => i.elim0⟩, fun h => h.1⟩
  | k + 1, ts, hts, γ, v => by
    have hih := ctxVal_ofTypes hE hΓ (fun i => ts i.castSucc) (fun i => hts i.castSucc) γ
      (Fin.init v)
    have hX : E[Γ ++ Ctx.ofTypes fun i => ts i.castSucc] ⊢ ok :=
      TeleWF.appendCtxWF (TeleWF.ofTypes (P := fun _ => True) fun i =>
        ⟨(hts i.castSucc).choose, trivial, (hts i.castSucc).choose_spec⟩) hΓ
    obtain ⟨l, hl⟩ := hts (Fin.last k)
    have hw := den_wkN (M := M) (H := H) (ν := ν) hE hl γ _ hX (Fin.init v)
    rw [fin_append_init_snoc]
    change (CtxVal E M H ν (Γ ++ Ctx.ofTypes fun i => ts i.castSucc)
        (Fin.init (Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init v)) (v (Fin.last k)))) ∧
      M.Mem (Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init v)) (v (Fin.last k)) (Fin.last _))
        (M.decode (den E M H ν (Γ ++ Ctx.ofTypes fun i => ts i.castSucc) ((ts (Fin.last k)).wkN k)
          (Fin.init (Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init v))
            (v (Fin.last k))))))) ↔ _
    rw [Fin.init_snoc, show Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init v))
      (v (Fin.last k)) (Fin.last _) = v (Fin.last k) from Fin.snoc_last (α := fun _ => M.Obj) _ _,
      hw, hih]
    constructor
    · rintro ⟨⟨hγ, h1⟩, h2⟩
      refine ⟨hγ, fun i => ?_⟩
      cases i using Fin.lastCases with
      | last => exact h2
      | cast j => exact h1 j
    · rintro ⟨hγ, h⟩
      exact ⟨⟨hγ, fun j => h j.castSucc⟩, h (Fin.last k)⟩

/-- **Semantic typing of a telescope of types over a fixed context.** -/
theorem semTele_ofTypes (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    ∀ {k : Nat} (ts : Fin k → Expr ζ ℓ n), (∀ i, ∃ l, E[Γ] ⊢ ts i : .sort l ∧
      ∀ γ, CtxVal E M H ν Γ γ → ∃ c, den E M H ν Γ (ts i) γ = M.tyVal ⟨l.eval ν, c⟩) →
      SemTele E M H ν Γ (Ctx.ofTypes ts)
  | 0, _, _ => trivial
  | k + 1, ts, hts => by
    show SemTele E M H ν Γ ((Ctx.ofTypes fun i => ts i.castSucc).snoc ((ts (Fin.last k)).wkN k))
    have hX : E[Γ ++ Ctx.ofTypes fun i => ts i.castSucc] ⊢ ok :=
      TeleWF.appendCtxWF (TeleWF.ofTypes (P := fun _ => True) fun i =>
        ⟨(hts i.castSucc).choose, trivial, (hts i.castSucc).choose_spec.1⟩) hΓ
    obtain ⟨l, hl, hlsem⟩ := hts (Fin.last k)
    refine ⟨semTele_ofTypes hE hΓ (fun i => ts i.castSucc) (fun i => hts i.castSucc), l,
      by simpa using hl.wkN (Δ := Ctx.ofTypes fun i => ts i.castSucc), fun δ hδ => ?_⟩
    rw [← Fin.append_castAdd_natAdd (f := δ)] at hδ ⊢
    rw [den_wkN hE hl _ _ hX]
    exact hlsem _ (ctxVal_append_left _ _ _ hδ)

/-- **The value of a term applied to the bound variables of a telescope.** -/
theorem den_applyBound (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) {T : Expr ζ ℓ (n + k)} {u : Level ℓ}
    (hT : E[Γ ++ Δ] ⊢ T : .sort u) {e : Expr ζ ℓ n} (he : E[Γ] ⊢ e : Ctx.pi T Δ)
    (γ : Fin n → M.Obj) (tv : Fin k → M.Obj) :
    den E M H ν (Γ ++ Δ) (e.applyBound k) (Fin.append γ tv) = appChain (den E M H ν Γ e γ) tv := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => rw [fin_append_zero]; rfl
  | snoc k Δ A ih =>
    rw [Tele.append_snoc] at hΓΔ hT
    obtain ⟨hΓΔ', lA, hA⟩ : E[Γ ++ Δ] ⊢ ok ∧ ∃ lA, E[Γ ++ Δ] ⊢ A : .sort lA := by
      cases hΓΔ with
      | snoc h1 h2 => exact ⟨h1, h2⟩
    have hT' : E[Γ ++ Δ] ⊢ Expr.forallE A T : .sort (.imax lA u) := .forallEDF hA hT hT
    have hap := Ctx.pi_applyBound hΓΔ' he
    rw [fin_append_init_snoc]
    change den E M H ν ((Γ ++ Δ).snoc A) (.app (e.applyBound k).wk (.var (Fin.last (n + k))))
      (Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init tv)) (tv (Fin.last k))) =
      M.app (appChain (den E M H ν Γ e γ) (Fin.init tv)) (tv (Fin.last k))
    rw [den_app, den_var, den_wk hE hΓΔ' ⟨lA, hA⟩ hap, ih hΓΔ' hT' he,
      show Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init tv)) (tv (Fin.last k))
        (Fin.last (n + k)) = tv (Fin.last k) from Fin.snoc_last (α := fun _ => M.Obj) _ _]

/-- **Soundness under weakening past a telescope.** -/
theorem sound_wkN (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e t : Expr ζ ℓ n}
    (he : E[Γ] ⊢ e : t) (ih : Sound E M H ν Γ e e t) {k : Nat} (Δ : Ctx ζ ℓ n (n + k))
    (hΓΔ : E[Γ ++ Δ] ⊢ ok) : Sound E M H ν (Γ ++ Δ) (e.wkN k) (e.wkN k) (t.wkN k) := by
  intro δ hδ
  rw [← Fin.append_castAdd_natAdd (f := δ)] at hδ ⊢
  have hγ := ctxVal_append_left _ _ _ hδ
  obtain ⟨lt, ht⟩ := Defeq.regular he
  refine ⟨rfl, ?_⟩
  rw [den_wkN hE he _ _ hΓΔ, den_wkN hE ht _ _ hΓΔ]
  exact (ih _ hγ).2

/-- **`β` for an abstraction over a telescope** of a term with values in its type. -/
theorem appChain_den_lam (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ)
    {e T : Expr ζ ℓ (n + k)} {u : Level ℓ} (he : E[Γ ++ Δ] ⊢ e : T) (hT : E[Γ ++ Δ] ⊢ T : .sort u)
    (hmem : ∀ δ, CtxVal E M H ν (Γ ++ Δ) δ →
      M.Mem (den E M H ν (Γ ++ Δ) e δ) ⟨u.eval ν, M.decodeAt _ (den E M H ν (Γ ++ Δ) T δ)⟩)
    (γ : Fin n → M.Obj) (tv : Fin k → M.Obj) (htv : CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv)) :
    appChain (den E M H ν Γ (Ctx.lam e Δ) γ) tv = den E M H ν (Γ ++ Δ) e (Fin.append γ tv) := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => rw [fin_append_zero]; rfl
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ he hT hmem htv
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    have he' : E[Γ ++ Δ] ⊢ Expr.lam A e : .forallE A T := .lamDF hA hT hT he he
    have hT' : E[Γ ++ Δ] ⊢ Expr.forallE A T : .sort (.imax lA u) := .forallEDF hA hT hT
    have hbody : ∀ δ, CtxVal E M H ν (Γ ++ Δ) δ → ∀ x,
        M.Mem (den E M H ν ((Γ ++ Δ).snoc A) e
          (Fin.snoc (α := fun _ => M.Obj) δ (M.enc (M.decode (den E M H ν (Γ ++ Δ) A δ)) x)))
          ⟨u.eval ν, M.decodeAt _ (den E M H ν ((Γ ++ Δ).snoc A) T
            (Fin.snoc (α := fun _ => M.Obj) δ (M.enc (M.decode (den E M H ν (Γ ++ Δ) A δ)) x)))⟩ :=
      fun δ hδ x => hmem _ ⟨by simpa using hδ, by simpa using ⟨x, rfl⟩⟩
    have hmem' : ∀ δ, CtxVal E M H ν (Γ ++ Δ) δ →
        M.Mem (den E M H ν (Γ ++ Δ) (.lam A e) δ)
          ⟨(Level.imax lA u).eval ν, M.decodeAt _ (den E M H ν (Γ ++ Δ) (.forallE A T) δ)⟩ := by
      intro δ hδ
      rw [den_lam_eq hE hΓΔ he hT, den_forallE_eq hE hΓΔ hT]
      have hlv : (M.piTy (M.decode (den E M H ν (Γ ++ Δ) A δ)) (u.eval ν) fun x =>
          M.decodeAt _ (den E M H ν ((Γ ++ Δ).snoc A) T
            (Fin.snoc (α := fun _ => M.Obj) δ (M.enc (M.decode (den E M H ν (Γ ++ Δ) A δ)) x)))).1 =
          (Level.imax lA u).eval ν := by
        obtain ⟨cA, hcA⟩ := hAsem δ hδ
        unfold ModelCore.piTy
        rw [hcA, M.decode_tyVal, Level.eval_imax]
      rw [ty_decodeAt _ hlv]
      exact M.lam_mem _ _ fun x => hbody δ hδ x
    rw [fin_append_init_snoc] at htv ⊢
    obtain ⟨htv', hlast⟩ := htv
    simp only [Fin.init_snoc, Fin.snoc_last] at htv' hlast
    change M.app (appChain (den E M H ν Γ (Ctx.lam (.lam A e) Δ) γ) (Fin.init tv)) (tv (Fin.last k)) = _
    rw [ih hΓΔ' hsem' he' hT' hmem' (Fin.init tv) htv', den_lam_eq hE hΓΔ he hT]
    obtain ⟨x, hx⟩ := hlast
    rw [← hx, M.beta _ _ x (hbody _ htv')]
    rfl

/-- **The types of a semantically typed telescope**, read in the extended context, are types of
their level. -/
theorem semTele_get (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ) (i : Fin k) :
    ∃ u : Level ℓ, E[Γ ++ Δ] ⊢ (Γ ++ Δ).get (Fin.natAdd n i) : .sort u ∧
      ∀ δ, CtxVal E M H ν (Γ ++ Δ) δ →
        ∃ c, den E M H ν (Γ ++ Δ) ((Γ ++ Δ).get (Fin.natAdd n i)) δ = M.tyVal ⟨u.eval ν, c⟩ := by
  induction Δ using Tele.addInduction with
  | nil => exact i.elim0
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ ⊢
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    have F := substFacts (M := M) (H := H) (ν := ν) hE
    cases i using Fin.lastCases with
    | last =>
      rw [show Fin.natAdd n (Fin.last k) = Fin.last (n + k) from Fin.ext rfl, Ctx.get_last]
      refine ⟨lA, hA.wkN (Δ := (Tele.nil : Ctx ζ ℓ _ _).snoc A), fun δ hδ => ?_⟩
      rw [← Fin.snoc_init_self δ] at hδ ⊢
      obtain ⟨hδ', -⟩ := ctxVal_init.1 hδ
      rw [F.wk hΓΔ' ⟨lA, hA⟩ hA]
      exact hAsem _ hδ'
    | cast i =>
      obtain ⟨u, hu, husem⟩ := ih hΓΔ' hsem' i
      rw [show Fin.natAdd n i.castSucc = (Fin.natAdd n i).castSucc from Fin.ext rfl,
        (Γ ++ Δ).get_snoc A (Fin.natAdd n i).castSucc (Nat.ne_of_lt (Fin.natAdd n i).isLt)]
      simp only [Fin.castLT_castSucc]
      refine ⟨u, hu.wkN (Δ := (Tele.nil : Ctx ζ ℓ _ _).snoc A), fun δ hδ => ?_⟩
      rw [← Fin.snoc_init_self δ] at hδ ⊢
      obtain ⟨hδ', -⟩ := ctxVal_init.1 hδ
      rw [F.wk hΓΔ' ⟨lA, hA⟩ hu]
      exact husem _ hδ'

/-- **`β` for an abstraction of a variable of a telescope.** -/
theorem appChain_den_lam_var (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ) (i : Fin k)
    (γ : Fin n → M.Obj) (tv : Fin k → M.Obj) (htv : CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv)) :
    appChain (den E M H ν Γ (Ctx.lam (.var (Fin.natAdd n i)) Δ) γ) tv = tv i := by
  obtain ⟨u, hu, husem⟩ := semTele_get hE Δ hΓΔ hsem i
  have F := substFacts (M := M) (H := H) (ν := ν) hE
  rw [appChain_den_lam hE Δ hΓΔ hsem (hΓΔ.var _) hu (fun δ hδ => ?_) γ tv htv, den_var,
    Fin.append_right]
  obtain ⟨c, hc⟩ := husem δ hδ
  have h := ctxVal_get F hΓΔ hδ (Fin.natAdd n i)
  rw [hc, M.decode_tyVal] at h
  rw [den_var, hc, M.decodeAt_tyVal']
  exact h

end Metalean.StructSemantics
