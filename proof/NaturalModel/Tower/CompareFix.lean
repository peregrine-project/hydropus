import NaturalModel.Tower.CompareHeads

/-!
# `WellFounded.fix` respects the relation of the comparison

`constGood_fix`: a constant with the type of `WellFounded.fix`, whatever its definition, is good for
the comparison, when closed terms of the environment give the induction along `r` into propositions
(`indTy`) and the unfolding equation (`eqnTy`). These are the premises of the step
`Certd.snocWfFixDef`.

The induction runs along the relation of `r` in the tower. The set models only have to satisfy the
unfolding equation.

`RTat` is the relation of the comparison at one pair of valuations: the induction hypothesis speaks
of one valuation, not of all of them.
-/

set_option autoImplicit false

namespace NaturalModel.Tower.Cmp

open Metalean Metalean.StructSemantics
open NaturalModel.Struct3 (snd decode_of_typ ν0 AsmStruct)
open NaturalModel.Struct3.WfFix
open EraseProof.Test.NV1 (app_typed var_of_get)

universe u v w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {J : Type v} {N : J → StructModel.{w}}
  {H₁ : HeadSem ζ M} {H₂ : ∀ j, HeadSem ζ (N j)} {hull : Hull E N H₂}
  {S : AsmStruct M (cmpAlg.{u} hull.val)}

/-! ## The relation at one valuation -/

section at_

variable (H₁ hull S) in
/-- The value of `e` in the tower at `γ` and its values in the `N j` at `δ` are related. -/
def RTat {n : ℕ} (Γ : Ctx ζ 0 0 n) (γ : Fin n → M.Obj) (δ : Fin n → hull.Λ) (e T : Expr ζ 0 n) : Prop :=
  ∀ r, (∀ j, hull.val r j = den E (N j) (H₂ j) ν0 Γ e (fun i => hull.val (δ i) j)) →
    S.RelO (M.decode (den E M H₁ ν0 Γ T γ)) (den E M H₁ ν0 Γ e γ) r

variable {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {δ : Fin n → hull.Λ}

theorem rtat_congr {e₁ e₂ T : Expr ζ 0 n} (h₁ : den E M H₁ ν0 Γ e₁ γ = den E M H₁ ν0 Γ e₂ γ)
    (h₂ : ∀ j, den E (N j) (H₂ j) ν0 Γ e₁ (fun i => hull.val (δ i) j) =
      den E (N j) (H₂ j) ν0 Γ e₂ fun i => hull.val (δ i) j)
    (h : RTat H₁ hull S Γ γ δ e₂ T) : RTat H₁ hull S Γ γ δ e₁ T := by
  intro r hv
  rw [h₁]
  exact h r fun j => (hv j).trans (h₂ j)

theorem rtat_var (hr : RC E H₁ hull S Γ γ δ) (v : Fin n) {T : Expr ζ 0 n} (hT : Γ.get v = T) :
    RTat H₁ hull S Γ γ δ (.var v) T := by
  subst hT
  intro r hv
  simp only [den_var] at hv
  obtain rfl := hull.inj (funext hv)
  rw [den_var]
  exact hr.rel v

variable (hE : EnvWF E) (HS₁ : HeadSound E M H₁ ν0) (HS₂ : ∀ j, HeadSound E (N j) (H₂ j) ν0)
include hE HS₁ HS₂

/-- Application at one valuation, at a type of positive level. -/
theorem rtat_app (hΓ : E[Γ] ⊢ ok) {f a t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0}
    (hr : RC E H₁ hull S Γ γ δ) (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (hf : E[Γ] ⊢ f : .forallE t t') (ha : E[Γ] ⊢ a : t)
    (ihf : RTat H₁ hull S Γ γ δ f (.forallE t t')) (iha : RTat H₁ hull S Γ γ δ a t) :
    RTat H₁ hull S Γ γ δ (.app f a) (t'.inst a) := by
  intro r hv
  by_cases hl : l₂.eval ν0 = 0
  · exact rt_zero hE HS₁ hΓ (Defeq.appDF ht ht' hf ha (ht'.inst_congr ha)) (ht'.inst_congr ha) hl
      γ δ hr r hv
  have hΓt := hΓ.snoc ⟨_, ht⟩
  obtain ⟨rf, hrf⟩ := hull.den Γ f δ
  obtain ⟨ra, hra⟩ := hull.den Γ a δ
  have R := ihf rf hrf
  have Ra := iha ra hra
  have mf := (snd hE HS₁ hΓ hf hr.left).2
  have mf' := fun j => (snd hE (HS₂ j) hΓ hf (hr.right j)).2
  have ma' := fun j => (snd hE (HS₂ j) hΓ ha (hr.right j)).2
  obtain ⟨x, hx⟩ := S.relO_mem Ra
  simp only [den_forallE_eq hE hΓt ht', StructModel.decode_tyVal] at R mf mf'
  rw [← hx] at Ra
  have h := (relO_pi S hl mf).1 R x ra Ra
    (fun j => (domN_iff hl (hrf j ▸ mf' j)).2 (hra j ▸ ma' j)) r
    fun j => by rw [hv, den_app, hrf, hra]
  rw [den_app, (substFacts hE).inst hΓ ht' ha γ, ← hx,
    decode_of_typ hE HS₁ hΓt ht' (ctxVal_snoc hr.left x)]
  exact h

/-- Abstraction at one valuation. -/
theorem rtat_lam (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n} {e' t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0}
    (hr : RC E H₁ hull S Γ γ δ) (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (he' : E[Γ.snoc t] ⊢ e' : t')
    (ih : ∀ x a, RC E H₁ hull S (Γ.snoc t) (Fin.snoc (α := fun _ => M.Obj) γ x)
        (Fin.snoc (α := fun _ => hull.Λ) δ a) →
      RTat H₁ hull S (Γ.snoc t) (Fin.snoc (α := fun _ => M.Obj) γ x)
        (Fin.snoc (α := fun _ => hull.Λ) δ a) e' t') :
    RTat H₁ hull S Γ γ δ (.lam t e') (.forallE t t') := by
  intro r hv
  have hlam := Defeq.lamDF ht ht' ht' he' he'
  by_cases hl : l₂.eval ν0 = 0
  · exact rt_zero hE HS₁ hΓ hlam (Defeq.forallEDF ht ht' ht')
      (by rw [Level.eval_imax, hl, Nat.imax_zero_right]) γ δ hr r hv
  have hΓt := hΓ.snoc ⟨_, ht⟩
  have mf := (snd hE HS₁ hΓ hlam hr.left).2
  have mf' := fun j => (snd hE (HS₂ j) hΓ hlam (hr.right j)).2
  simp only [den_forallE_eq hE hΓt ht', StructModel.decode_tyVal] at mf mf' ⊢
  refine (relO_pi S hl mf).2 fun x a hx hd s hs => ?_
  have ma := fun j => (domN_iff hl (mf' j)).1 (hv j ▸ hd j)
  have hr' := hr.snoc hE hΓ ⟨_, ht⟩ hx ma
  have h := ih _ _ hr' s fun j => by
    rw [hs, hv, val_snoc]; exact app_den_lam hE (HS₂ j) hΓ ⟨_, ht⟩ he' (hr.right j) (ma j)
  rw [app_den_lam hE HS₁ hΓ ⟨_, ht⟩ he' hr.left ⟨x, rfl⟩,
    ← decode_of_typ hE HS₁ hΓt ht' (ctxVal_snoc hr.left x)]
  exact h

omit HS₁ HS₂ in
/-- Related valuations without the last variable. -/
theorem RC.init (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n} (ht : E[Γ] ⊢ t typ) {γ : Fin (n + 1) → M.Obj}
    {δ : Fin (n + 1) → hull.Λ} (h : RC E H₁ hull S (Γ.snoc t) γ δ) :
    RC E H₁ hull S Γ (Fin.init (α := fun _ => M.Obj) γ) (Fin.init (α := fun _ => hull.Λ) δ) := by
  refine ⟨h.left.1, fun j => (h.right j).1, fun v => ?_⟩
  have h1 := h.rel v.castSucc
  obtain ⟨u', hu'⟩ := CtxWF.get v hΓ
  rw [Γ.get_snoc t v.castSucc (Nat.ne_of_lt v.isLt)] at h1
  simp only [Fin.castLT_castSucc] at h1
  rw [← Fin.snoc_init_self γ, (substFacts hE).wk hΓ ht hu'] at h1
  simpa [Fin.init] using h1

/-- **A function is related as soon as its value at a new variable is.** -/
theorem rt_eta (hΓ : E[Γ] ⊢ ok) {f t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)}
    (hf : E[Γ] ⊢ f : .forallE t t')
    (h : RT H₁ hull S (Γ.snoc t) (.app f.wk (.var (Fin.last n))) t') :
    RT H₁ hull S Γ f (.forallE t t') := by
  obtain ⟨_, hP⟩ := hf.regular
  obtain ⟨l1, l2, ht, ht', -⟩ := Defeq.forallE_ty_inv hP
  have hb := app_var_last hΓ ⟨_, ht⟩ hf
  have htw : E[Γ.snoc t] ⊢ t.wk : .sort l1 := by simpa [Expr.wk] using ht.wk t
  have hew : E[Γ.snoc t] ⊢ f.wk : .forallE t.wk (Expr.wkFrom n t') := by
    simpa [Expr.wk] using hf.wk t
  exact rt_conv_tm hE HS₁ HS₂ hΓ (Defeq.eta ht ht' htw hew hf).symm (rt_lam hE HS₁ HS₂ hΓ ht ht' hb h)

end at_

/-! ## The unfolding equation in a model -/

section eqn

variable {ηeq : Head ζ (.inductive Eq.sig)} {u v : Level 0} {W : Expr ζ 0 3} {b p : Expr ζ 0 0}

/-- The typings of the parts of the type of `WellFounded.fix`. -/
structure Parts (E : Env ζ) (u v : Level 0) (W : Expr ζ 0 3) (b : Expr ζ 0 0) : Prop where
  ok5 : E[((Γ3 u v).snoc W).snoc funTy] ⊢ ok
  ok6 : E[Γ6 u v W] ⊢ ok
  t5 : E[((Γ3 u v).snoc W).snoc funTy] ⊢ #0 : .sort u
  b5 : E[((Γ3 u v).snoc W).snoc funTy] ⊢ app5E b (by omega) : .forallE #0 (.app #1 #5)
  b6 : E[Γ6 u v W] ⊢ .app (app5E b (by omega)) #5 : .app #1 #5
  v0 : E[Γ6 u v W] ⊢ #0 : .sort u
  r7 : E[(Γ6 u v W).snoc #0] ⊢ .app (.app #2 #6) #5 : .sort .zero
  c8 : E[((Γ6 u v W).snoc #0).snoc (.app (.app #2 #6) #5)] ⊢ .app #1 #6 : .sort v
  b8 : E[((Γ6 u v W).snoc #0).snoc (.app (.app #2 #6) #5)] ⊢ .app (app5E b (by omega)) #6 : .app #1 #6
  k7 : E[(Γ6 u v W).snoc (.forallE #0 (.forallE (.app (.app #2 #6) #5) (.app #1 #6)))] ⊢ .app #1 #5 :
    .sort v

theorem parts (hb : E[.nil] ⊢ b : fixTy u v W) : Parts E u v W b := by
  obtain ⟨_, hT⟩ := hb.regular
  have hΓ0 : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  obtain ⟨⟨_, t0⟩, ⟨_, p0⟩⟩ := hT.forallE_inv
  have hΓ1 := hΓ0.snoc ⟨_, t0⟩
  obtain ⟨⟨_, t1⟩, ⟨_, p1⟩⟩ := p0.forallE_inv
  have hΓ2 := hΓ1.snoc ⟨_, t1⟩
  obtain ⟨⟨_, t2⟩, ⟨_, p2⟩⟩ := p1.forallE_inv
  have hΓ3 := hΓ2.snoc ⟨_, t2⟩
  obtain ⟨⟨_, t3⟩, ⟨_, p3⟩⟩ := p2.forallE_inv
  have hΓ4 := hΓ3.snoc ⟨_, t3⟩
  obtain ⟨⟨_, t4⟩, -⟩ := p3.forallE_inv
  have hΓ5 := hΓ4.snoc ⟨_, t4⟩
  have b1 := app_var_last hΓ0 ⟨_, t0⟩ hb
  have b2 := app_var_last hΓ1 ⟨_, t1⟩ b1
  have b3 := app_var_last hΓ2 ⟨_, t2⟩ b2
  have b4 := app_var_last hΓ3 ⟨_, t3⟩ b3
  have b5 : E[(((Γ3 u v).snoc W).snoc funTy)] ⊢ app5E b (by omega) : .forallE #0 (.app #1 #5) :=
    app_var_last hΓ4 ⟨_, t4⟩ b4
  have t5 : E[(((Γ3 u v).snoc W).snoc funTy)] ⊢ #0 : .sort u := var_of_get hΓ5 0 rfl
  have hΓ6 := hΓ5.snoc ⟨_, t5⟩
  have v0 : E[Γ6 u v W] ⊢ #0 : .sort u := var_of_get hΓ6 0 rfl
  have hΔ7 := hΓ6.snoc ⟨_, v0⟩
  have r7 : E[(Γ6 u v W).snoc #0] ⊢ .app (.app #2 #6) #5 : .sort .zero :=
    rel_typed (var_of_get hΔ7 2 rfl) (var_of_get hΔ7 6 rfl) (var_of_get hΔ7 5 rfl)
  have hΔ8 := hΔ7.snoc ⟨_, r7⟩
  have c8 : E[((Γ6 u v W).snoc #0).snoc (.app (.app #2 #6) #5)] ⊢ .app #1 #6 : .sort v :=
    app_typed (t := #0) (t' := .sort v) (var_of_get hΔ8 1 rfl) (var_of_get hΔ8 6 rfl)
  have b8 : E[((Γ6 u v W).snoc #0).snoc (.app (.app #2 #6) #5)] ⊢ .app (app5E b (by omega)) #6 :
      .app #1 #6 :=
    fam_typed (f := app5E b (by omega)) (((b5.wk _).wk _).wk _) (var_of_get hΔ8 6 rfl)
  have hΘ7 := hΓ6.snoc ⟨_, Defeq.forallEDF v0 (Defeq.forallEDF r7 c8 c8) (Defeq.forallEDF r7 c8 c8)⟩
  exact ⟨hΓ5, hΓ6, t5, b5, app_var_last hΓ5 ⟨_, t5⟩ b5, v0, r7, c8, b8,
    app_typed (t := #0) (t' := .sort v) (var_of_get hΘ7 1 rfl) (var_of_get hΘ7 5 rfl)⟩

/-- The unfolding equation, applied to the variables. -/
theorem eqn_open (hp : E[.nil] ⊢ p : eqnTy ηeq u v W b) : ∃ q, E[Γ6 u v W] ⊢ q : eqnBody ηeq v b := by
  obtain ⟨_, hT⟩ := hp.regular
  have hΓ0 : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  obtain ⟨⟨_, t0⟩, ⟨_, p0⟩⟩ := hT.forallE_inv
  have hΓ1 := hΓ0.snoc ⟨_, t0⟩
  obtain ⟨⟨_, t1⟩, ⟨_, p1⟩⟩ := p0.forallE_inv
  have hΓ2 := hΓ1.snoc ⟨_, t1⟩
  obtain ⟨⟨_, t2⟩, ⟨_, p2⟩⟩ := p1.forallE_inv
  have hΓ3 := hΓ2.snoc ⟨_, t2⟩
  obtain ⟨⟨_, t3⟩, ⟨_, p3⟩⟩ := p2.forallE_inv
  have hΓ4 := hΓ3.snoc ⟨_, t3⟩
  obtain ⟨⟨_, t4⟩, ⟨_, p4⟩⟩ := p3.forallE_inv
  have hΓ5 := hΓ4.snoc ⟨_, t4⟩
  obtain ⟨⟨_, t5⟩, -⟩ := p4.forallE_inv
  have b1 := app_var_last hΓ0 ⟨_, t0⟩ hp
  have b2 := app_var_last hΓ1 ⟨_, t1⟩ b1
  have b3 := app_var_last hΓ2 ⟨_, t2⟩ b2
  have b4 := app_var_last hΓ3 ⟨_, t3⟩ b3
  have b5 := app_var_last hΓ4 ⟨_, t4⟩ b4
  exact ⟨_, app_var_last hΓ5 ⟨_, t5⟩ b5⟩

/-- `F x (fun y _ => b α C r h F y)` and its parts are typed. -/
theorem rhs_typed (P : Parts E u v W b) :
    E[Γ6 u v W] ⊢ .app #4 #5 :
      .forallE (.forallE #0 (.forallE (.app (.app #2 #6) #5) (.app #1 #6))) (.app #1 #5) ∧
    E[Γ6 u v W] ⊢ ihTm b : .forallE #0 (.forallE (.app (.app #2 #6) #5) (.app #1 #6)) ∧
    E[Γ6 u v W] ⊢ .app (.app #4 #5) (ihTm b) : .app #1 #5 := by
  have h4 : E[Γ6 u v W] ⊢ #4 : .forallE #0 (.forallE
      (.forallE #0 (.forallE (.app (.app #2 #7) #6) (.app #1 #7))) (.app #1 #6)) :=
    var_of_get P.ok6 4 rfl
  have h45 : E[Γ6 u v W] ⊢ .app #4 #5 :
      .forallE (.forallE #0 (.forallE (.app (.app #2 #6) #5) (.app #1 #6))) (.app #1 #5) :=
    app_typed h4 (var_of_get P.ok6 5 rfl)
  have hi : E[Γ6 u v W] ⊢ ihTm b : .forallE #0 (.forallE (.app (.app #2 #6) #5) (.app #1 #6)) :=
    Defeq.lamDF P.v0 (Defeq.forallEDF P.r7 P.c8 P.c8) (Defeq.forallEDF P.r7 P.c8 P.c8)
      (Defeq.lamDF P.r7 P.c8 P.c8 P.b8 P.b8) (Defeq.lamDF P.r7 P.c8 P.c8 P.b8 P.b8)
  exact ⟨h45, hi, app_typed h45 hi⟩

/-- **The unfolding equation holds in every model.** -/
theorem eqn_model (hE : EnvWF E) (P : Parts E u v W b)
    (hp : E[.nil] ⊢ p : eqnTy ηeq u v W b) {R : StructModel.{w}} {H : HeadSem ζ R}
    (HS : HeadSound E R H ν0) (hv : EqValid H ηeq) {γ : Fin 6 → R.Obj}
    (hγ : CtxVal E R H ν0 (Γ6 u v W) γ) :
    den E R H ν0 (Γ6 u v W) (.app (app5E b (by omega)) #5) γ =
      den E R H ν0 (Γ6 u v W) (.app (.app #4 #5) (ihTm b)) γ := by
  obtain ⟨q, hq⟩ := eqn_open hp
  have hc : E[Γ6 u v W] ⊢ .app #1 #5 : .sort v :=
    app_typed (t := #0) (t' := .sort v) (var_of_get P.ok6 1 rfl) (var_of_get P.ok6 5 rfl)
  have mc := (snd hE HS P.ok6 hc hγ).2
  rw [den_sort] at mc
  exact eq_of_mem hv mc (snd hE HS P.ok6 P.b6 hγ).2 (snd hE HS P.ok6 (rhs_typed P).2.2 hγ).2
    (snd hE HS P.ok6 hq hγ).2

end eqn

/-! ## The fixpoint -/

section fix

variable (hE : EnvWF E) (HS₁ : HeadSound E M H₁ ν0) (HS₂ : ∀ j, HeadSound E (N j) (H₂ j) ν0)
  {ηeq : Head ζ (.inductive Eq.sig)} (h₁ : EqValid H₁ ηeq) (h₂ : ∀ j, EqValid (H₂ j) ηeq)
  {u v : Level 0} {W : Expr ζ 0 3} {b p t : Expr ζ 0 0}
include hE HS₁ HS₂ h₁ h₂

/-- The value of the fixpoint at `x`, by induction along `r` in the tower. -/
theorem rtat_fix (hb : E[.nil] ⊢ b : fixTy u v W) (P : Parts E u v W b) (ht : E[.nil] ⊢ t : indTy u v W)
    (hp : E[.nil] ⊢ p : eqnTy ηeq u v W b) {γ : Fin 5 → M.Obj} {δ : Fin 5 → hull.Λ}
    (hr5 : RC E H₁ hull S (((Γ3 u v).snoc W).snoc funTy) γ δ) (x : M.Obj) :
    ∀ a, RC E H₁ hull S (Γ6 u v W) (Fin.snoc (α := fun _ => M.Obj) γ x)
        (Fin.snoc (α := fun _ => hull.Λ) δ a) →
      RTat H₁ hull S (Γ6 u v W) (Fin.snoc (α := fun _ => M.Obj) γ x)
        (Fin.snoc (α := fun _ => hull.Λ) δ a) (.app (app5E b (by omega)) #5) (.app #1 #5) := by
  obtain ⟨⟨g3, mh⟩, -⟩ := hr5.left
  have hwf := wfSem_of_term hE HS₁ ht _ _ g3 mh
  induction x using hwf.induction with
  | _ x ih =>
    intro a hr6
    obtain ⟨h45, hi, hrhs⟩ := rhs_typed P
    refine rtat_congr (eqn_model hE P hp HS₁ h₁ hr6.left)
      (fun j => eqn_model hE P hp (HS₂ j) (h₂ j) (hr6.right j)) ?_
    have h7 := Defeq.forallEDF P.r7 P.c8 P.c8
    have h6 := Defeq.forallEDF P.v0 h7 h7
    refine rtat_app hE HS₁ HS₂ P.ok6 hr6 h6 P.k7 h45 hi ?_ ?_
    · have h4 : E[Γ6 u v W] ⊢ #4 : .forallE #0 (.forallE
          (.forallE #0 (.forallE (.app (.app #2 #7) #6) (.app #1 #7))) (.app #1 #6)) :=
        var_of_get P.ok6 4 rfl
      obtain ⟨_, hP⟩ := h4.regular
      obtain ⟨l1, l2, ht1, ht2, -⟩ := Defeq.forallE_ty_inv hP
      exact rtat_app hE HS₁ HS₂ P.ok6 hr6 ht1 ht2 h4 (var_of_get P.ok6 5 rfl)
        (rtat_var hr6 4 rfl) (rtat_var hr6 5 rfl)
    · refine rtat_lam hE HS₁ HS₂ P.ok6 hr6 P.v0 h7 (Defeq.lamDF P.r7 P.c8 P.c8 P.b8 P.b8) fun y c hr7 => ?_
      have ok7 := P.ok6.snoc ⟨_, P.v0⟩
      refine rtat_lam hE HS₁ HS₂ ok7 hr7 P.r7 P.c8 P.b8 fun q d hr8 => ?_
      have hy : S.RelO (M.decode (den E M H₁ ν0 (((Γ3 u v).snoc W).snoc funTy) #0 γ)) y c := by
        have h := hr7.rel (Fin.last 6)
        change S.RelO (M.decode (den E M H₁ ν0 ((Γ6 u v W).snoc #0) #0 _)) _ _ at h
        simp only [den_var, Fin.snoc_last] at h ⊢
        exact h
      have hc : ∀ j, (N j).Mem (hull.val c j) ((N j).decode
          (den E (N j) (H₂ j) ν0 (((Γ3 u v).snoc W).snoc funTy) #0 fun i => hull.val (δ i) j)) := fun j => by
        have h := (hr7.right j).2
        simp only [den_var, Fin.snoc_last] at h ⊢
        exact h
      have hr6y := hr5.snoc hE P.ok5 ⟨_, P.t5⟩ hy hc
      have hyx : relOf (γ 0) (γ 2) y x := by
        obtain ⟨⟨⟨-, mx⟩, my⟩, mq⟩ := hr8.left
        simp only [den_app, den_var] at mx my mq
        exact ⟨my, mx, _, mq⟩
      have IH := ih y hyx c hr6y
      intro r hv
      have h := IH r fun j => (hv j).trans (by
        simp only [den_app, den_var, den_wkClosed hE hb (P.ok6), den_wkClosed hE hb (ok7.snoc ⟨_, P.r7⟩)]
        rfl)
      simp only [den_app, den_var, den_wkClosed hE hb (P.ok6), den_wkClosed hE hb (ok7.snoc ⟨_, P.r7⟩)] at h ⊢
      exact h

/-- **A term of the type of `WellFounded.fix` is related**, for an equation and an induction principle
that the environment proves. -/
theorem rt_fix (hb : E[.nil] ⊢ b : fixTy u v W) (ht : E[.nil] ⊢ t : indTy u v W)
    (hp : E[.nil] ⊢ p : eqnTy ηeq u v W b) : RT H₁ hull S .nil b (fixTy u v W) := by
  have P := parts hb
  have R : RT H₁ hull S (Γ6 u v W) (.app (app5E b (by omega)) #5) (.app #1 #5) := by
    intro γ δ hr
    have hr5 := hr.init hE P.ok5 ⟨_, P.t5⟩
    rw [← Fin.snoc_init_self γ, ← Fin.snoc_init_self δ] at hr ⊢
    exact rtat_fix hE HS₁ HS₂ h₁ h₂ hb P ht hp hr5 _ _ hr
  obtain ⟨_, hT⟩ := hb.regular
  have hΓ0 : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  obtain ⟨⟨_, t0⟩, ⟨_, p0⟩⟩ := hT.forallE_inv
  have hΓ1 := hΓ0.snoc ⟨_, t0⟩
  obtain ⟨⟨_, t1⟩, ⟨_, p1⟩⟩ := p0.forallE_inv
  have hΓ2 := hΓ1.snoc ⟨_, t1⟩
  obtain ⟨⟨_, t2⟩, ⟨_, p2⟩⟩ := p1.forallE_inv
  have hΓ3 := hΓ2.snoc ⟨_, t2⟩
  obtain ⟨⟨_, t3⟩, ⟨_, p3⟩⟩ := p2.forallE_inv
  have hΓ4 := hΓ3.snoc ⟨_, t3⟩
  obtain ⟨⟨_, t4⟩, -⟩ := p3.forallE_inv
  have b1 := app_var_last hΓ0 ⟨_, t0⟩ hb
  have b2 := app_var_last hΓ1 ⟨_, t1⟩ b1
  have b3 := app_var_last hΓ2 ⟨_, t2⟩ b2
  have b4 := app_var_last hΓ3 ⟨_, t3⟩ b3
  exact rt_eta hE HS₁ HS₂ hΓ0 hb (rt_eta hE HS₁ HS₂ hΓ1 b1 (rt_eta hE HS₁ HS₂ hΓ2 b2
    (rt_eta hE HS₁ HS₂ hΓ3 b3 (rt_eta hE HS₁ HS₂ hΓ4 b4 (rt_eta hE HS₁ HS₂ P.ok5 P.b5 R)))))

omit h₁ h₂ in
/-- **A constant of the type of `WellFounded.fix` is good for the comparison**, whatever its kind and
definition, when the environment proves its unfolding equation and induction along `r`. -/
theorem constGood_fix (h₁ : EqValid H₁ ηeq) (h₂ : ∀ j, EqValid (H₂ j) ηeq) {k : ConstKind} {nl : ℕ}
    {θ : Head ζ (.const k nl)} (u v : (Fin nl → Level 0) → Level 0)
    (W : (Fin nl → Level 0) → Expr ζ 0 3)
    (hT : ∀ ls : Fin nl → Level 0, (E.get θ).constType{ls} = fixTy (u ls) (v ls) (W ls))
    (ht : ∀ ls, ∃ t, E[.nil] ⊢ t : indTy (u ls) (v ls) (W ls))
    (hp : ∀ ls, ∃ p, E[.nil] ⊢ p : eqnTy ηeq (u ls) (v ls) (W ls) (.const θ ls)) :
    ConstGood E H₁ hull S θ := by
  refine constGood_of_rt fun ls => ?_
  obtain ⟨t, ht⟩ := ht ls
  obtain ⟨p, hp⟩ := hp ls
  obtain ⟨l, hc⟩ := (hE.entryWF θ).type
  have hc := hc.instLevel ls
  have hb : E[.nil] ⊢ .const θ ls : (E.get θ).constType{ls} :=
    Defeq.constDF (Γ := .nil) (η := θ) (ls := ls) (l := l{ls}) hc
  rw [hT ls] at hb ⊢
  exact rt_fix hE HS₁ HS₂ h₁ h₂ hb ht hp

end fix

end NaturalModel.Tower.Cmp
