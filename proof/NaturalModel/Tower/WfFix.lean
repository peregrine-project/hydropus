import NaturalModel.Tower.Given

/-!
# `WellFounded.fix` as a constant with a given realizer

A constant `f` of the type of `WellFounded.fix`,

`{α : Sort u} → {C : α → Sort v} → {r : α → α → Prop} → W → ((x : α) → ((y : α) → r y x → C y) → C x) →
(x : α) → C x`,

for any proposition `W` about `α`, `C`, `r` (in Lean `WellFounded r`), is realised by
`fixT = λ α C r h F. fix g. λ x. F x (λ y _. g y)` when

* `W` implies that the relation of `r` in the model is well-founded, and
* `f` satisfies its unfolding equation in the model.

Nothing else is asked of `f`: Lean 4.38 defines `WellFounded.fix` by `Classical.choice`.
-/

set_option autoImplicit false

namespace NaturalModel.Struct3.WfFix

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Ev Final final_lambda ev_app_lambda ev_fix_inv
  fix_app_inv)
open NaturalModel.Struct3.SK.GP (fix1 cunfold_fix1 ev_fix1X)
open EraseProof.Test.NV1 (app_typed var_of_get)

universe u

/-! ## The realizer -/

/-- The induction hypothesis `λ y _. g y`, at the value `g` of the fixpoint. -/
def recV (g : LBTerm) : LBTerm := .lambda .anon (.lambda .anon (.app g (.bvar 1)))

/-- The body of the fixpoint: `x` is `0` and `g` is `1`. -/
def wfBody (vF : LBTerm) : LBTerm :=
  .app (.app vF (.bvar 0)) (.lambda .anon (.lambda .anon (.app (.bvar 3) (.bvar 1))))

/-- The realizer of `WellFounded.fix` at a realizer `vF` of the functional. -/
def wfFix (vF : LBTerm) : LBTerm := fix1 (wfBody vF)

/-- **The realizer of the constant `WellFounded.fix`.** -/
def fixT : LBTerm :=
  .lambda .anon (.lambda .anon (.lambda .anon (.lambda .anon (.lambda .anon (wfFix (.bvar 2))))))

theorem fixT_closed : closedn 0 fixT = true := by decide

variable {ρ : RParams}

theorem compR_iff {R : LBTerm → Prop} {t t' : LBTerm} (h : ∀ r, Ev ρ t r ↔ Ev ρ t' r)
    (c : CompR ρ R t') : CompR ρ R t :=
  ⟨c.1.imp fun _ => (h _).2, fun w hw => c.2 w ((h w).1 hw)⟩

theorem cm {t : LBTerm} (n : ℕ) (h : closedn 0 t = true) : closedn n t = true :=
  TargetLift.closedn_mono t 0 n h (Nat.zero_le _)

theorem closed_wfFix {vF : LBTerm} (h : closedn 0 vF = true) : closedn 0 (wfFix vF) = true := by
  have h2 : closedn 2 vF = true := cm 2 h
  simp [wfFix, fix1, wfBody, closedn, closednD, h2]

theorem val_wfFix {vF : LBTerm} (h : closedn 0 vF = true) : Val ρ (wfFix vF) :=
  ⟨⟨.atom (by simp [lbAtom, wfFix, fix1]), fun _ hw => ev_fix_inv ρ hw⟩, closed_wfFix h⟩

theorem csubst_wfBody {vF vx : LBTerm} (hF : closedn 0 vF = true) :
    csubst vx 0 (csubst (wfFix vF) 1 (wfBody vF)) = .app (.app vF vx) (recV (wfFix vF)) := by
  have e := closed_wfFix hF
  simp [wfBody, recV, csubst, TargetSubst.csubst_closedn _ _ 0 _ hF (Nat.zero_le _),
    TargetSubst.csubst_closedn _ _ 0 _ e (Nat.zero_le _)]

/-- One unfolding, in both directions. -/
theorem ev_wfFix (hfl : ρ.fl = defaultFlags) {vF vx : LBTerm} (hF : closedn 0 vF = true)
    (hx : Val ρ vx) (r : LBTerm) :
    Ev ρ (.app (wfFix vF) vx) r ↔ Ev ρ (.app (.app vF vx) (recV (wfFix vF))) r := by
  constructor
  · intro h
    obtain ⟨av, ha, h⟩ := fix_app_inv ρ (by rw [hfl]; rfl) (cunfold_fix1 (wfBody vF)) h
    cases hx.1.2 _ ha
    have h := (ev_app_lambda ρ hx.1).1 h
    change Ev ρ (csubst vx 0 (csubst (wfFix vF) 1 (wfBody vF))) r at h
    rwa [csubst_wfBody hF] at h
  · intro h
    refine ev_fix1X hfl (val_wfFix hF).1.1 hx.1.1 hx.1.1 ?_
    change Ev ρ (csubst vx 0 (csubst (wfFix vF) 1 (wfBody vF))) r
    rwa [csubst_wfBody hF]

/-! ## Abstractions and fixpoints at `Π`-types -/

section sem

variable {M : StructModel.{u}} {S : AsmStruct M (kleene.{u} ρ)}
  {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E) (HS : HeadSound E M H ν0)
include hE

/-- The parts of a `Π`-type of positive level. -/
theorem pi_parts {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)}
    {l : Level 0} (h : E[Γ] ⊢ .forallE t t' : .sort l) (hl : l.eval ν0 ≠ 0) :
    (∃ l₁, E[Γ] ⊢ t : .sort l₁) ∧ ∃ l₂ : Level 0, E[Γ.snoc t] ⊢ t' : .sort l₂ ∧ l₂.eval ν0 ≠ 0 := by
  obtain ⟨⟨l₁, h₁⟩, ⟨l₂, h₂⟩⟩ := h.forallE_inv
  refine ⟨⟨l₁, h₁⟩, l₂, h₂, fun h0 => hl ?_⟩
  have e : l = .imax l₁ l₂ := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ h (.forallEDF h₁ h₂ h₂))
  rw [e]; simp [h0]

include HS

/-- **An abstraction** computes a realizer at a `Π`-type of positive level. -/
theorem comp_lam {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (hl : l₂.eval ν0 ≠ 0) {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν0 Γ γ) {f : M.Obj}
    (hf : M.Mem f (M.decode (den E M H ν0 Γ (.forallE t t') γ))) {b : LBTerm}
    (hb : closedn 1 b = true)
    (hr : ∀ x vx, Val ρ vx → S.RelO (M.decode (den E M H ν0 Γ t γ)) x vx →
      Comp S (M.decode (den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ x)))
        (M.app f x) (csubst vx 0 b)) :
    Comp S (M.decode (den E M H ν0 Γ (.forallE t t') γ)) f (.lambda .anon b) := by
  have hv : Val ρ (.lambda .anon b) := ⟨final_lambda ρ _ _, by simpa [closedn] using hb⟩
  exact compR_val ρ hv ((relO_forallE_iff hE HS hΓ ht ht' hl hγ hf _).2
    ⟨hv, fun x vx hvx hx => compR_iff (fun r => ev_app_lambda ρ hvx.1) (hr x vx hvx hx)⟩)

/-- **The fixpoint** at a `Π`-type of positive level: enough that the functional computes a realizer
at `x` when the fixpoint does so below `x` along a well-founded relation. -/
theorem relO_wfFix (hfl : ρ.fl = defaultFlags) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (hl : l₂.eval ν0 ≠ 0) {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν0 Γ γ) {f : M.Obj}
    (hf : M.Mem f (M.decode (den E M H ν0 Γ (.forallE t t') γ))) {vF : LBTerm}
    (hF : closedn 0 vF = true) {R : M.Obj → M.Obj → Prop} (hR : WellFounded R)
    (hstep : ∀ x vx, Val ρ vx → S.RelO (M.decode (den E M H ν0 Γ t γ)) x vx →
      (∀ y vy, Val ρ vy → S.RelO (M.decode (den E M H ν0 Γ t γ)) y vy → R y x →
        Comp S (M.decode (den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ y)))
          (M.app f y) (.app (wfFix vF) vy)) →
      Comp S (M.decode (den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ x)))
        (M.app f x) (.app (.app vF vx) (recV (wfFix vF)))) :
    S.RelO (M.decode (den E M H ν0 Γ (.forallE t t') γ)) f (wfFix vF) := by
  refine (relO_forallE_iff hE HS hΓ ht ht' hl hγ hf _).2 ⟨val_wfFix hF, fun x => ?_⟩
  induction x using hR.induction with
  | _ x ih =>
    intro vx hvx hx
    exact compR_iff (ev_wfFix hfl hF hvx) (hstep x vx hvx hx fun y vy hvy hy hyx => ih y hyx vy hvy hy)

end sem

/-! ## The type of `WellFounded.fix` -/

section ty

variable {ζ : Sigs} {ℓ : ℕ}

/-- The context `α : Sort u, C : α → Sort v, r : α → α → Prop`. -/
abbrev Γ3 (u v : Level ℓ) : Ctx ζ ℓ 0 3 :=
  ((Ctx.nil.snoc (.sort u)).snoc (.forallE #0 (.sort v))).snoc (.forallE #0 (.forallE #0 (.sort .zero)))

/-- The type `∀ y, r y x → C y` of the induction hypothesis, `x` the variable `4`. -/
abbrev ihTy : Expr ζ ℓ 5 := .forallE #0 (.forallE (.app (.app #2 #5) #4) (.app #1 #5))

/-- The type `∀ x, (∀ y, r y x → C y) → C x` of the functional. -/
abbrev funTy : Expr ζ ℓ 4 := .forallE #0 (.forallE ihTy (.app #1 #4))

/-- **The type of `WellFounded.fix`**, with a proposition `W` for `WellFounded r`. -/
abbrev fixTy (u v : Level ℓ) (W : Expr ζ ℓ 3) : Expr ζ ℓ 0 :=
  .forallE (.sort u) (.forallE (.forallE #0 (.sort v)) (.forallE (.forallE #0 (.forallE #0 (.sort .zero)))
    (.forallE W (.forallE funTy (.forallE #0 (.app #1 #5))))))

end ty

section main

variable {M : StructModel.{u}} {S : AsmStruct M (kleene.{u} ρ)}
  {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}

theorem csubst_cl {a t : LBTerm} (h : closedn 0 t = true) : csubst a 0 t = t :=
  TargetSubst.csubst_closedn _ _ 0 _ h (Nat.zero_le _)

theorem ctxVal_mem {n : ℕ} {Γ : Ctx ζ 0 0 n} {t : Expr ζ 0 n} {γ : Fin n → M.Obj} {x : M.Obj}
    (h : CtxVal E M H ν0 Γ γ) (hx : M.Mem x (M.decode (den E M H ν0 Γ t γ))) :
    CtxVal E M H ν0 (Γ.snoc t) (Fin.snoc (α := fun _ => M.Obj) γ x) := by
  obtain ⟨y, rfl⟩ := hx; exact ctxVal_snoc h y

/-- `f` applied to the four values of `γ`. -/
noncomputable def app4 (f : M.Obj) (γ : Fin 4 → M.Obj) : M.Obj :=
  M.app (M.app (M.app (M.app f (γ 0)) (γ 1)) (γ 2)) (γ 3)

/-- The relation of the value `r` on the elements of `α`. -/
def relOf (α r : M.Obj) (y x : M.Obj) : Prop :=
  M.Mem y (M.decode α) ∧ M.Mem x (M.decode α) ∧ ∃ p, M.Mem p (M.decode (M.app (M.app r y) x))

variable (E H) in
/-- **`W` implies well-foundedness in the model.** -/
def WfSem (u v : Level 0) (W : Expr ζ 0 3) : Prop :=
  ∀ (γ : Fin 3 → M.Obj) (h : M.Obj), CtxVal E M H ν0 (Γ3 u v) γ →
    M.Mem h (M.decode (den E M H ν0 (Γ3 u v) W γ)) → WellFounded (relOf (γ 0) (γ 2))

variable (E H) in
/-- **The unfolding equation of `f` in the model**: `f … x = F x g` for a member `g` of the type of the
induction hypothesis with `g y p = f … y`. -/
def FixEq (u v : Level 0) (W : Expr ζ 0 3) (f : M.Obj) : Prop :=
  ∀ (γ : Fin 4 → M.Obj) (F x : M.Obj), CtxVal E M H ν0 ((Γ3 u v).snoc W) γ →
    M.Mem F (M.decode (den E M H ν0 ((Γ3 u v).snoc W) funTy γ)) → M.Mem x (M.decode (γ 0)) →
    ∃ g : M.Obj,
      M.Mem g (M.decode (den E M H ν0 (((Γ3 u v).snoc W).snoc #0) ihTy
        (Fin.snoc (α := fun _ => M.Obj) γ x))) ∧
      (∀ y p, M.Mem y (M.decode (γ 0)) → M.Mem p (M.decode (M.app (M.app (γ 2) y) x)) →
        M.app (M.app g y) p = M.app (M.app (app4 f γ) F) y) ∧
      M.app (M.app (app4 f γ) F) x = M.app (M.app F x) g

/-- **`fixT` realises `WellFounded.fix`.** -/
theorem comp_fixT (hE : EnvWF E) (HS : HeadSound E M H ν0) (hfl : ρ.fl = defaultFlags)
    {u v l : Level 0} {W : Expr ζ 0 3} (hT : E[.nil] ⊢ fixTy u v W : .sort l) (hl : l.eval ν0 ≠ 0)
    {f : M.Obj} (hf : M.Mem f (M.decode (den E M H ν0 .nil (fixTy u v W) Fin.elim0)))
    (hW : WfSem E H u v W) (hu : FixEq E H u v W f) :
    Comp S (M.decode (den E M H ν0 .nil (fixTy u v W) Fin.elim0)) f fixT := by
  obtain ⟨⟨_, t0⟩, _, p0, h0⟩ := pi_parts hE .nil hT hl
  have hΓ0 : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  have hΓ1 := hΓ0.snoc ⟨_, t0⟩
  obtain ⟨⟨_, t1⟩, _, p1, h1⟩ := pi_parts hE hΓ1 p0 h0
  have hΓ2 := hΓ1.snoc ⟨_, t1⟩
  obtain ⟨⟨_, t2⟩, _, p2, h2⟩ := pi_parts hE hΓ2 p1 h1
  have hΓ3 := hΓ2.snoc ⟨_, t2⟩
  obtain ⟨⟨_, t3⟩, _, p3, h3⟩ := pi_parts hE hΓ3 p2 h2
  have hΓ4 := hΓ3.snoc ⟨_, t3⟩
  obtain ⟨⟨_, t4⟩, _, p4, h4⟩ := pi_parts hE hΓ4 p3 h3
  have hΓ5 := hΓ4.snoc ⟨_, t4⟩
  obtain ⟨⟨_, t5⟩, lv, p5, h5⟩ := pi_parts hE hΓ5 p4 h4
  -- the value of `α`, `C`, `r`, the proof and `F`
  refine comp_lam hE HS .nil t0 p0 h0 trivial hf (by decide) fun α vα hvα hα => ?_
  have m0 := S.relO_mem hα
  have g0 : CtxVal E M H ν0 (Ctx.nil : Ctx ζ 0 0 0) Fin.elim0 := trivial
  have g1 := ctxVal_mem g0 m0
  have f1 := mem_appM hE HS .nil t0 p0 trivial hf m0
  rw [csubst_cl (by decide)]
  refine comp_lam hE HS hΓ1 t1 p1 h1 g1 f1 (by decide) fun C vC hvC hC => ?_
  have m1 := S.relO_mem hC
  have g2 := ctxVal_mem g1 m1
  have f2 := mem_appM hE HS hΓ1 t1 p1 g1 f1 m1
  rw [csubst_cl (by decide)]
  refine comp_lam hE HS hΓ2 t2 p2 h2 g2 f2 (by decide) fun r vr hvr hr => ?_
  have m2 := S.relO_mem hr
  have g3 := ctxVal_mem g2 m2
  have f3 := mem_appM hE HS hΓ2 t2 p2 g2 f2 m2
  rw [csubst_cl (by decide)]
  refine comp_lam hE HS hΓ3 t3 p3 h3 g3 f3 (by decide) fun h vh hvh hh => ?_
  have m3 := S.relO_mem hh
  have g4 := ctxVal_mem g3 m3
  have f4 := mem_appM hE HS hΓ3 t3 p3 g3 f3 m3
  rw [csubst_cl (by decide)]
  refine comp_lam hE HS hΓ4 t4 p4 h4 g4 f4 (by decide) fun F vF hvF hF => ?_
  have m4 := S.relO_mem hF
  have g5 := ctxVal_mem g4 m4
  have f5 := mem_appM hE HS hΓ4 t4 p4 g4 f4 m4
  have e5 : csubst vF 0 (wfFix (.bvar 2)) = wfFix vF := by
    simp [wfFix, fix1, wfBody, csubst, csubstD]
  rw [e5]
  have hwf := hW _ h g3 m3
  -- the parts of the type of `F`
  obtain ⟨⟨_, a0⟩, ⟨_, a1⟩⟩ := t4.forallE_inv
  have hΔ5 := hΓ4.snoc ⟨_, a0⟩
  obtain ⟨⟨_, b0⟩, -⟩ := a1.forallE_inv
  have hΔ5' := hΔ5.snoc ⟨_, b0⟩
  obtain ⟨⟨_, c0⟩, ⟨_, c1⟩⟩ := b0.forallE_inv
  have hΔ6 := hΔ5.snoc ⟨_, c0⟩
  obtain ⟨⟨_, d0⟩, -⟩ := c1.forallE_inv
  have hΔ7 := hΔ6.snoc ⟨_, d0⟩
  have hΓ6 := hΓ5.snoc ⟨_, t5⟩
  have k6 : E[(((((Γ3 u v).snoc W).snoc funTy).snoc #0) : Ctx ζ 0 0 6)] ⊢ .app #1 #5 : .sort v :=
    app_typed (t := #0) (t' := .sort v) (var_of_get hΓ6 1 rfl) (var_of_get hΓ6 5 rfl)
  have k5 : E[((((Γ3 u v).snoc W).snoc #0).snoc ihTy : Ctx ζ 0 0 6)] ⊢ .app #1 #4 : .sort v :=
    app_typed (t := #0) (t' := .sort v) (var_of_get hΔ5' 1 rfl) (var_of_get hΔ5' 4 rfl)
  have k7 : E[(((((Γ3 u v).snoc W).snoc #0).snoc #0).snoc (.app (.app #2 #5) #4) : Ctx ζ 0 0 7)] ⊢
      .app #1 #5 : .sort v :=
    app_typed (t := #0) (t' := .sort v) (var_of_get hΔ7 1 rfl) (var_of_get hΔ7 5 rfl)
  have hv : v.eval ν0 ≠ 0 := by
    rw [TypeEq.sort_inj hE hΓ6 (Defeq.uniqTy hE hΓ6 k6 p5)]; exact h5
  have a1' := Defeq.forallEDF b0 k5 k5
  have c1' := Defeq.forallEDF d0 k7 k7
  have hne : ∀ l' : Level 0, (Level.imax l' v).eval ν0 ≠ 0 := fun l' => by
    simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hv
  refine compR_val ρ (val_wfFix hvF.2) (relO_wfFix hE HS hfl hΓ5 t5 k6 hv g5 f5 hvF.2 hwf ?_)
  intro x vx hvx hx ih
  have hx4 : S.RelO (M.decode (den E M H ν0 ((Γ3 u v).snoc W) #0
      (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj)
        (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 α) C) r) h))) x vx := by
    rw [den_var] at hx ⊢; exact hx
  have mx := S.relO_mem hx4
  have g5x := ctxVal_mem g4 mx
  obtain ⟨g, hg, hgy, hgx⟩ := hu _ F x g4 m4 (by rw [den_var] at mx; exact mx)
  have hFx := ((relO_forallE_iff hE HS hΓ4 a0 a1' (hne _) g4 m4 vF).1 hF).2 x vx hvx hx4
  have mFx := mem_appM hE HS hΓ4 a0 a1' g4 m4 mx
  have hcf := closed_wfFix hvF.2
  have hrv : Val ρ (recV (wfFix vF)) := ⟨final_lambda ρ _ _, by simp [recV, closedn, cm 2 hcf]⟩
  -- the induction hypothesis
  have hrec := (relO_forallE_iff (S := S) hE HS hΔ5 c0 c1' (hne _) g5x hg (recV (wfFix vF))).2 <| by
    refine ⟨hrv, fun y vy hvy hy => ?_⟩
    have my := S.relO_mem hy
    have g6 := ctxVal_mem g5x my
    have mgy := mem_appM hE HS hΔ5 c0 c1' g5x hg my
    have e1 : csubst vy 0 (.lambda .anon (.app (wfFix vF) (.bvar 1))) = .lambda .anon (.app (wfFix vF) vy) := by
      simp [csubst, TargetSubst.csubst_closedn _ _ 0 _ hcf (Nat.zero_le _)]
    refine compR_iff (t' := .lambda .anon (.app (wfFix vF) vy)) (fun r => by
      rw [recV, ev_app_lambda ρ hvy.1, e1]) ?_
    have hcl : closedn 1 (.app (wfFix vF) vy) = true := by simp [closedn, cm 1 hcf, cm 1 hvy.2]
    refine comp_lam hE HS hΔ6 d0 k7 hv g6 mgy hcl fun p vp hvp hp => ?_
    have mp := S.relO_mem hp
    have e2 : csubst vp 0 (.app (wfFix vF) vy) = .app (wfFix vF) vy := by
      simp [csubst, TargetSubst.csubst_closedn _ _ 0 _ hcf (Nat.zero_le _),
        TargetSubst.csubst_closedn _ _ 0 _ hvy.2 (Nat.zero_le _)]
    simp only [den_app, den_var] at my mp mx hy ih ⊢
    rw [e2, hgy y p my mp]
    exact ih y vy hvy hy ⟨my, mx, p, mp⟩
  refine compR_app ρ hFx.1 ⟨_, hrv.1.1⟩ fun w b hw hb => ?_
  obtain rfl := hrv.1.2 _ hb
  have R := ((relO_forallE_iff hE HS hΔ5 b0 k5 hv g5x mFx w).1 (hFx.2 w hw).2).2 g _ hrv hrec
  rw [← hgx] at R
  simp only [den_app, den_var] at R ⊢
  exact R

end main

end NaturalModel.Struct3.WfFix
