import NaturalModel.Tower.WfFix

/-!
# The premises of the realizer of `WellFounded.fix`, from closed terms

* `wfSem_of_term`: a closed term of the type `indTy` (induction along `r` into propositions, Lean's
  `WellFounded.induction`) gives `WfSem`: the function spaces of the model contain every predicate,
  so the relation is well-founded there. The definition of `WellFounded` is not used.
* `fixEq_of_term`: a closed proof of the unfolding equation (Lean's `WellFounded.fix_eq`) gives
  `FixEq`.
* `Certd.snocWfFix`: **the step for `WellFounded.fix`** in a certified environment, for a constant of
  any kind; `Certd.snocWfFixDef`: the case of a definition, both premises given by closed terms.
-/

set_option autoImplicit false

namespace NaturalModel.Struct3.WfFix

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Ev)
open EraseProof.Test.NV1 (app_typed var_of_get)

universe u

section ty

variable {ζ : Sigs} {ℓ : ℕ}

/-- The type `∀ x, (∀ y, r y x → P y) → P x` of the step, `P` the variable `4`. -/
abbrev stepTy : Expr ζ ℓ 5 :=
  .forallE #0 (.forallE (.forallE #0 (.forallE (.app (.app #2 #6) #5) (.app #4 #6))) (.app #4 #5))

/-- **The type of induction along `r` from `W`** (Lean's `WellFounded.induction`). -/
abbrev indTy (u v : Level ℓ) (W : Expr ζ ℓ 3) : Expr ζ ℓ 0 :=
  .forallE (.sort u) (.forallE (.forallE #0 (.sort v)) (.forallE (.forallE #0 (.forallE #0 (.sort .zero)))
    (.forallE W (.forallE (.forallE #0 (.sort .zero)) (.forallE stepTy (.forallE #0 (.app #4 #6)))))))

/-- The context of the unfolding equation. -/
abbrev Γ6 (u v : Level ℓ) (W : Expr ζ ℓ 3) : Ctx ζ ℓ 0 6 := (((Γ3 u v).snoc W).snoc funTy).snoc #0

/-- `b α C r h F`. -/
abbrev app5E {n : ℕ} (b : Expr ζ ℓ 0) (h : 5 ≤ n) : Expr ζ ℓ n :=
  .app (.app (.app (.app (.app b.wkClosed (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)) (.var ⟨2, by omega⟩))
    (.var ⟨3, by omega⟩)) (.var ⟨4, by omega⟩)

/-- `fun y _ => b α C r h F y`. -/
abbrev ihTm (b : Expr ζ ℓ 0) : Expr ζ ℓ 6 :=
  .lam #0 (.lam (.app (.app #2 #6) #5) (.app (app5E b (by omega)) #6))

/-- The unfolding equation of `b`: `b α C r h F x = F x (fun y _ => b α C r h F y)`. -/
abbrev eqnBody (ηeq : Head ζ (.inductive Eq.sig)) (v : Level ℓ) (b : Expr ζ ℓ 0) : Expr ζ ℓ 6 :=
  Quot.eqApp ηeq v (.app #1 #5) (.app (app5E b (by omega)) #5) (.app (.app #4 #5) (ihTm b))

/-- **The type of the unfolding equation of `b`** (Lean's `WellFounded.fix_eq`). -/
abbrev eqnTy (ηeq : Head ζ (.inductive Eq.sig)) (u v : Level ℓ) (W : Expr ζ ℓ 3) (b : Expr ζ ℓ 0) :
    Expr ζ ℓ 0 :=
  .forallE (.sort u) (.forallE (.forallE #0 (.sort v)) (.forallE (.forallE #0 (.forallE #0 (.sort .zero)))
    (.forallE W (.forallE funTy (.forallE #0 (eqnBody ηeq v b))))))

end ty

section sem

variable {M : StructModel.{u}} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E)
  (HS : HeadSound E M H ν0)
include hE HS

omit hE HS in
theorem eq_snoc3 (γ : Fin 3 → M.Obj) : ∃ α C r, γ = Fin.snoc (α := fun _ => M.Obj)
    (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 α) C) r :=
  ⟨γ 0, γ 1, γ 2, by funext i; fin_cases i <;> rfl⟩

omit hE HS in
theorem eq_snoc4 (γ : Fin 4 → M.Obj) : ∃ α C r h, γ = Fin.snoc (α := fun _ => M.Obj)
    (Fin.snoc (α := fun _ => M.Obj)
    (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 α) C) r) h :=
  ⟨γ 0, γ 1, γ 2, γ 3, by funext i; fin_cases i <;> rfl⟩

/-- Convertible types have the same value. -/
theorem den_typeEq {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t₁ t₂ : Expr ζ 0 n}
    (h : E[Γ] ⊢ t₁ ≡ t₂ typ) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) :
    den E M H ν0 Γ t₁ γ = den E M H ν0 Γ t₂ γ := by
  induction h with
  | single h => obtain ⟨_, h⟩ := h; exact (snd hE HS hΓ h hγ).1
  | tail _ h ih => obtain ⟨_, h⟩ := h; exact ih.trans (snd hE HS hΓ h hγ).1

/-- The value of an abstraction at a member of its domain. -/
theorem app_den_lam {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    {e' t' : Expr ζ 0 (n + 1)} (ht : E[Γ] ⊢ t typ) (he : E[Γ.snoc t] ⊢ e' : t')
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) {a : M.Obj}
    (ha : M.Mem a (M.decode (den E M H ν0 Γ t γ))) :
    M.app (den E M H ν0 Γ (.lam t e') γ) a =
      den E M H ν0 (Γ.snoc t) e' (Fin.snoc (α := fun _ => M.Obj) γ a) := by
  have hΓt := hΓ.snoc ht
  obtain ⟨l, ht'⟩ := he.regular
  obtain ⟨x, rfl⟩ := ha
  rw [den_lam_eq hE hΓt he ht']
  refine M.beta _ (fun x => M.decodeAt (l.eval ν0) (den E M H ν0 (Γ.snoc t) t'
    (Fin.snoc (α := fun _ => M.Obj) γ (M.enc _ x)))) x fun y => ?_
  have h := (snd hE HS hΓt he (ctxVal_snoc hγ y)).2
  rwa [decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ y)] at h

/-- The function space contains every function given on the elements of the domain. -/
theorem exists_fn {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} {l : Level 0} (ht : E[Γ] ⊢ t typ) (ht' : E[Γ.snoc t] ⊢ t' : .sort l)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) (o : M.Obj → M.Obj)
    (ho : ∀ x, M.Mem x (M.decode (den E M H ν0 Γ t γ)) →
      M.Mem (o x) (M.decode (den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ x)))) :
    ∃ P, M.Mem P (M.decode (den E M H ν0 Γ (.forallE t t') γ)) ∧
      ∀ x, M.Mem x (M.decode (den E M H ν0 Γ t γ)) → M.app P x = o x := by
  have hΓt := hΓ.snoc ht
  have key : ∀ x : M.Elt (M.decode (den E M H ν0 Γ t γ)), M.Mem (o (M.enc _ x)) ⟨l.eval ν0,
      M.decodeAt (l.eval ν0) (den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ (M.enc _ x)))⟩ :=
    fun x => by rw [← decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ x)]; exact ho _ ⟨x, rfl⟩
  refine ⟨M.lam (M.decode (den E M H ν0 Γ t γ)) (l.eval ν0) o, ?_, ?_⟩
  · rw [den_forallE_eq hE hΓt ht', M.decode_tyVal]
    exact M.lam_mem _ _ key
  · rintro _ ⟨x, rfl⟩
    exact M.beta _ _ x key

/-- **Induction along `r` into propositions makes `r` well-founded in the model.** -/
theorem wfSem_of_term {u v : Level 0} {W : Expr ζ 0 3} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : indTy u v W) : WfSem E H u v W := by
  intro γ hw hγ hh
  obtain ⟨_, hT⟩ := ht.regular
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
  obtain ⟨⟨_, t5⟩, ⟨_, p5⟩⟩ := p4.forallE_inv
  have hΓ6 := hΓ5.snoc ⟨_, t5⟩
  obtain ⟨⟨_, t6⟩, ⟨_, p6⟩⟩ := p5.forallE_inv
  obtain ⟨α, C, r, rfl⟩ := eq_snoc3 γ
  have hγ' := hγ
  obtain ⟨⟨⟨-, m0⟩, m1⟩, m2⟩ := hγ'
  simp only [Fin.init_snoc] at m0 m1
  rw [Fin.init_snoc] at m2
  change M.Mem α _ at m0
  change M.Mem C _ at m1
  change M.Mem r _ at m2
  change WellFounded (relOf α r)
  have g0 : CtxVal E M H ν0 (Ctx.nil : Ctx ζ 0 0 0) Fin.elim0 := trivial
  have g1 := ctxVal_mem g0 m0
  have g2 := ctxVal_mem g1 m1
  have g3 := ctxVal_mem g2 m2
  have g4 := ctxVal_mem g3 hh
  have f0 := (snd hE HS hΓ0 ht g0).2
  have f1 := mem_appM hE HS hΓ0 t0 p0 g0 f0 m0
  have f2 := mem_appM hE HS hΓ1 t1 p1 g1 f1 m1
  have f3 := mem_appM hE HS hΓ2 t2 p2 g2 f2 m2
  have f4 := mem_appM hE HS hΓ3 t3 p3 g3 f3 hh
  -- the predicate `Acc`
  obtain ⟨⟨_, a0⟩, ⟨la, a1⟩⟩ := t4.forallE_inv
  have hΔ := hΓ4.snoc ⟨_, a0⟩
  let c : M.Obj → M.U 0 := fun x => M.propEquiv.symm ⟨Acc (relOf α r) x⟩
  have hc : ∀ x, Nonempty (M.El (c x)) ↔ Acc (relOf α r) x := fun x => by
    rw [M.prop_nonempty_iff]; simp [c]
  obtain ⟨P, mP, hP'⟩ := exists_fn hE HS hΓ4 ⟨_, a0⟩ a1 g4 (fun x => M.tyVal ⟨0, c x⟩) fun x _ => by
    rw [den_sort]; exact tyVal_mem_sortVal _ rfl
  have hP : ∀ x, M.Mem x (M.decode α) → M.app P x = M.tyVal ⟨0, c x⟩ := fun x hx =>
    hP' x (by rw [den_var]; exact hx)
  have g5 := ctxVal_mem g4 mP
  have f5 := mem_appM hE HS hΓ4 t4 p4 g4 f4 mP
  -- the step
  obtain ⟨⟨_, b0⟩, ⟨_, b1⟩⟩ := t5.forallE_inv
  have hΔ6 := hΓ5.snoc ⟨_, b0⟩
  obtain ⟨⟨_, c0⟩, -⟩ := b1.forallE_inv
  have hΔ7 := hΔ6.snoc ⟨_, c0⟩
  obtain ⟨⟨_, d0⟩, ⟨_, d1⟩⟩ := c0.forallE_inv
  have hΔ8 := hΔ6.snoc ⟨_, d0⟩
  obtain ⟨⟨_, e0⟩, ⟨_, e1⟩⟩ := d1.forallE_inv
  have k7 : E[((((((Γ3 u v).snoc W).snoc (.forallE #0 (.sort .zero))).snoc #0).snoc
      (.forallE #0 (.forallE (.app (.app #2 #6) #5) (.app #4 #6)))) : Ctx ζ 0 0 7)] ⊢ .app #4 #5 : .sort .zero :=
    app_typed (t := #0) (t' := .sort .zero) (var_of_get hΔ7 4 rfl) (var_of_get hΔ7 5 rfl)
  have hstep := isTrue_forallE (M := M) (H := H) (ν := ν0) hE hΔ6 (.forallEDF c0 k7 k7) (by simp)
    (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj)
        (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 α) C) r) hw) P)
    fun x => isTrue_forallE hE hΔ7 k7 rfl _ fun q => by
      have mx : M.Mem (M.enc _ x) _ := ⟨x, rfl⟩
      have g6 := ctxVal_mem g5 mx
      have mq : M.Mem (M.enc _ q) _ := ⟨q, rfl⟩
      generalize M.enc _ q = q' at mq ⊢
      generalize M.enc _ x = x' at mx g6 mq ⊢
      have mx' := mx
      simp only [den_app, den_var] at mx ⊢
      change M.Mem x' (M.decode α) at mx
      change IsTrue M (M.app P x')
      rw [hP _ mx]
      refine isTrue_tyVal rfl ((hc _).2 (Acc.intro _ fun y hy => ?_))
      obtain ⟨my, -, p, mp⟩ := hy
      have r1 := mem_appM hE HS hΔ6 d0 d1 g6 mq (a := y) (by rw [den_var]; exact my)
      have r2 := mem_appM hE HS hΔ8 e0 e1 (ctxVal_mem g6 (x := y) (by rw [den_var]; exact my)) r1
        (a := p) (by simp only [den_app, den_var]; exact mp)
      simp only [den_app, den_var] at r2
      change M.Mem _ (M.decode (M.app P y)) at r2
      rw [hP _ my, M.decode_tyVal] at r2
      obtain ⟨z, -⟩ := r2
      exact (hc _).1 ⟨z⟩
  have f6 := mem_appM hE HS hΓ5 t5 p5 g5 f5 hstep.mem_none
  have g6 := ctxVal_mem g5 hstep.mem_none
  refine ⟨fun x => ?_⟩
  by_cases mx : M.Mem x (M.decode α)
  · have f7 := mem_appM hE HS hΓ6 t6 p6 g6 f6 (a := x) (by rw [den_var]; exact mx)
    simp only [den_app, den_var] at f7
    change M.Mem _ (M.decode (M.app P x)) at f7
    rw [hP _ mx, M.decode_tyVal] at f7
    obtain ⟨z, -⟩ := f7
    exact (hc _).1 ⟨z⟩
  · exact Acc.intro _ fun y hy => absurd hy.2.1 mx

omit HS in
/-- `Π`-types with the same parts have the same value, in any two contexts. -/
theorem den_pi_congr {n m : ℕ} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m} {t : Expr ζ 0 n} {s : Expr ζ 0 m}
    {t' : Expr ζ 0 (n + 1)} {s' : Expr ζ 0 (m + 1)} {l : Level 0} (hΓt : E[Γ.snoc t] ⊢ ok)
    (hΔs : E[Δ.snoc s] ⊢ ok) (ht' : E[Γ.snoc t] ⊢ t' : .sort l) (hs' : E[Δ.snoc s] ⊢ s' : .sort l)
    {γ : Fin n → M.Obj} {δ : Fin m → M.Obj} (h : den E M H ν0 Γ t γ = den E M H ν0 Δ s δ)
    (h' : ∀ x, M.Mem x (M.decode (den E M H ν0 Γ t γ)) →
      den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ x) =
        den E M H ν0 (Δ.snoc s) s' (Fin.snoc (α := fun _ => M.Obj) δ x)) :
    den E M H ν0 Γ (.forallE t t') γ = den E M H ν0 Δ (.forallE s s') δ := by
  rw [den_forallE_eq hE hΓt ht', den_forallE_eq hE hΔs hs']
  generalize den E M H ν0 Γ t γ = a at h h'
  subst h
  congr 2
  funext x
  rw [h' _ ⟨x, rfl⟩]

omit hE HS in
/-- A function at the variable bound last. -/
theorem app_var_last {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {f t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} (ht : E[Γ] ⊢ t typ) (h : E[Γ] ⊢ f : .forallE t t') :
    E[Γ.snoc t] ⊢ .app f.wk (.var (Fin.last n)) : t' := by
  have h1 : E[Γ.snoc t] ⊢ f.wk : .forallE t.wk (Expr.wkFrom n t') := by
    simpa [Expr.wk] using h.wk t
  have h2 := app_typed h1 (CtxWF.varLast (hΓ.snoc ht))
  rwa [Expr.inst_wkFrom_last] at h2

omit hE HS in
theorem rel_typed {n : ℕ} {Γ : Ctx ζ 0 0 n} {r y x : Expr ζ 0 n} {i : Var n}
    (hr : E[Γ] ⊢ r : .forallE (.var i) (.forallE (.var i.castSucc) (.sort .zero)))
    (hy : E[Γ] ⊢ y : .var i) (hx : E[Γ] ⊢ x : .var i) :
    E[Γ] ⊢ .app (.app r y) x : .sort .zero := by
  have h1 : E[Γ] ⊢ .app r y : .forallE (.var i) (.sort .zero) := by
    simpa [Expr.inst, Expr.subst, Subst.id] using app_typed hr hy
  exact app_typed (t' := .sort .zero) h1 hx

omit hE HS in
theorem fam_typed {n : ℕ} {Γ : Ctx ζ 0 0 n} {f y : Expr ζ 0 n} {i j : Var n}
    (hf : E[Γ] ⊢ f : .forallE (.var i) (.app (.var j.castSucc) (.var (Fin.last n))))
    (hy : E[Γ] ⊢ y : .var i) : E[Γ] ⊢ .app f y : .app (.var j) y := by
  simpa [Expr.inst, Expr.subst, Subst.id] using app_typed hf hy

omit hE HS in
/-- The two sides of an equation with a member are equal. -/
theorem eq_of_mem {ηeq : Head ζ (.inductive Eq.sig)} (heq : EqValid H ηeq) {n : ℕ} {Γ : Ctx ζ 0 0 n}
    {γ : Fin n → M.Obj} {l : Level 0} {α a b : Expr ζ 0 n} {o : M.Obj}
    (hα : M.Mem (den E M H ν0 Γ α γ) (M.decode (sortVal M ν0 l)))
    (ha : M.Mem (den E M H ν0 Γ a γ) (M.decode (den E M H ν0 Γ α γ)))
    (hb : M.Mem (den E M H ν0 Γ b γ) (M.decode (den E M H ν0 Γ α γ)))
    (ho : M.Mem o (M.decode (den E M H ν0 Γ (Quot.eqApp ηeq l α a b) γ))) :
    den E M H ν0 Γ a γ = den E M H ν0 Γ b γ := by
  obtain ⟨c, hc, hcc⟩ := heq (fun i => Level.eval ν0 ((![l] : Fin 1 → Level 0) i))
    (fun p => den E M H ν0 Γ ((![α, a] : Fin 2 → Expr ζ 0 n) p) γ)
    (fun i => den E M H ν0 Γ ((![b] : Fin 1 → Expr ζ 0 n) i) γ) (mem_sortVal_iff.1 hα) ha hb
  rw [Quot.eqApp, den_ind] at ho
  erw [hc, M.decode_tyVal] at ho
  obtain ⟨z, -⟩ := ho
  exact hcc.1 ⟨z⟩

/-- **A proof of the unfolding equation gives it in the model.** -/
theorem fixEq_of_term {ηeq : Head ζ (.inductive Eq.sig)} (heq : EqValid H ηeq) {u v : Level 0}
    {W : Expr ζ 0 3} {b p : Expr ζ 0 0} (hb : E[.nil] ⊢ b : fixTy u v W)
    (hp : E[.nil] ⊢ p : eqnTy ηeq u v W b) :
    FixEq E H u v W (den E M H ν0 .nil b Fin.elim0) := by
  intro γ F x hγ mF mx
  obtain ⟨_, hT⟩ := hb.regular
  obtain ⟨_, hTp⟩ := hp.regular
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
  obtain ⟨⟨_, t5⟩, ⟨_, p5⟩⟩ := p4.forallE_inv
  have hΓ6 := hΓ5.snoc ⟨_, t5⟩
  obtain ⟨-, ⟨_, q0⟩⟩ := hTp.forallE_inv
  obtain ⟨-, ⟨_, q1⟩⟩ := q0.forallE_inv
  obtain ⟨-, ⟨_, q2⟩⟩ := q1.forallE_inv
  obtain ⟨-, ⟨_, q3⟩⟩ := q2.forallE_inv
  obtain ⟨-, ⟨_, q4⟩⟩ := q3.forallE_inv
  obtain ⟨-, ⟨_, q5⟩⟩ := q4.forallE_inv
  -- the typing of `b α C r h F`
  have b1 := app_var_last hΓ0 ⟨_, t0⟩ hb
  have b2 := app_var_last hΓ1 ⟨_, t1⟩ b1
  have b3 := app_var_last hΓ2 ⟨_, t2⟩ b2
  have b4 := app_var_last hΓ3 ⟨_, t3⟩ b3
  have b5 : E[(((Γ3 u v).snoc W).snoc funTy)] ⊢ app5E b (by omega) : .forallE #0 (.app #1 #5) :=
    app_var_last hΓ4 ⟨_, t4⟩ b4
  -- the typing of the induction hypothesis
  have v0 : E[Γ6 u v W] ⊢ #0 : .sort u := var_of_get hΓ6 0 rfl
  have hΔ7 := hΓ6.snoc ⟨_, v0⟩
  have r7 : E[(Γ6 u v W).snoc #0] ⊢ .app (.app #2 #6) #5 : .sort .zero :=
    rel_typed (var_of_get hΔ7 2 rfl) (var_of_get hΔ7 6 rfl) (var_of_get hΔ7 5 rfl)
  have hΔ8 := hΔ7.snoc ⟨_, r7⟩
  have c8 : E[((Γ6 u v W).snoc #0).snoc (.app (.app #2 #6) #5)] ⊢ .app #1 #6 : .sort v :=
    app_typed (t := #0) (t' := .sort v) (var_of_get hΔ8 1 rfl) (var_of_get hΔ8 6 rfl)
  have b8 : E[((Γ6 u v W).snoc #0).snoc (.app (.app #2 #6) #5)] ⊢ .app (app5E b (by omega)) #6 : .app #1 #6 :=
    fam_typed (f := app5E b (by omega)) (((b5.wk _).wk _).wk _) (var_of_get hΔ8 6 rfl)
  have c7 := Defeq.forallEDF r7 c8 c8
  have b7 := Defeq.lamDF r7 c8 c8 b8 b8
  have b6 := Defeq.lamDF v0 c7 c7 b7 b7
  -- the types on the other side
  have w0 : E[(((Γ3 u v).snoc W))] ⊢ #0 : .sort u := var_of_get hΓ4 0 rfl
  have hΘ5 := hΓ4.snoc ⟨_, w0⟩
  have w5 : E[(((Γ3 u v).snoc W).snoc #0)] ⊢ #0 : .sort u := var_of_get hΘ5 0 rfl
  have hΘ6 := hΘ5.snoc ⟨_, w5⟩
  have w6 : E[(((Γ3 u v).snoc W).snoc #0).snoc #0] ⊢ .app (.app #2 #5) #4 : .sort .zero :=
    rel_typed (var_of_get hΘ6 2 rfl) (var_of_get hΘ6 5 rfl) (var_of_get hΘ6 4 rfl)
  have hΘ7 := hΘ6.snoc ⟨_, w6⟩
  have w7 : E[((((Γ3 u v).snoc W).snoc #0).snoc #0).snoc (.app (.app #2 #5) #4)] ⊢ .app #1 #5 : .sort v :=
    app_typed (t := #0) (t' := .sort v) (var_of_get hΘ7 1 rfl) (var_of_get hΘ7 5 rfl)
  have w6' := Defeq.forallEDF w6 w7 w7
  -- the values
  have g5 := ctxVal_mem hγ mF
  have mx6 : M.Mem x (M.decode (den E M H ν0 (((Γ3 u v).snoc W).snoc funTy) #0
      (Fin.snoc (α := fun _ => M.Obj) γ F))) := by rw [den_var]; exact mx
  have g6 := ctxVal_mem g5 mx6
  have key : den E M H ν0 (Γ6 u v W) (.forallE #0 (.forallE (.app (.app #2 #6) #5) (.app #1 #6)))
      (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) γ F) x) =
      den E M H ν0 (((Γ3 u v).snoc W).snoc #0) ihTy (Fin.snoc (α := fun _ => M.Obj) γ x) := by
    refine den_pi_congr hE hΔ7 hΘ6 c7 w6' (by simp only [den_var]; rfl) fun y _ => ?_
    refine den_pi_congr hE hΔ8 hΘ7 c8 w7 (by simp only [den_app, den_var]; rfl) fun q _ => ?_
    simp only [den_app, den_var]; rfl
  refine ⟨den E M H ν0 (Γ6 u v W) (ihTm b)
    (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) γ F) x), ?_, fun y q my mq => ?_, ?_⟩
  · rw [← key]; exact (snd hE HS hΓ6 b6 g6).2
  · have my7 : M.Mem y (M.decode (den E M H ν0 (Γ6 u v W) #0
        (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) γ F) x))) := by
      rw [den_var]; exact my
    have g7 := ctxVal_mem g6 my7
    rw [app_den_lam hE HS hΓ6 ⟨_, v0⟩ b7 g6 my7,
      app_den_lam hE HS hΔ7 ⟨_, r7⟩ b8 g7 (by simp only [den_app, den_var]; exact mq)]
    simp only [den_app, den_var, den_wkClosed hE hb hΔ8]
    rfl
  · -- the equation at the values
    obtain ⟨α, C, r, h, rfl⟩ := eq_snoc4 γ
    have hγ' := hγ
    obtain ⟨⟨⟨⟨-, m0⟩, m1⟩, m2⟩, m3⟩ := hγ'
    simp only [Fin.init_snoc] at m0 m1 m2
    rw [Fin.init_snoc] at m3
    change M.Mem α _ at m0
    change M.Mem C _ at m1
    change M.Mem r _ at m2
    change M.Mem h _ at m3
    have h0 : CtxVal E M H ν0 (Ctx.nil : Ctx ζ 0 0 0) Fin.elim0 := trivial
    have h1 := ctxVal_mem h0 m0
    have h2 := ctxVal_mem h1 m1
    have h3 := ctxVal_mem h2 m2
    have e0 := (snd hE HS hΓ0 hp h0).2
    have e1 := mem_appM hE HS hΓ0 t0 q0 h0 e0 m0
    have e2 := mem_appM hE HS hΓ1 t1 q1 h1 e1 m1
    have e3 := mem_appM hE HS hΓ2 t2 q2 h2 e2 m2
    have e4 := mem_appM hE HS hΓ3 t3 q3 h3 e3 m3
    have e5 := mem_appM hE HS hΓ4 t4 q4 hγ e4 mF
    have e6 := mem_appM hE HS hΓ5 t5 q5 g5 e5 mx6
    have c6 : E[Γ6 u v W] ⊢ .app #1 #5 : .sort v :=
      app_typed (t := #0) (t' := .sort v) (var_of_get hΓ6 1 rfl) (var_of_get hΓ6 5 rfl)
    have l6 : E[Γ6 u v W] ⊢ .app (app5E b (by omega)) #5 : .app #1 #5 := app_var_last hΓ5 ⟨_, t5⟩ b5
    have mc := (snd hE HS hΓ6 c6 g6).2
    rw [den_sort] at mc
    obtain ⟨-, a1⟩ := t4.forallE_inv
    obtain ⟨_, a1⟩ := a1
    obtain ⟨⟨_, a2⟩, ⟨_, a3⟩⟩ := a1.forallE_inv
    have mx4 : M.Mem x (M.decode (den E M H ν0 ((Γ3 u v).snoc W) #0
        (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj)
          (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 α) C) r) h))) := by
      rw [den_var]; exact mx
    have k1 := mem_appM hE HS hΓ4 w0 a1 hγ mF mx4
    have k2 := mem_appM hE HS hΘ5 a2 a3 (ctxVal_mem hγ mx4) k1 (a := den E M H ν0 (Γ6 u v W) (ihTm b) _)
      (by rw [← key]; exact (snd hE HS hΓ6 b6 g6).2)
    have ml := (snd hE HS hΓ6 l6 g6).2
    have fin := eq_of_mem heq mc ml (by simp only [den_app, den_var] at k2 ⊢; exact k2) e6
    simp only [den_app, den_var, den_wkClosed hE hb hΓ6] at fin
    exact fin

end sem

end NaturalModel.Struct3.WfFix

/-! ## The step of the certified environment -/

namespace NaturalModel.Struct3.Certd

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams)
open NaturalModel.Struct3.PropAx (EpSnoc)
open NaturalModel.Struct3.WfFix

universe u

variable {M : StructModel.{u}} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)}
  {Q : QuotModel M} {Ind : IndInterp M} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ}
  {C : HeadClass ζ}

/-- **`WellFounded.fix`**: a constant of any kind (axiom, opaque constant, definition) with the type of
`WellFounded.fix` at each universe instance, whose value `v` satisfies the unfolding equation in the
model, where `W` implies well-foundedness. Its realizer is `fixT`. -/
theorem snocWfFix (h : Certd S Q Ind E H Ep C) (hfl : ρ.fl = defaultFlags) {kind : ConstKind} {nl : ℕ}
    {entry : Entry ζ (.const kind nl)} {v : SigSem M (.const kind nl)} (hE' : EnvWF (E.snoc entry))
    (hM' : Models Q Ind (E.snoc entry) (H.snoc v)) (a b : (Fin nl → Level 0) → Level 0)
    (W : (Fin nl → Level 0) → Expr ζ 0 3)
    (hT : ∀ ls : Fin nl → Level 0, entry.constType{ls} = fixTy (a ls) (b ls) (W ls))
    (hv : ∀ ls : Fin nl → Level 0, M.Mem (v fun i => (ls i).eval ν0)
      (M.decode (den E M H ν0 .nil (fixTy (a ls) (b ls) (W ls)) Fin.elim0)))
    (hW : ∀ ls, WfSem E H (a ls) (b ls) (W ls))
    (hu : ∀ ls : Fin nl → Level 0, FixEq E H (a ls) (b ls) (W ls) (v fun i => (ls i).eval ν0)) :
    Certd S Q Ind (E.snoc entry) (H.snoc v) (EpSnoc Ep fixT) (C.snoc True) :=
  h.snocGiven hE' hM' fixT_closed fun ls l hl hl0 => by
    rw [hT ls] at hl ⊢
    exact comp_fixT h.wf (h.sound ν0) hfl hl hl0 (hv ls) (hW ls) (hu ls)

/-- **`WellFounded.fix` as a definition `b`**, whatever `b` is (in Lean 4.38 it uses
`Classical.choice`): enough are, at each universe instance, a closed term `t` for the induction along
`r` into propositions (`WellFounded.induction`) and a closed proof `p` of the unfolding equation
(`WellFounded.fix_eq`). -/
theorem snocWfFixDef (h : Certd S Q Ind E H Ep C) (hfl : ρ.fl = defaultFlags) {nl : ℕ}
    {T b : Expr ζ nl 0} (hE' : EnvWF (E.snoc (.def T b))) {ηeq : Head ζ (.inductive Eq.sig)}
    (heq : (E.get ηeq).block = Eq.block) (u v : (Fin nl → Level 0) → Level 0)
    (W : (Fin nl → Level 0) → Expr ζ 0 3)
    (hT : ∀ ls : Fin nl → Level 0, T{ls} = fixTy (u ls) (v ls) (W ls))
    (t p : (Fin nl → Level 0) → Expr ζ 0 0)
    (ht : ∀ ls, E[.nil] ⊢ t ls : indTy (u ls) (v ls) (W ls))
    (hp : ∀ ls, E[.nil] ⊢ p ls : eqnTy ηeq (u ls) (v ls) (W ls) (b{ls})) :
    Certd S Q Ind (E.snoc (.def T b)) (H.snoc (sig := .const .def nl) (defSem E M H b))
      (EpSnoc Ep fixT) (C.snoc True) := by
  have hb : E[.nil] ⊢ b : T := (entryWF_of_snoc hE').value
  have e : ∀ ls : Fin nl → Level 0, den E M H ν0 .nil (b{ls}) Fin.elim0 =
      defSem E M H b fun i => (ls i).eval ν0 := fun ls =>
    den_instLevel M H ls ν0 h.wf (Γ := .nil) .nil hb Fin.elim0
  have hbl : ∀ ls : Fin nl → Level 0, E[.nil] ⊢ b{ls} : fixTy (u ls) (v ls) (W ls) := fun ls => by
    rw [← hT ls]; exact hb.instLevel ls
  have hEq : EqValid H ηeq := Ind.eqValid _ h.wf ((h.model.ok h.wf).ind _) heq
  refine h.snocWfFix hfl hE' h.model.defn u v W hT (fun ls => ?_)
    (fun ls => wfSem_of_term h.wf (h.sound ν0) (ht ls)) fun ls => ?_
  · rw [← e]; exact (snd h.wf (h.sound ν0) .nil (hbl ls) trivial).2
  · rw [← e]; exact fixEq_of_term h.wf (h.sound ν0) hEq (hbl ls) (hp ls)

end NaturalModel.Struct3.Certd
