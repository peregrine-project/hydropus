import NaturalModel.Struct3.Fund

/-!
# The semantic judgement of the erasure relation, and its case lemmas

`RealP P Γ e T tb`: the term `tb` of λ□ realises the typed term `e` at `T`, for the valuations and
realizer lists that a predicate `P` accepts. The judgement does not mention an erasure; the judgement
`Real` of `Struct3/Fund.lean` is the instance at `RCtx` and `erS` (`real_iff`).

The case lemmas hold for arbitrary realizers of the parts:

* `realP_proof`, `realP_type`, `realP_arity`: a proof, a type, and a term whose type denotes an arity
  (`ArityC`) are realised by `□`;
* `realP_unboxed`, `realP_lamP`: a proof is realised by every term that halts with closed final
  values, in particular by every scoped `λ`;
* `realP_var`, `realP_app`, `realP_lam`;
* `realP_let`: a kept `let`, without a typing premise for the body under the binder;
* `realP_conv`, `realP_convTerm`: conversion of the type and of the term.
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev Final ErParams ev_app_lambda final_lambda final_box
  substl_box substl_app substl_lambda substl_bvar csubst_substl1 substl1)
open NaturalModel.Struct3

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  (S : AsmStruct M (kleene.{u} ρ))

variable (E H) in
/-- `tb` realises `e` at `T`, for every valuation `γ` and realizer list `σ` that `P` accepts. -/
def RealP {n : Nat} (P : (Fin n → M.Obj) → List LBTerm → Prop) (Γ : Ctx ζ 0 0 n)
    (e T : Expr ζ 0 n) (tb : LBTerm) : Prop :=
  ∀ γ σ, P γ σ → Comp S (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ e γ) (substl σ tb)

/-- The judgement `Real` is the instance at `RCtx` and `erS`. -/
theorem real_iff (Ep : ErParams ζ) (pf : ProofOracle ζ) {n : Nat} (Γ : Ctx ζ 0 0 n)
    (e T : Expr ζ 0 n) :
    Real E H S Ep pf Γ e T ↔ RealP E H S (RCtx E H S Γ) Γ e T (erS Ep pf Γ e) := Iff.rfl

variable (E H) in
/-- What the case lemmas use of the predicate on valuations and realizer lists. -/
structure EnvOK {n : Nat} (P : (Fin n → M.Obj) → List LBTerm → Prop) (Γ : Ctx ζ 0 0 n) : Prop where
  val : ∀ γ σ, P γ σ → CtxVal E M H ν0 Γ γ
  closed : ∀ γ σ, P γ σ → ∀ t ∈ σ, closedn 0 t = true

theorem envOK_rctx {n : Nat} (Γ : Ctx ζ 0 0 n) : EnvOK E H (RCtx E H S Γ) Γ :=
  ⟨fun _ _ h => rctx_ctxVal h, fun _ _ h => rctx_closed h⟩

theorem substl_letIn : ∀ (σ : List LBTerm) (na : BinderName) (a b : LBTerm),
    substl σ (.letIn na a b) = .letIn na (substl σ a) (substl1 σ b)
  | [], _, _, _ => rfl
  | _ :: σ, na, _, _ => substl_letIn σ na _ _

section Cases

variable {S} {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop}
variable (hE : EnvWF E) (HS : HeadSound E M H ν0) (hP : EnvOK E H P Γ) (hΓ : E[Γ] ⊢ ok)
include hE HS hP hΓ

/-- **Boxed proof.** -/
theorem realP_proof {e T : Expr ζ 0 n} {l : Level 0} (he : E[Γ] ⊢ e : T)
    (hT : E[Γ] ⊢ T : .sort l) (hl : l.eval ν0 = 0) : RealP E H S P Γ e T .box := by
  intro γ σ hσ
  have hγ := hP.val γ σ hσ
  rw [substl_box]
  refine compR_val ρ (val_box ρ) ((S.relO_zero ?_ _).2 (snd hE HS hΓ he hγ).2)
  rw [decode_of_typ hE HS hΓ hT hγ]
  exact hl

/-- **Unboxed proof.** A proof may be erased to any term that halts with closed final values: a
proposition has the total relation. -/
theorem realP_unboxed {e T : Expr ζ 0 n} {l : Level 0} (he : E[Γ] ⊢ e : T)
    (hT : E[Γ] ⊢ T : .sort l) (hl : l.eval ν0 = 0) {tb : LBTerm}
    (hh : ∀ γ σ, P γ σ → (∃ w, Ev ρ (substl σ tb) w) ∧ ∀ w, Ev ρ (substl σ tb) w → Val ρ w) :
    RealP E H S P Γ e T tb := by
  intro γ σ hσ
  have hγ := hP.val γ σ hσ
  refine ⟨(hh γ σ hσ).1, fun w hw => ⟨(hh γ σ hσ).2 w hw, (S.relO_zero ?_ _).2 (snd hE HS hΓ he hγ).2⟩⟩
  rw [decode_of_typ hE HS hΓ hT hγ]
  exact hl

/-- **Unboxed proof that is a `λ`** (the body is not run: any scoped body). -/
theorem realP_lamP {e T : Expr ζ 0 n} {l : Level 0} (he : E[Γ] ⊢ e : T)
    (hT : E[Γ] ⊢ T : .sort l) (hl : l.eval ν0 = 0) {tb : LBTerm}
    (hc : ∀ γ σ, P γ σ → closedn σ.length (.lambda .anon tb) = true) :
    RealP E H S P Γ e T (.lambda .anon tb) := by
  refine realP_unboxed hE HS hP hΓ he hT hl fun γ σ hσ => ?_
  have hcl : closedn 0 (substl σ (.lambda .anon tb)) = true :=
    TargetLift.closedn_substl _ _ 0 (hP.closed γ σ hσ) (by rw [Nat.zero_add]; exact hc γ σ hσ)
  rw [substl_lambda] at hcl ⊢
  exact ⟨⟨_, (final_lambda ρ _ _).1⟩, fun w hw => by
    rw [(final_lambda ρ _ _).2 w hw]; exact ⟨final_lambda ρ _ _, hcl⟩⟩

/-- **Boxed type**: a term whose type is a sort. -/
theorem realP_type {e : Expr ζ 0 n} {l : Level 0} (he : E[Γ] ⊢ e : .sort l) :
    RealP E H S P Γ e (.sort l) .box := by
  intro γ σ hσ
  have hγ := hP.val γ σ hσ
  rw [substl_box]
  have hm := (snd hE HS hΓ he hγ).2
  rw [den_sort, decode_sortVal] at hm ⊢
  exact compR_val ρ (val_box ρ) (S.relO_univ.2 ⟨hm, rfl⟩)

/-- **Conversion of the type.** -/
theorem realP_conv {e T₁ T₂ : Expr ζ 0 n} {l : Level 0} {tb : LBTerm}
    (hT : E[Γ] ⊢ T₁ ≡ T₂ : .sort l) (h : RealP E H S P Γ e T₁ tb) : RealP E H S P Γ e T₂ tb := by
  intro γ σ hσ
  rw [← (snd hE HS hΓ hT (hP.val γ σ hσ)).1]
  exact h γ σ hσ

/-- **Conversion of the term**: an erasure of a term is an erasure of every term convertible to it. -/
theorem realP_convTerm {e e' T : Expr ζ 0 n} {tb : LBTerm} (hc : E[Γ] ⊢ e ≡ e' : T)
    (h : RealP E H S P Γ e' T tb) : RealP E H S P Γ e T tb := by
  intro γ σ hσ
  rw [(snd hE HS hΓ hc (hP.val γ σ hσ)).1]
  exact h γ σ hσ

/-- **Application**, for any realizers of the parts. -/
theorem realP_app {f a t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} {tf ta : LBTerm}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (ha : E[Γ] ⊢ a : t)
    (hl : l₂.eval ν0 ≠ 0) (ihf : RealP E H S P Γ f (.forallE t t') tf)
    (iha : RealP E H S P Γ a t ta) : RealP E H S P Γ (.app f a) (t'.inst a) (.app tf ta) := by
  have hΓt := hΓ.snoc ⟨_, ht⟩
  intro γ σ hσ
  have hγ := hP.val γ σ hσ
  rw [substl_app]
  have CF := ihf γ σ hσ
  have CA := iha γ σ hσ
  refine compR_app ρ CF.1 CA.1 fun wf wa hwf hwa => ?_
  obtain ⟨_, hrf⟩ := CF.2 wf hwf
  obtain ⟨hva, x, hx, hrx⟩ := CA.2 wa hwa
  rw [den_forallE_eq hE hΓt ht', M.decode_tyVal] at hrf
  obtain ⟨y, hy, hry⟩ := hrf
  have hk := (S.rel_pi _ _ hl y wf).1 hry
  have C := hk.2 x wa hva hrx
  refine compR_mono ρ (fun w hw => ?_) C
  have hy' : M.piElt _ _ _ (M.piEquiv _ _ y) = y := (M.piEquiv _ _).symm_apply_apply y
  rw [den_app, ← hy, ← hx, ← hy', M.app_enc _ hl _ _ x, (substFacts hE).inst hΓ ht' ha γ, ← hx,
    decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ x)]
  exact S.relO_enc.2 hw

/-- **`λ`**, for any realizer of the body. `P'` accepts the extensions of what `P` accepts. -/
theorem realP_lam {t : Expr ζ 0 n} {e' t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} {tb : LBTerm}
    {P' : (Fin (n + 1) → M.Obj) → List LBTerm → Prop}
    (hP' : ∀ γ σ x w, P γ σ → Val ρ w → S.RelO (M.decode (den E M H ν0 Γ t γ)) x w →
      P' (Fin.snoc (α := fun _ => M.Obj) γ x) (w :: σ))
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (he' : E[Γ.snoc t] ⊢ e' : t')
    (hl : l₂.eval ν0 ≠ 0) (hc : ∀ γ σ, P γ σ → closedn σ.length (.lambda .anon tb) = true)
    (ih : RealP E H S P' (Γ.snoc t) e' t' tb) :
    RealP E H S P Γ (.lam t e') (.forallE t t') (.lambda .anon tb) := by
  have hΓt := hΓ.snoc ⟨_, ht⟩
  intro γ σ hσ
  have hγ := hP.val γ σ hσ
  have hσc := hP.closed γ σ hσ
  have hcl : closedn 0 (substl σ (.lambda .anon tb)) = true :=
    TargetLift.closedn_substl _ _ 0 hσc (by rw [Nat.zero_add]; exact hc γ σ hσ)
  rw [substl_lambda] at hcl ⊢
  have hv : Val ρ (.lambda .anon (substl1 σ tb)) := ⟨final_lambda ρ _ _, hcl⟩
  refine compR_val ρ hv ?_
  have iht' : Sound E M H ν0 (Γ.snoc t) t' t' (.sort l₂) := fun γ hγ => snd hE HS hΓt ht' hγ
  have ihe' : Sound E M H ν0 (Γ.snoc t) e' e' t' := fun γ hγ => snd hE HS hΓt he' hγ
  choose g hg using body_mem hγ iht' ihe'
  rw [den_lam_eq hE hΓt he' ht', M.lam_eq _ hl _ g (fun x => (hg x).symm),
    den_forallE_eq hE hΓt ht', M.decode_tyVal]
  refine S.relO_enc.2 ((S.rel_pi _ _ hl _ _).2 ⟨hv, fun x vx hvx hrx => ?_⟩)
  rw [ModelCore.piElt, (M.piEquiv _ _).apply_symm_apply]
  have hσ' := hP' γ σ _ vx hσ hvx (S.relO_enc.2 hrx)
  have C := ih _ _ hσ'
  rw [decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ x), ← hg x] at C
  have C' := compR_mono ρ (fun w hw => S.relO_enc.1 hw) C
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := C'.1
    exact ⟨r, (ev_app_lambda ρ hvx.1).2 (by rwa [csubst_substl1 hvx.2 _ _ hσc])⟩
  · have h' := (ev_app_lambda ρ hvx.1).1 hr
    rw [csubst_substl1 hvx.2 _ _ hσc] at h'
    exact C'.2 r h'

omit hE HS hΓ in
/-- **Kept `let`.** The body is realised for the lists that extend an accepted list by a realizer
of the value; no typing premise and no condition on levels. `ihb` speaks of the instantiated body,
which is what Metalean types. -/
theorem realP_let {t t₀ v r : Expr ζ 0 n} {e' : Expr ζ 0 (n + 1)} {va tb : LBTerm}
    {P' : (Fin n → M.Obj) → List LBTerm → Prop}
    (hP' : ∀ γ σ w, P γ σ → Val ρ w →
      S.RelO (M.decode (den E M H ν0 Γ t γ)) (den E M H ν0 Γ v γ) w → P' γ (w :: σ))
    (ihv : RealP E H S P Γ v t va) (ihb : RealP E H S P' Γ (e'.inst v) r tb) :
    RealP E H S P Γ (.letE t₀ v e') r (.letIn .anon va tb) := by
  intro γ σ hσ
  rw [den_letE, substl_letIn]
  have CV := ihv γ σ hσ
  have hσc := hP.closed γ σ hσ
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨w, hw⟩ := CV.1
    obtain ⟨hvw, hrw⟩ := CV.2 w hw
    obtain ⟨r, hr⟩ := (ihb γ (w :: σ) (hP' γ σ w hσ hvw hrw)).1
    exact ⟨r, Ev.mk (.zeta hw (by rwa [csubst_substl1 hvw.2 _ _ hσc]))⟩
  · have hi := hr.inv
    cases hi with
    | zeta hw hres =>
      obtain ⟨hvw, hrw⟩ := CV.2 _ hw
      rw [csubst_substl1 hvw.2 _ _ hσc] at hres
      exact (ihb γ (_ :: σ) (hP' γ σ _ hσ hvw hrw)).2 r hres
    | atom h => simp [lbAtom] at h

end Cases

/-! ### Arities: `□` realises every element of a type `Π … , Sort l` -/

/-- A code of the model that is a universe or a `Π` of positive level into such codes. -/
inductive ArityC : {ℓ : Nat} → M.U ℓ → Prop
  | univ (k : Nat) : ArityC (M.univ k)
  | pi {ℓ ℓ' : Nat} (A : M.U ℓ) (B : M.El A → M.U ℓ') (hl : ℓ' ≠ 0) :
      (∀ x, ArityC (B x)) → ArityC (M.pi A B)

/-- **`□` realises every element of an arity**: `□ v` evaluates to `□`. -/
theorem box_arity {ℓ : Nat} {c : M.U ℓ} (h : ArityC c) : ∀ x : M.El c, S.Rel c x .box := by
  induction h with
  | univ k => exact fun x => (S.rel_univ k x _).2 rfl
  | pi A B hl _ ih =>
    intro f
    refine (S.rel_pi A B hl f _).2 ⟨val_box ρ, fun x vx hvx _ => ?_⟩
    have hb : Ev ρ (.app .box vx) .box := Ev.box (final_box ρ).1 hvx.1.1
    exact ⟨⟨_, hb⟩, fun w hw => by rw [Ev.det hw hb]; exact ⟨val_box ρ, ih x _⟩⟩

/-- **Boxed arity**: a term whose type denotes an arity is erased to `□`. -/
theorem realP_arity {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop}
    (hE : EnvWF E) (HS : HeadSound E M H ν0) (hP : EnvOK E H P Γ) (hΓ : E[Γ] ⊢ ok)
    {e T : Expr ζ 0 n} (he : E[Γ] ⊢ e : T)
    (hA : ∀ γ, CtxVal E M H ν0 Γ γ → ArityC (M.decode (den E M H ν0 Γ T γ)).2) :
    RealP E H S P Γ e T .box := by
  intro γ σ hσ
  have hγ := hP.val γ σ hσ
  rw [substl_box]
  obtain ⟨x, hx⟩ := (snd hE HS hΓ he hγ).2
  exact compR_val ρ (val_box ρ) ⟨x, hx, box_arity S (hA γ hγ) x⟩

/-- **Variable**, at every level: a kept data variable, a kept type variable, an unboxed proof. -/
theorem realP_var (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (v : Fin n) :
    RealP E H S (RCtx E H S Γ) Γ (.var v) (Γ.get v) (.bvar (n - 1 - v.val)) := by
  intro γ σ hσ
  obtain ⟨hj, hv, hr⟩ := rctx_get (substFacts hE) hΓ hσ v
  rw [substl_bvar _ _ (rctx_closed hσ) hj, den_var]
  exact compR_val ρ hv hr

end NaturalModel.E4
