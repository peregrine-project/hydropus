import NaturalModel.Struct3.Kleene
import NaturalModel.Struct3.Erase
import MetaleanExt.StructSemantics.Soundness

/-!
# The fundamental theorem of the assembly model, in total correctness

Over a structural model `M` with assembly structure `S : AsmStruct M (kleene ρ)`, an environment
`E`, head values `H` whose rules hold (`HeadSound`), an erasure of the heads `Ep` and a correct
proof oracle `pf` (`OracleOK`):

* `RCtx Γ γ σ`: `σ` (innermost first) is a list of closed final λ□ values realising the
  valuation `γ` of `Γ`;
* `Real Γ e T`: for every such `γ, σ`, the closed erasure `substl σ (erS Ep pf Γ e)` evaluates,
  and every result is a closed final value realising `den e γ` at `den T γ` (`Comp`).

Two uniform cases: a typed proof is erased to `□`, which realises it since a proposition has
the total relation (`real_proof`); a type is erased to `□`, which realises it in its universe
(`real_type`). The case lemmas: variables (`real_var`), conversion (`real_conv`), application
(`real_app`), `λ` (`real_lam`), `let` (`real_zeta`).
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev Final ErParams ev_app_lambda final_lambda
  substl_box substl_app substl_lambda substl_bvar csubst_substl1 substl1)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  (S : AsmStruct M (kleene.{u} ρ)) (Ep : ErParams ζ) (pf : ProofOracle ζ)

/-! ## Realizers of contexts -/

variable (E H) in
/-- `σ` (innermost variable first) realises the valuation `γ` of `Γ`. -/
def RCtx : {n : Nat} → Ctx ζ 0 0 n → (Fin n → M.Obj) → List LBTerm → Prop
  | _, .nil, _, σ => σ = []
  | _, .snoc Γ t, γ, σ => ∃ w σ', σ = w :: σ' ∧ RCtx Γ (Fin.init γ) σ' ∧ Val ρ w ∧
      S.RelO (M.decode (den E M H ν0 Γ t (Fin.init γ))) (γ (Fin.last _)) w

variable {S}

theorem rctx_ctxVal : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {σ : List LBTerm},
    RCtx E H S Γ γ σ → CtxVal E M H ν0 Γ γ
  | _, .nil, _, _, _ => trivial
  | _, .snoc _ _, _, _, h => by
    rw [RCtx] at h
    obtain ⟨_, _, _, h, _, hr⟩ := h
    exact ⟨rctx_ctxVal h, S.relO_mem hr⟩

theorem rctx_len : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {σ : List LBTerm},
    RCtx E H S Γ γ σ → σ.length = n
  | _, .nil, _, _, h => by rw [h]; rfl
  | _, .snoc _ _, _, _, h => by
    rw [RCtx] at h
    obtain ⟨_, _, rfl, h, _, _⟩ := h
    rw [List.length_cons, rctx_len h]

theorem rctx_closed : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {σ : List LBTerm},
    RCtx E H S Γ γ σ → ∀ t ∈ σ, closedn 0 t = true
  | _, .nil, _, _, h => by rw [h]; simp
  | _, .snoc _ _, _, _, h => by
    rw [RCtx] at h
    obtain ⟨_, _, rfl, h, hw, _⟩ := h
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hw.2
    · exact rctx_closed h t ht

theorem rctx_snoc {n : Nat} {Γ : Ctx ζ 0 0 n} {t : Expr ζ 0 n} {γ : Fin n → M.Obj}
    {σ : List LBTerm} {x : M.Obj} {w : LBTerm} (h : RCtx E H S Γ γ σ) (hw : Val ρ w)
    (hx : S.RelO (M.decode (den E M H ν0 Γ t γ)) x w) :
    RCtx E H S (Γ.snoc t) (Fin.snoc (α := fun _ => M.Obj) γ x) (w :: σ) :=
  by rw [RCtx]; exact ⟨w, σ, rfl, by simpa using h, hw, by simpa using hx⟩

theorem rctx_get (F : SubstFacts E M H ν0) : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ok →
    ∀ {γ : Fin n → M.Obj} {σ : List LBTerm}, RCtx E H S Γ γ σ → ∀ v : Fin n,
      ∃ hj : n - 1 - v.val < σ.length, Val ρ σ[n - 1 - v.val] ∧
        S.RelO (M.decode (den E M H ν0 Γ (Γ.get v) γ)) (γ v) σ[n - 1 - v.val]
  | 0, _, _, _, _, _, v => Fin.elim0 v
  | n + 1, .snoc Γ t, hΓ, γ, _, h, v => by
    rw [RCtx] at h
    obtain ⟨w, σ', rfl, hσ', hw, hr⟩ := h
    have hΓ' := hΓ.init
    obtain ⟨u, ht⟩ : E[Γ] ⊢ t typ := by cases hΓ with | snoc _ h => exact h
    cases v using Fin.lastCases with
    | last =>
      have h0 : n + 1 - 1 - (Fin.last n).val = 0 := by simp
      refine ⟨by simp, ?_⟩
      simp only [h0, List.getElem_cons_zero]
      refine ⟨hw, ?_⟩
      rw [Ctx.get_last]
      have e := F.wk hΓ' ⟨u, ht⟩ ht (Fin.init γ) (γ (Fin.last n))
      rw [Fin.snoc_init_self] at e
      rw [e]
      exact hr
    | cast v =>
      obtain ⟨hj, hv, hrv⟩ := rctx_get F hΓ' hσ' v
      have hk : n + 1 - 1 - (Fin.castSucc v).val = (n - 1 - v.val) + 1 := by
        have := v.isLt; simp only [Fin.val_castSucc]; omega
      refine ⟨by simp only [hk, List.length_cons]; omega, ?_⟩
      simp only [hk, List.getElem_cons_succ]
      refine ⟨hv, ?_⟩
      obtain ⟨u', hu'⟩ := CtxWF.get v hΓ'
      rw [Γ.get_snoc t v.castSucc (Nat.ne_of_lt v.isLt)]
      simp only [Fin.castLT_castSucc]
      have e := F.wk hΓ' ⟨u, ht⟩ hu' (Fin.init γ) (γ (Fin.last n))
      rw [Fin.snoc_init_self] at e
      rw [e]
      exact hrv

/-! ## The judgement -/

variable (S) in
/-- `t` computes a realizer of `o` at `T`. -/
def Comp (T : M.Ty) (o : M.Obj) (t : LBTerm) : Prop := CompR ρ (S.RelO T o) t

variable (E H S) in
/-- **The realizability judgement** in total correctness. -/
def Real {n : Nat} (Γ : Ctx ζ 0 0 n) (e T : Expr ζ 0 n) : Prop :=
  ∀ γ σ, RCtx E H S Γ γ σ →
    Comp S (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ e γ) (substl σ (erS Ep pf Γ e))

section Cases

variable {Ep pf} (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
include hE HS

theorem snd {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e₁ e₂ t : Expr ζ 0 n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) :
    den E M H ν0 Γ e₁ γ = den E M H ν0 Γ e₂ γ ∧
      M.Mem (den E M H ν0 Γ e₁ γ) (M.decode (den E M H ν0 Γ t γ)) :=
  soundness_env M H ν0 hE HS h hΓ γ hγ

/-- The semantic type of a type of sort `l`. -/
theorem decode_of_typ {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {T : Expr ζ 0 n} {l : Level 0}
    (hT : E[Γ] ⊢ T : .sort l) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) :
    M.decode (den E M H ν0 Γ T γ) = ⟨l.eval ν0, M.decodeAt (l.eval ν0) (den E M H ν0 Γ T γ)⟩ := by
  have h := (snd hE HS hΓ hT hγ).2
  rw [den_sort] at h
  exact decode_of_mem_sortVal h

include hpf in
/-- **Proofs** are erased to `□`, which realises them. -/
theorem real_proof {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e T : Expr ζ 0 n} {l : Level 0}
    (he : E[Γ] ⊢ e : T) (hT : E[Γ] ⊢ T : .sort l) (hl : l.eval ν0 = 0) : Real E H S Ep pf Γ e T := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  rw [erS_of_pf ((hpf Γ e T l hΓ he hT).2 hl), substl_box]
  refine compR_val ρ (val_box ρ) ((S.relO_zero ?_ _).2 (snd hE HS hΓ he hγ).2)
  rw [decode_of_typ hE HS hΓ hT hγ]
  exact hl

include hpf in
/-- A node that the oracle erases is realised. -/
theorem real_pf {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e T : Expr ζ 0 n}
    (he : E[Γ] ⊢ e : T) (hp : pf Γ e = true) : Real E H S Ep pf Γ e T := by
  obtain ⟨l, hT⟩ := he.regular
  exact real_proof hE HS hpf hΓ he hT ((hpf Γ e T l hΓ he hT).1 hp)

/-- **Types** erased to `□` realise themselves in their universe. -/
theorem real_type {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e : Expr ζ 0 n} {l : Level 0}
    (he : E[Γ] ⊢ e : .sort l) (hbox : erS Ep pf Γ e = .box) : Real E H S Ep pf Γ e (.sort l) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  rw [hbox, substl_box]
  have hm := (snd hE HS hΓ he hγ).2
  rw [den_sort, decode_sortVal] at hm ⊢
  exact compR_val ρ (val_box ρ) (S.relO_univ.2 ⟨hm, rfl⟩)

/-- **Conversion.** -/
theorem real_conv {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e T₁ T₂ : Expr ζ 0 n}
    {l : Level 0} (hT : E[Γ] ⊢ T₁ ≡ T₂ : .sort l) (h : Real E H S Ep pf Γ e T₁) :
    Real E H S Ep pf Γ e T₂ := by
  intro γ σ hσ
  rw [← (snd hE HS hΓ hT (rctx_ctxVal hσ)).1]
  exact h γ σ hσ

include hpf in
/-- **Variables.** -/
theorem real_var {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (v : Fin n) :
    Real E H S Ep pf Γ (.var v) (Γ.get v) := by
  obtain ⟨u, hu⟩ := CtxWF.get v hΓ
  by_cases hl : u.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ (.var hu) hu hl
  intro γ σ hσ
  have hpv : pf Γ (.var v) = false := by
    have := (hpf Γ (.var v) _ u hΓ (.var hu) hu).not.2 hl
    simpa using this
  rw [erS_var, boxIf_of_not hpv]
  have hlen := rctx_len hσ
  obtain ⟨hj, hv, hr⟩ := rctx_get (substFacts hE) hΓ hσ v
  rw [substl_bvar _ _ (rctx_closed hσ) hj, den_var]
  exact compR_val ρ hv hr

include hpf in
/-- **`let`**: a `let` is realised when its contractum is. -/
theorem real_zeta {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t v r : Expr ζ 0 n}
    {e' : Expr ζ 0 (n + 1)} {l : Level 0} (h : E[Γ] ⊢ .letE t v e' : r) (hr : E[Γ] ⊢ r : .sort l)
    (ih : Real E H S Ep pf Γ (e'.inst v) r) : Real E H S Ep pf Γ (.letE t v e') r := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ h hr hl
  intro γ σ hσ
  have hp : pf Γ (.letE t v e') = false := by
    simpa using (hpf Γ _ r l hΓ h hr).not.2 hl
  rw [erS_letE, boxIf_of_not hp, den_letE]
  exact ih γ σ hσ

include hpf in
/-- **Application.** -/
theorem real_app {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {f a t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (hf : E[Γ] ⊢ f : .forallE t t') (ha : E[Γ] ⊢ a : t)
    (hti : E[Γ] ⊢ t'.inst a : .sort l₂) (ihf : Real E H S Ep pf Γ f (.forallE t t'))
    (iha : Real E H S Ep pf Γ a t) : Real E H S Ep pf Γ (.app f a) (t'.inst a) := by
  have hΓt := hΓ.snoc ⟨_, ht⟩
  have happ : E[Γ] ⊢ .app f a : t'.inst a := .appDF ht ht' hf ha hti
  by_cases hl : l₂.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ happ hti hl
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hp : pf Γ (.app f a) = false := by simpa using (hpf Γ _ _ l₂ hΓ happ hti).not.2 hl
  rw [erS_app, boxIf_of_not hp, substl_app]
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

include hpf in
/-- **`λ`.** -/
theorem real_lam (hc : Ep.Closed) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    {e' t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (he' : E[Γ.snoc t] ⊢ e' : t')
    (ih : Real E H S Ep pf (Γ.snoc t) e' t') : Real E H S Ep pf Γ (.lam t e') (.forallE t t') := by
  have hΓt := hΓ.snoc ⟨_, ht⟩
  have hlam : E[Γ] ⊢ .lam t e' : .forallE t t' := .lamDF ht ht' ht' he' he'
  have hP : E[Γ] ⊢ .forallE t t' : .sort (l₁.imax l₂) := .forallEDF ht ht' ht'
  by_cases hl : l₂.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hlam hP (by rw [Level.eval_imax, hl, Nat.imax_zero_right])
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hp : pf Γ (.lam t e') = false := by
    have h0 : (l₁.imax l₂).eval ν0 ≠ 0 := by
      rw [Level.eval_imax]; exact ModelCore.imax_ne_zero hl
    simpa using (hpf Γ _ _ _ hΓ hlam hP).not.2 h0
  rw [erS_lam, boxIf_of_not hp, substl_lambda]
  have hσc := rctx_closed hσ
  have hlen := rctx_len hσ
  have hcl : closedn 0 (.lambda .anon (substl1 σ (erS Ep pf (Γ.snoc t) e'))) = true := by
    rw [← substl_lambda]
    refine TargetLift.closedn_substl _ _ 0 hσc ?_
    rw [hlen, Nat.zero_add]
    have := erS_closed (pf := pf) hc Γ (.lam t e')
    rwa [erS_lam, boxIf_of_not hp] at this
  have hv : Val ρ (.lambda .anon (substl1 σ (erS Ep pf (Γ.snoc t) e'))) := ⟨final_lambda ρ _ _, hcl⟩
  refine compR_val ρ hv ?_
  have iht' : Sound E M H ν0 (Γ.snoc t) t' t' (.sort l₂) := fun γ hγ => snd hE HS hΓt ht' hγ
  have ihe' : Sound E M H ν0 (Γ.snoc t) e' e' t' := fun γ hγ => snd hE HS hΓt he' hγ
  choose g hg using body_mem hγ iht' ihe'
  rw [den_lam_eq hE hΓt he' ht', M.lam_eq _ hl _ g (fun x => (hg x).symm),
    den_forallE_eq hE hΓt ht', M.decode_tyVal]
  refine S.relO_enc.2 ((S.rel_pi _ _ hl _ _).2 ⟨hv, fun x vx hvx hrx => ?_⟩)
  rw [ModelCore.piElt, (M.piEquiv _ _).apply_symm_apply]
  have hσ' := rctx_snoc hσ hvx (S.relO_enc.2 hrx)
  have C := ih _ _ hσ'
  rw [decode_of_typ hE HS hΓt ht' (rctx_ctxVal hσ'), ← hg x] at C
  have C' := compR_mono ρ (fun w hw => S.relO_enc.1 hw) C
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := C'.1
    exact ⟨r, (ev_app_lambda ρ hvx.1).2 (by rwa [csubst_substl1 hvx.2 _ _ hσc])⟩
  · have h' := (ev_app_lambda ρ hvx.1).1 hr
    rw [csubst_substl1 hvx.2 _ _ hσc] at h'
    exact C'.2 r h'

end Cases

end NaturalModel.Struct3
