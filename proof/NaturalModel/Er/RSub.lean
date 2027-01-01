import NaturalModel.Er.Judgement

/-!
# Realizers of a substitution

`RSub Γ s γ σ`: the list `σ` of closed values realises the substitution `s` into `Γ` at the
valuation `γ`. The two steps under a binder are `rsub_lift` (a `λ`) and `rsub_extend` (a kept `let`);
`realP_let_sub` is the case of a kept `let`.

`TypeEq.den_eq`, `den_types_eq`: convertible types, and so two types of one term, have the same
denotation. This is uniqueness of types (`Defeq.uniqTy`) with soundness. `realP_varS` is the case of
a variable.
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams substl_bvar)
open NaturalModel.Struct3

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  (S : AsmStruct M (kleene.{u} ρ))

/-! ## Two types of one term have the same denotation -/

/-- Convertible types have the same denotation. -/
theorem den_of_typeEq (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {T₁ T₂ : Expr ζ 0 n} (h : E[Γ] ⊢ T₁ ≡ T₂ typ) {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν0 Γ γ) : den E M H ν0 Γ T₁ γ = den E M H ν0 Γ T₂ γ := by
  induction h with
  | single hs => obtain ⟨_, hu⟩ := hs; exact (snd hE HS hΓ hu hγ).1
  | tail _ hs ih => obtain ⟨_, hu⟩ := hs; exact ih.trans (snd hE HS hΓ hu hγ).1

/-- **Two types of one term have the same denotation.** -/
theorem den_types_eq (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {e T₁ T₂ : Expr ζ 0 n} (h₁ : E[Γ] ⊢ e : T₁) (h₂ : E[Γ] ⊢ e : T₂)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) :
    den E M H ν0 Γ T₁ γ = den E M H ν0 Γ T₂ γ :=
  den_of_typeEq hE HS hΓ (Defeq.uniqTy hE hΓ h₁ h₂) hγ

/-- The type of a realised term may be replaced by a convertible one. -/
theorem realP_typeEq (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {P : (Fin n → M.Obj) → List LBTerm → Prop} (hP : EnvOK E H P Γ) (hΓ : E[Γ] ⊢ ok)
    {e T₁ T₂ : Expr ζ 0 n} {tb : LBTerm} (hT : E[Γ] ⊢ T₁ ≡ T₂ typ)
    (h : RealP E H S P Γ e T₁ tb) : RealP E H S P Γ e T₂ tb := by
  intro γ σ hσ
  rw [← den_of_typeEq hE HS hΓ hT (hP.val γ σ hσ)]
  exact h γ σ hσ

/-! ## Realizers of a substitution -/

variable (E H) in
/-- `σ` realises the substitution `s`: every variable of the scope has a typed value in `Γ` and
its entry of `σ` realises that value. For `s = Subst.id` this is `RCtx`. -/
def RSub {m n : Nat} (Γ : Ctx ζ 0 0 n) (s : Subst ζ 0 m n) (γ : Fin n → M.Obj)
    (σ : List LBTerm) : Prop :=
  CtxVal E M H ν0 Γ γ ∧ σ.length = m ∧ (∀ t ∈ σ, closedn 0 t = true) ∧
    ∀ v : Fin m, ∃ (T : Expr ζ 0 n) (hj : m - 1 - v.val < σ.length), (E[Γ] ⊢ (s v) : T) ∧
      Val ρ σ[m - 1 - v.val] ∧
      S.RelO (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ (s v) γ) σ[m - 1 - v.val]

theorem envOK_rsub {m n : Nat} (Γ : Ctx ζ 0 0 n) (s : Subst ζ 0 m n) :
    EnvOK E H (RSub E H S Γ s) Γ :=
  ⟨fun _ _ h => h.1, fun _ _ h => h.2.2.1⟩

/-- **Variable**: the value of the variable in the substitution is realised, at each of its types. -/
theorem realP_varS (hE : EnvWF E) (HS : HeadSound E M H ν0) {m n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {s : Subst ζ 0 m n} (v : Fin m) {T : Expr ζ 0 n} (hT : E[Γ] ⊢ (s v) : T) :
    RealP E H S (RSub E H S Γ s) Γ (s v) T (.bvar (m - 1 - v.val)) := by
  intro γ σ hσ
  obtain ⟨hγ, -, hcl, hs⟩ := hσ
  obtain ⟨T', hj, hT', hv, hr⟩ := hs v
  rw [substl_bvar _ _ hcl hj, den_types_eq hE HS hΓ hT hT' hγ]
  exact compR_val ρ hv hr

/-- **The step of a kept `let`**: a realizer of the value extends a realizer list of `s` to one of
`s.extend v'`. With `realP_let` this is the `letE` case of the fundamental theorem. -/
theorem rsub_extend {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {v' t : Expr ζ 0 n}
    (hv : E[Γ] ⊢ v' : t) {γ : Fin n → M.Obj} {σ : List LBTerm} {w : LBTerm}
    (h : RSub E H S Γ s γ σ) (hw : Val ρ w)
    (hr : S.RelO (M.decode (den E M H ν0 Γ t γ)) (den E M H ν0 Γ v' γ) w) :
    RSub E H S Γ (s.extend v') γ (w :: σ) := by
  obtain ⟨hγ, hlen, hcl, hs⟩ := h
  refine ⟨hγ, by simp [hlen], ?_, fun v => ?_⟩
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hw.2
    · exact hcl t ht
  cases v using Fin.lastCases with
  | last =>
    have h0 : m + 1 - 1 - (Fin.last m).val = 0 := by simp
    refine ⟨t, by simp, ?_⟩
    simp only [h0, List.getElem_cons_zero]
    have he : (s.extend v') (Fin.last m) = v' := by simp [Subst.extend]
    rw [he]
    exact ⟨hv, hw, hr⟩
  | cast v =>
    obtain ⟨T, hj, hT, hval, hrel⟩ := hs v
    have hk : m + 1 - 1 - (Fin.castSucc v).val = (m - 1 - v.val) + 1 := by
      have := v.isLt; simp only [Fin.val_castSucc]; omega
    refine ⟨T, by simp only [hk, List.length_cons]; omega, ?_⟩
    simp only [hk, List.getElem_cons_succ]
    have he : (s.extend v') (Fin.castSucc v) = s v := by simp [Subst.extend]
    rw [he]
    exact ⟨hT, hval, hrel⟩

/-- **The step of a `λ`**: a realizer of an element of the domain extends a realizer list of `s` to
one of `s.lift`. -/
theorem rsub_lift (hE : EnvWF E) {m n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Subst ζ 0 m n} {t : Expr ζ 0 n} (ht : E[Γ] ⊢ t typ) {γ : Fin n → M.Obj}
    {σ : List LBTerm} {x : M.Obj} {w : LBTerm} (h : RSub E H S Γ s γ σ) (hw : Val ρ w)
    (hr : S.RelO (M.decode (den E M H ν0 Γ t γ)) x w) :
    RSub E H S (Γ.snoc t) s.lift (Fin.snoc (α := fun _ => M.Obj) γ x) (w :: σ) := by
  obtain ⟨hγ, hlen, hcl, hs⟩ := h
  have F : SubstFacts E M H ν0 := substFacts hE
  obtain ⟨u, hu⟩ := ht
  refine ⟨⟨by simpa using hγ, by simpa using S.relO_mem hr⟩, by simp [hlen], ?_, fun v => ?_⟩
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hw.2
    · exact hcl t ht
  cases v using Fin.lastCases with
  | last =>
    have h0 : m + 1 - 1 - (Fin.last m).val = 0 := by simp
    refine ⟨t.wk, by simp, ?_⟩
    simp only [h0, List.getElem_cons_zero]
    have he : s.lift (Fin.last m) = .var (Fin.last n) := by simp [Subst.lift]
    have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨u, hu⟩
    have hvar := hΓt.var (Fin.last n)
    rw [Ctx.get_last] at hvar
    rw [he, F.wk hΓ ⟨u, hu⟩ hu γ x, den_var, Fin.snoc_last]
    exact ⟨hvar, hw, hr⟩
  | cast v =>
    obtain ⟨T, hj, hT, hval, hrel⟩ := hs v
    have hk : m + 1 - 1 - (Fin.castSucc v).val = (m - 1 - v.val) + 1 := by
      have := v.isLt; simp only [Fin.val_castSucc]; omega
    refine ⟨T.wk, by simp only [hk, List.length_cons]; omega, ?_⟩
    simp only [hk, List.getElem_cons_succ]
    have he : s.lift (Fin.castSucc v) = (s v).wk := by simp [Subst.lift]
    obtain ⟨_, hT'⟩ := hT.regular
    rw [he, F.wk hΓ ⟨u, hu⟩ hT' γ x, F.wk hΓ ⟨u, hu⟩ hT γ x]
    exact ⟨hT.wk t, hval, hrel⟩

/-- The body of a `let` under the delayed substitution. -/
theorem subst_extend_eq {m n : Nat} (s : Subst ζ 0 m n) (v : Expr ζ 0 n) (b : Expr ζ 0 (m + 1)) :
    (b.subst s.lift).inst v = b.subst (s.extend v) := by
  unfold Expr.inst
  rw [Expr.subst_subst, Subst.lift_comp_extend, Subst.comp_id]

/-- **Kept `let` with the delayed substitution**: the `letE` case of `er_fundamental`. -/
theorem realP_let_sub {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {t v : Expr ζ 0 m}
    {b : Expr ζ 0 (m + 1)} {t' r : Expr ζ 0 n} {va tb : LBTerm} (hv : E[Γ] ⊢ v.subst s : t')
    (ihv : RealP E H S (RSub E H S Γ s) Γ (v.subst s) t' va)
    (ihb : RealP E H S (RSub E H S Γ (s.extend (v.subst s))) Γ
      (b.subst (s.extend (v.subst s))) r tb) :
    RealP E H S (RSub E H S Γ s) Γ ((Expr.letE t v b).subst s) r (.letIn .anon va tb) := by
  have key := subst_extend_eq s (v.subst s) b
  have hsub : (Expr.letE t v b).subst s = .letE (t.subst s) (v.subst s) (b.subst s.lift) := by
    rfl
  rw [hsub]
  refine realP_let (t := t') (envOK_rsub S Γ s) (fun γ σ w hσ hw hr => rsub_extend S hv hσ hw ?_)
    ?_ (key ▸ ihb)
  · exact hr
  · exact ihv

end NaturalModel.E4
