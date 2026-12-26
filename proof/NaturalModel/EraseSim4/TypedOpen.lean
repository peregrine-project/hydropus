import NaturalModel.EraseSim4.TypedRel
import NaturalModel.EraseSim3.CaseFix

/-!
# The typed relation on open terms

`SRT Γ k σl σr`: closing substitutions of closed values related at the skeletons of the context
`Γ` (entry `i` closes `bvar i`). `ORT Γ A a b`: both sides closed under `Γ.length` binders, and
every closing instance by `SRT`-related substitutions is `CRT`-related at `A`, at every index.
`RzO Γ A b`: every closing instance of the right term evaluates only to realizers of `A` (the
obligation of the clauses that build a value: `□`, `λ`, fixpoints, constructors; the
fundamental theorem is its source for `er`).

Compatibility lemmas: `ort_bvar`, `ort_box`, `ort_app`, `ort_lam`, `ort_letIn`, `ort_letBeta`
(left `let`, right β-redex: the shape of `recLets` against `recApps`).
-/

namespace NaturalModel.EraseSim4

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real

section Def
variable (fl : WcbvFlags) (lenv : GlobalDeclarations) (T : TEnv)

/-- Typed closing substitutions. -/
def SRT (Γ : List TyC) (k : Nat) (σl σr : List LBTerm) : Prop :=
  σl.length = Γ.length ∧ σr.length = Γ.length ∧
    ∀ (i : Nat) (A : TyC) (l r : LBTerm), Γ[i]? = some A → σl[i]? = some l → σr[i]? = some r →
      CV fl lenv l r ∧ VRT fl lenv T k A l r

/-- The typed relation on open terms. -/
def ORT (Γ : List TyC) (A : TyC) (a b : LBTerm) : Prop :=
  closedn Γ.length a = true ∧ closedn Γ.length b = true ∧
    ∀ k σl σr, SRT fl lenv T Γ k σl σr → CRT fl lenv T k A (substl σl a) (substl σr b)

/-- The right term realizes `A` at every closing instance. -/
def RzO (Γ : List TyC) (A : TyC) (b : LBTerm) : Prop :=
  ∀ k σl σr, SRT fl lenv T Γ k σl σr → ∀ w i, LBEvalN fl lenv (substl σr b) w i → T.rz A w

end Def

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

theorem srt_mono {Γ : List TyC} {k k' : Nat} {σl σr : List LBTerm} (h : SRT fl lenv T Γ k σl σr)
    (hk : k' ≤ k) : SRT fl lenv T Γ k' σl σr :=
  ⟨h.1, h.2.1, fun i A l r hA hl hr =>
    ⟨(h.2.2 i A l r hA hl hr).1, vrt_mono (h.2.2 i A l r hA hl hr).2 hk⟩⟩

theorem srt_closed {Γ : List TyC} {k : Nat} {σl σr : List LBTerm} (h : SRT fl lenv T Γ k σl σr) :
    (∀ t ∈ σl, closedn 0 t = true) ∧ (∀ t ∈ σr, closedn 0 t = true) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  constructor
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have hΓ : Γ[i]? = some Γ[i] := List.getElem?_eq_getElem (by omega)
    exact (h₃ i _ _ σr[i] hΓ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))).1.1
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have hΓ : Γ[i]? = some Γ[i] := List.getElem?_eq_getElem (by omega)
    exact (h₃ i _ σl[i] _ hΓ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)).1.2.1

theorem srt_cons {Γ : List TyC} {A : TyC} {k : Nat} {σl σr : List LBTerm} {va wa : LBTerm}
    (h : SRT fl lenv T Γ k σl σr) (hcv : CV fl lenv va wa) (hr : VRT fl lenv T k A va wa) :
    SRT fl lenv T (A :: Γ) k (va :: σl) (wa :: σr) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨by simp [h₁], by simp [h₂], fun i B l r hB hl hr' => ?_⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hB hl hr'
    subst hB hl hr'; exact ⟨hcv, hr⟩
  | succ i =>
    simp only [List.getElem?_cons_succ] at hB hl hr'
    exact h₃ i B l r hB hl hr'

/-! ## Compatibility -/

theorem ort_bvar {Γ : List TyC} {i : Nat} {A : TyC} (hA : Γ[i]? = some A) :
    ORT fl lenv T Γ A (.bvar i) (.bvar i) := by
  have hi : i < Γ.length := (List.getElem?_eq_some_iff.mp hA).1
  refine ⟨by simp [closedn, hi], by simp [closedn, hi], fun k σl σr hσ => ?_⟩
  obtain ⟨cl, cr⟩ := srt_closed hσ
  obtain ⟨h₁, h₂, h₃⟩ := hσ
  have el : σl[i]? = some σl[i] := List.getElem?_eq_getElem (by omega)
  have er : σr[i]? = some σr[i] := List.getElem?_eq_getElem (by omega)
  obtain ⟨hcv, hr⟩ := h₃ i A _ _ hA el er
  rw [substl_bvar_of cl el, substl_bvar_of cr er]
  exact crt_of_vrt hcv.2.2.1 hcv.2.2.2 hr

theorem ort_box {Γ : List TyC} {b : LBTerm} (hcl : LenvClosed lenv)
    (hfl : fl.with_constructor_as_block = false) (hb : closedn Γ.length b = true)
    (hrz : RzO fl lenv T Γ .er b) : ORT fl lenv T Γ .er .box b := by
  refine ⟨rfl, hb, fun k σl σr hσ i hi w hw => ?_⟩
  obtain ⟨_, cr⟩ := srt_closed hσ
  have hcw := LBEval.closed hcl hfl hw.toEval (inst_closed cr hσ.2.1 hb)
  refine ⟨.box, by rw [substl_closed _ _ rfl]; exact .atom rfl, ?_⟩
  rw [vrt_eq]
  exact .er hcw hw.toEval.idem (hrz k σl σr hσ w i hw)

theorem ort_app (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Γ : List TyC} {A B : TyC} {f f' a a' : LBTerm} (hf : ORT fl lenv T Γ (.pi A B) f f')
    (ha : ORT fl lenv T Γ A a a') : ORT fl lenv T Γ B (.app f a) (.app f' a') := by
  refine ⟨by simp [closedn, hf.1, ha.1], by simp [closedn, hf.2.1, ha.2.1], fun k σl σr hσ => ?_⟩
  obtain ⟨cl, cr⟩ := srt_closed hσ
  rw [substl_app, substl_app]
  exact crt_app hcl hfl (inst_closed cl hσ.1 ha.1) (inst_closed cr hσ.2.1 ha.2.1)
    (hf.2.2 k σl σr hσ) (ha.2.2 k σl σr hσ)

theorem ort_lam {Γ : List TyC} {A B : TyC} {na na' : BinderName} {b b' : LBTerm}
    (h : ORT fl lenv T (A :: Γ) B b b') (hrz : RzO fl lenv T Γ (.pi A B) (.lambda na' b')) :
    ORT fl lenv T Γ (.pi A B) (.lambda na b) (.lambda na' b') := by
  refine ⟨h.1, h.2.1, fun k σl σr hσ i hi w hw => ?_⟩
  have hrz' := hrz k σl σr hσ w i hw
  rw [substl_lambda] at hw ⊢
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda hw
  obtain ⟨cl, cr⟩ := srt_closed hσ
  refine ⟨_, lbeval_lambda_self _ _, ?_⟩
  rw [Nat.sub_zero]
  have hcl₁ : closedn 0 (.lambda na (substl1 σl b)) = true := by
    have := inst_closed cl hσ.1 (a := .lambda na b) (by simpa [closedn] using h.1)
    rwa [substl_lambda] at this
  have hcl₂ : closedn 0 (.lambda na' (substl1 σr b')) = true := by
    have := inst_closed cr hσ.2.1 (a := .lambda na' b') (by simpa [closedn] using h.2.1)
    rwa [substl_lambda] at this
  refine vrt_pi_intro ⟨hcl₁, hcl₂, .atom rfl, .atom rfl⟩ hrz' fun j hj va wa hcv hr i hi r hk => ?_
  have hk' := appK_lambda hk
  rw [csubst_substl1 hcv.2.1 σr b' cr] at hk'
  obtain ⟨u, hu, hru⟩ := h.2.2 j (va :: σl) (wa :: σr) (srt_cons (srt_mono hσ (by omega)) hcv hr)
    i hi r hk'
  refine ⟨u, .beta (.atom rfl) hcv.2.2.1 ?_, hru⟩
  rw [csubst_substl1 hcv.1 σl b cl]; exact hu

theorem ort_letIn (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Γ : List TyC} {A B : TyC} {na na' : BinderName} {v v' b b' : LBTerm}
    (hv : ORT fl lenv T Γ A v v') (hb : ORT fl lenv T (A :: Γ) B b b') :
    ORT fl lenv T Γ B (.letIn na v b) (.letIn na' v' b') := by
  have hb₁ : closedn (Γ.length + 1) b = true := by simpa using hb.1
  have hb₂ : closedn (Γ.length + 1) b' = true := by simpa using hb.2.1
  refine ⟨by simp [closedn, hv.1, hb₁], by simp [closedn, hv.2.1, hb₂],
    fun k σl σr hσ i hi w hw => ?_⟩
  rw [substl_letIn] at hw ⊢
  obtain ⟨cl, cr⟩ := srt_closed hσ
  cases hw with
  | atom h => simp [lbAtom] at h
  | @zeta _ wb n₁ _ _ n₂ _ hb' hc' =>
    obtain ⟨vb, hvb, hrb⟩ := hv.2.2 k σl σr hσ n₁ (by omega) _ hb'
    have hvbc : closedn 0 vb = true := LBEval.closed hcl hfl hvb (inst_closed cl hσ.1 hv.1)
    have hwbc := LBEval.closed hcl hfl hb'.toEval (inst_closed cr hσ.2.1 hv.2.1)
    rw [csubst_substl1 hwbc σr b' cr] at hc'
    obtain ⟨u, hu, hr⟩ := hb.2.2 (k - n₁) (vb :: σl) (wb :: σr)
      (srt_cons (srt_mono hσ (by omega)) ⟨hvbc, hwbc, hvb.idem, hb'.toEval.idem⟩ hrb) n₂ (by omega)
      w hc'
    exact ⟨u, .zeta hvb (by rw [csubst_substl1 hvbc σl b cl]; exact hu), vrt_mono hr (by omega)⟩

/-- A left `let` against a right β-redex (the shape of `recLets` against `recApps`). -/
theorem ort_letBeta (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Γ : List TyC} {A B : TyC} {na na' : BinderName} {v v' b b' : LBTerm}
    (hv : ORT fl lenv T Γ A v v') (hb : ORT fl lenv T (A :: Γ) B b b') :
    ORT fl lenv T Γ B (.letIn na v b) (.app (.lambda na' b') v') := by
  have hb₁ : closedn (Γ.length + 1) b = true := by simpa using hb.1
  have hb₂ : closedn (Γ.length + 1) b' = true := by simpa using hb.2.1
  refine ⟨by simp [closedn, hv.1, hb₁], by simp [closedn, hv.2.1, hb₂],
    fun k σl σr hσ i hi w hw => ?_⟩
  rw [substl_letIn]
  rw [substl_app, substl_lambda] at hw
  obtain ⟨cl, cr⟩ := srt_closed hσ
  obtain ⟨wf, wb, n₀, n₁, n₂, h₀, hb', hk, rfl⟩ := appK_inv hw
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda h₀
  have hc' := appK_lambda hk
  obtain ⟨vb, hvb, hrb⟩ := hv.2.2 k σl σr hσ n₁ (by omega) _ hb'
  have hvbc : closedn 0 vb = true := LBEval.closed hcl hfl hvb (inst_closed cl hσ.1 hv.1)
  have hwbc := LBEval.closed hcl hfl hb'.toEval (inst_closed cr hσ.2.1 hv.2.1)
  rw [csubst_substl1 hwbc σr b' cr] at hc'
  obtain ⟨u, hu, hr⟩ := hb.2.2 (k - n₁) (vb :: σl) (wb :: σr)
    (srt_cons (srt_mono hσ (by omega)) ⟨hvbc, hwbc, hvb.idem, hb'.toEval.idem⟩ hrb) n₂ (by omega)
    w hc'
  exact ⟨u, .zeta hvb (by rw [csubst_substl1 hvbc σl b cl]; exact hu), vrt_mono hr (by omega)⟩

end NaturalModel.EraseSim4
