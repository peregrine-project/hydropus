import NaturalModel.EraseSim4.TermsT

/-!
# `let` in the typed relation (contexts with `let`-bound locals)

The translation to Metalean terms inlines `let`: the translation of a body under a `let`-bound
local has no variable for it (`trM_letE_inv`, `erG_letE_wk`), and `TrM.inst_let` relates the
inlined body to an instantiation only up to definitional equality. The typed term relation
therefore needs a substitution relation over `let`-contexts, with skeletons: `SDT Δ Γs` relates a left closing
substitution (one closed value per local) to a right one (one closed value per Metalean
variable); the left entry of a local `d` is `CRT`-related at its skeleton to the right instance
of `erG Ep d` (a variable for a λ-bound local, the inlined value for a `let`-bound one).

* `ortD_bvar`, `ortD_app`, `ortD_lam` (with `EpLift`): the cases of the term lemma over `SDT`.
* `ortD_letE`: the `let` case, from the induction hypotheses of the bound value and of the body,
  given that the left instances of the bound value evaluate (`hval`). For a bound value that is a
  λ, `□`, a variable or a constructor of such (`LValL`) `hval` holds; for a bound value that
  computes, under a λ, `hval` remains a hypothesis.
-/

namespace NaturalModel.EraseSim4

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real NaturalModel.Asm

variable {ζ : Metalean.Sigs} {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

section Def
variable (fl lenv T) (Ep : ErParams ζ)

/-- Typed substitutions over a context of λ- and `let`-bound locals. -/
def SDT {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) (Γs : List TyC) (k : Nat) (σl σr : List LBTerm) : Prop :=
  σl.length = Δ.length ∧ (∀ t ∈ σl, closedn 0 t = true ∧ LBEval fl lenv t t) ∧
    σr.length = n ∧ (∀ t ∈ σr, closedn 0 t = true) ∧
    ∀ (i : Nat) (d : Metalean.Expr ζ ℓ n) (A : TyC) (l : LBTerm), Δ.findB i = some d →
      Γs[i]? = some A → σl[i]? = some l → CRT fl lenv T k A l (substl σr (erG Ep d))

/-- The typed relation over `let`-contexts. -/
def ORTD {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) (Γs : List TyC) (A : TyC) (a : LBTerm)
    (t : Metalean.Expr ζ ℓ n) : Prop :=
  closedn Δ.length a = true ∧ closedn n (erG Ep t) = true ∧
    ∀ k σl σr, SDT fl lenv T Ep Δ Γs k σl σr →
      CRT fl lenv T k A (substl σl a) (substl σr (erG Ep t))

end Def

variable {Ep : ErParams ζ}

theorem sdt_mono {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {Γs : List TyC} {k k' : Nat} {σl σr : List LBTerm}
    (h : SDT fl lenv T Ep Δ Γs k σl σr) (hk : k' ≤ k) : SDT fl lenv T Ep Δ Γs k' σl σr :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i d A l h₁ h₂ h₃ => crt_mono (h.2.2.2.2 i d A l h₁ h₂ h₃) hk⟩

theorem ortD_bvar {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {Γs : List TyC} {i : Nat} {A : TyC}
    {d : Metalean.Expr ζ ℓ n} (hc : Ep.Closed) (hd : Δ.findB i = some d) (hA : Γs[i]? = some A) :
    ORTD fl lenv T Ep Δ Γs A (.bvar i) d := by
  have hi := findB_lt hd
  refine ⟨by simp [closedn, hi], erG_closed hc d, fun k σl σr hσ => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hσ
  have el : σl[i]? = some σl[i] := List.getElem?_eq_getElem (by omega)
  rw [substl_bvar_of (fun t ht => (h₂ t ht).1) el]
  exact h₅ i d A _ hd hA el

theorem ortD_app (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {Γs : List TyC} {A B : TyC} {f a : LBTerm}
    {tf ta : Metalean.Expr ζ ℓ n} (hf : ORTD fl lenv T Ep Δ Γs (.pi A B) f tf)
    (ha : ORTD fl lenv T Ep Δ Γs A a ta) :
    ORTD fl lenv T Ep Δ Γs B (.app f a) (.app tf ta) := by
  refine ⟨by simp [closedn, hf.1, ha.1], by
    show closedn n (LBTerm.app (erG Ep tf) (erG Ep ta)) = true
    simp [closedn, hf.2.1, ha.2.1], fun k σl σr hσ => ?_⟩
  show CRT fl lenv T k B (substl σl (.app f a)) (substl σr (.app (erG Ep tf) (erG Ep ta)))
  rw [substl_app, substl_app]
  exact crt_app hcl hfl (inst_closed (fun t ht => (hσ.2.1 t ht).1) hσ.1 ha.1)
    (inst_closed hσ.2.2.2.1 hσ.2.2.1 ha.2.1) (hf.2.2 k σl σr hσ) (ha.2.2 k σl σr hσ)

section Rz
variable (fl lenv T) (Ep : ErParams ζ)

/-- Every right closing instance of `b` evaluates only to realizers of `A` (the obligation of the
λ clause, as `RzO`). -/
def RzD {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) (Γs : List TyC) (A : TyC) (b : LBTerm) : Prop :=
  ∀ k σl σr, SDT fl lenv T Ep Δ Γs k σl σr → ∀ w i, LBEvalN fl lenv (substl σr b) w i → T.rz A w

end Rz

/-- Entering a λ binder. -/
theorem sdt_push (hE : EpLift Ep) {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {Γs : List TyC} {A : TyC}
    {k j : Nat} {σl σr : List LBTerm} {va wa : LBTerm} (h : SDT fl lenv T Ep Δ Γs k σl σr)
    (hj : j ≤ k) (hcv : CV fl lenv va wa) (hr : VRT fl lenv T j A va wa) :
    SDT fl lenv T Ep (Δ.pushLam none) (A :: Γs) j (va :: σl) (wa :: σr) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have hcl : ∀ t ∈ wa :: σr, closedn 0 t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hcv.2.1
    · exact h₄ t ht
  refine ⟨by simp [MLCtx.pushLam, h₁], ?_, by simp [h₃], hcl, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hcv.1, hcv.2.2.1⟩
    · exact h₂ t ht
  · intro i d B l hd hB hl
    match i, hd, hB, hl with
    | 0, hd, hB, hl =>
      simp only [MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Option.some.injEq] at hd
      subst hd
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hB hl
      subst hB hl
      have : erG Ep (Metalean.Expr.var (ζ := ζ) (ℓ := ℓ) (Fin.last n)) = .bvar 0 := by
        show LBTerm.bvar _ = _; simp
      rw [this, substl_bvar _ 0 hcl (by simp)]
      exact crt_of_vrt hcv.2.2.1 hcv.2.2.2 hr
    | i + 1, hd, hB, hl =>
      simp only [MLCtx.pushLam, MLCtx.findB] at hd
      rw [NaturalModel.EraseSim.findB_map_wk] at hd
      obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [List.getElem?_cons_succ] at hB hl
      rw [erG_wk hE, substl_cons_lift]
      exact crt_mono (h₅ i d₀ B l hd₀ hB hl) hj

theorem ortD_lam (hE : EpLift Ep) {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {Γs : List TyC} {A B : TyC}
    {na : BinderName} {b : LBTerm} {A' : Metalean.Expr ζ ℓ n} {b' : Metalean.Expr ζ ℓ (n + 1)}
    (h : ORTD fl lenv T Ep (Δ.pushLam none) (A :: Γs) B b b')
    (hrz : RzD fl lenv T Ep Δ Γs (.pi A B) (erG Ep (.lam A' b'))) :
    ORTD fl lenv T Ep Δ Γs (.pi A B) (.lambda na b) (.lam A' b') := by
  have e : erG Ep (.lam A' b') = .lambda .anon (erG Ep b') := rfl
  have h1 : closedn (Δ.length + 1) b = true := by simpa [MLCtx.pushLam] using h.1
  refine ⟨by simpa [closedn] using h1, by rw [e]; simpa [closedn] using h.2.1,
    fun k σl σr hσ i hi w hw => ?_⟩
  have hrz' := hrz k σl σr hσ w i hw
  rw [e, substl_lambda] at hw
  rw [substl_lambda]
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda hw
  have cl : ∀ t ∈ σl, closedn 0 t = true := fun t ht => (hσ.2.1 t ht).1
  have cr := hσ.2.2.2.1
  refine ⟨_, lbeval_lambda_self _ _, ?_⟩
  rw [Nat.sub_zero]
  have hcl₁ : closedn 0 (.lambda na (substl1 σl b)) = true := by
    have := inst_closed cl hσ.1 (a := .lambda na b) (by simpa [closedn] using h1)
    rwa [substl_lambda] at this
  have hcl₂ : closedn 0 (.lambda .anon (substl1 σr (erG Ep b'))) = true := by
    have := inst_closed cr hσ.2.2.1 (a := .lambda .anon (erG Ep b')) (by simpa [closedn] using h.2.1)
    rwa [substl_lambda] at this
  refine vrt_pi_intro ⟨hcl₁, hcl₂, .atom rfl, .atom rfl⟩ hrz' fun j hj va wa hcv hr i hi r hk => ?_
  have hk' := appK_lambda hk
  rw [csubst_substl1 hcv.2.1 σr _ cr] at hk'
  obtain ⟨u, hu, hru⟩ := h.2.2 j (va :: σl) (wa :: σr) (sdt_push hE hσ (by omega) hcv hr) i hi r hk'
  refine ⟨u, .beta (.atom rfl) hcv.2.2.1 ?_, hru⟩
  rw [csubst_substl1 hcv.1 σl b cl]; exact hu

/-- The `let` case: the left `let` against the right body with the bound value inlined. -/
theorem ortD_letE (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {Γs : List TyC} {A B : TyC} {na : BinderName} {v b : LBTerm}
    {T' v' b' : Metalean.Expr ζ ℓ n}
    (hv : ORTD fl lenv T Ep Δ Γs A v v')
    (hb : ORTD fl lenv T Ep ((none, .vlet v') :: Δ) (A :: Γs) B b b')
    (hval : ∀ {k σl σr}, SDT fl lenv T Ep Δ Γs k σl σr → ∃ va, LBEval fl lenv (substl σl v) va) :
    ORTD fl lenv T Ep Δ Γs B (.letIn na v b) (.letE T' v' b'.wk) := by
  have h1 : closedn (Δ.length + 1) b = true := by simpa using hb.1
  refine ⟨by simp [closedn, hv.1, h1], by rw [erG_letE_wk]; exact hb.2.1,
    fun k σl σr hσ i hi w hw => ?_⟩
  rw [erG_letE_wk] at hw
  rw [substl_letIn]
  obtain ⟨va, hva⟩ := hval hσ
  have cl : ∀ t ∈ σl, closedn 0 t = true := fun t ht => (hσ.2.1 t ht).1
  have hvac : closedn 0 va = true := LBEval.closed hcl hfl hva (inst_closed cl hσ.1 hv.1)
  have hcr : CRT fl lenv T k A va (substl σr (erG Ep v')) := by
    intro i' hi' w' hw'
    obtain ⟨v₁, hv₁, hr⟩ := hv.2.2 k σl σr hσ i' hi' w' hw'
    obtain rfl := Test.LBEval.deterministic hv₁ hva
    exact ⟨_, hva.idem, hr⟩
  have hσ' : SDT fl lenv T Ep ((none, .vlet v') :: Δ) (A :: Γs) k (va :: σl) σr := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hσ
    refine ⟨by simp [h₁], ?_, h₃, h₄, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hvac, hva.idem⟩
      · exact h₂ t ht
    · intro j d C l hd hC hl
      match j, hd, hC, hl with
      | 0, hd, hC, hl =>
        simp only [MLCtx.findB, MLDecl.denote, Option.some.injEq] at hd
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hC hl
        subst hd hC hl
        exact hcr
      | j + 1, hd, hC, hl =>
        simp only [MLCtx.findB] at hd
        simp only [List.getElem?_cons_succ] at hC hl
        exact h₅ j d C l hd hC hl
  obtain ⟨r, hr, hrel⟩ := hb.2.2 k (va :: σl) σr hσ' i hi w hw
  exact ⟨r, .zeta hva (by rw [csubst_substl1 hvac σl b cl]; exact hr), hrel⟩

end NaturalModel.EraseSim4
