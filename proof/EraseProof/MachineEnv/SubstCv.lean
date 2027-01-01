import EraseProof.MachineEnv.Cv

/-!
# Convertible substitutions give convertible instances

`Metalean.Defeq.inst_congr` replaces the value of a variable in a term that is typed with the variable. A term such as the proof of
`decide (55296 < 57343) = true` by `rfl` is typed only when the variables for its literals have their values. `cv_subst` needs only this:
if `e[σ]` is typed, and `σ` and `σ'` are convertible at each variable, then `e[σ]` and `e[σ']` are convertible.

So a term may be typed with one form of its numerals (a compact one, `LitBin.lean`) and used with another (the unary numeral that `TrM`
demands).

The proof is by induction on `e`; the types of the parts come from the inversion lemmas, as in `SlowC.congr`.

Counterpart: none (MetaRocq's `PCUICSubstitution.untyped_substitution` works with untyped conversion).
-/

open Metalean

namespace EraseProof.ProgModel.SlowC

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- Weakening of a conversion. -/
theorem Cv.wk {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b : Expr ζ ℓ n} (h : Cv E Γ a b) (t : Expr ζ ℓ n) :
    Cv E (Γ.snoc t) a.wk b.wk :=
  have ⟨_, h⟩ := h
  ⟨_, h.wk t⟩

/-- Convertible substitutions under a binder. -/
theorem cv_lift {m n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n} (hΓ : E[Γ.snoc t] ⊢ ok) {σ σ' : Subst ζ ℓ m n}
    (hσ : ∀ i, Cv E Γ (σ i) (σ' i)) (i : Var (m + 1)) : Cv E (Γ.snoc t) (σ.lift i) (σ'.lift i) := by
  cases i using Fin.lastCases with
  | last =>
    rw [Subst.lift_last, Subst.lift_last]
    exact ⟨_, hΓ.var (Fin.last n)⟩
  | cast i =>
    rw [Subst.lift_castSucc, Subst.lift_castSucc]
    exact (hσ i).wk t

/-- Convertible substitutions, extended by convertible terms. -/
theorem cv_extend {m n : Nat} {Γ : Ctx ζ ℓ 0 n} {σ σ' : Subst ζ ℓ m n} (hσ : ∀ i, Cv E Γ (σ i) (σ' i)) {v v' : Expr ζ ℓ n}
    (hv : Cv E Γ v v') (i : Var (m + 1)) : Cv E Γ (σ.extend v i) (σ'.extend v' i) := by
  cases i using Fin.lastCases with
  | last => simpa using hv
  | cast i => simpa using hσ i

/-- **Convertible substitutions give convertible instances**, if one instance is typed. -/
theorem cv_subst (hE : EnvWF E) {m : Nat} (e : Expr ζ ℓ m) : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ {σ σ' : Subst ζ ℓ m n},
    (∀ i, Cv E Γ (σ i) (σ' i)) → (∃ t, E[Γ] ⊢ e.subst σ : t) → Cv E Γ (e.subst σ) (e.subst σ') := by
  induction e with
  | var i => exact fun _ _ _ hσ _ => hσ i
  | sort l => exact fun _ _ _ _ he => he
  | const η ls => exact fun _ _ _ _ he => he
  | ind η s ls ps is ihp ihi =>
    intro n Γ hΓ σ σ' hσ he
    have hl := have ⟨_, h⟩ := he; Defeq.ind_typed hE h
    exact ⟨_, .indDF (fun p => (ihp p hΓ hσ ⟨_, hl.1 p⟩).at hE hΓ (hl.1 p)) (fun i => (ihi i hΓ hσ ⟨_, hl.2 i⟩).at hE hΓ (hl.2 i))⟩
  | ctor η s c ls ps fds recFds ihp ihf ihr =>
    intro n Γ hΓ σ σ' hσ he
    have hl := have ⟨_, h⟩ := he; Defeq.ctor_typed hE h
    have hi := (hE.entryWF η).block
    have hps := fun p => (ihp p hΓ hσ ⟨_, hl.1 p⟩).at hE hΓ (hl.1 p)
    have hfds := fun f => (ihf f hΓ hσ ⟨_, hl.2.1 f⟩).at hE hΓ (hl.2.1 f)
    have hrecFds := fun f => (ihr f hΓ hσ ⟨_, hl.2.2 f⟩).at hE hΓ (hl.2.2 f)
    exact ⟨_, .ctorDF hps hfds hrecFds
      (fun f => (hi.ctors s c).ordinaryFieldExpr_congr hi.params f hps (fun g _ => hfds g))
      (fun f => ((hi.ctors s c).recursiveFieldExpr_congr hi.params rfl f hps hfds).choose_spec)
      ((hE.entryWF η).ctorType s c hps hfds)⟩
  | recr η s ls l ps ms mins is maj ihp ihm ihmin ihi ihmaj =>
    intro n Γ hΓ σ σ' hσ he
    have il := have ⟨_, h⟩ := he; Defeq.recr_typed hE h
    have hps := fun p => (ihp p hΓ hσ ⟨_, il.2.1 p⟩).at hE hΓ (il.2.1 p)
    have hms := fun t => (ihm t hΓ hσ ⟨_, il.2.2.1 t⟩).at hE hΓ (il.2.2.1 t)
    have hmins := fun t c => (ihmin t c hΓ hσ ⟨_, il.2.2.2.1 t c⟩).at hE hΓ (il.2.2.2.1 t c)
    have his := fun i => (ihi i hΓ hσ ⟨_, il.2.2.2.2.1 i⟩).at hE hΓ (il.2.2.2.2.1 i)
    have hmaj := (ihmaj hΓ hσ ⟨_, il.2.2.2.2.2⟩).at hE hΓ il.2.2.2.2.2
    exact ⟨_, .recrDF il.1 hps hms hmins his hmaj ((hE.entryWF η).block.motiveResult_congr hΓ hps hms his hmaj)⟩
  | quot η l α r ihα ihr =>
    intro n Γ hΓ σ σ' hσ he
    have il := have ⟨_, h⟩ := he; Defeq.quot_formation_inv h
    exact ⟨_, .quotDF ((ihα hΓ hσ ⟨_, il.1⟩).at hE hΓ il.1) ((ihr hΓ hσ ⟨_, il.2⟩).at hE hΓ il.2)⟩
  | quotMk η l α r a ihα ihr iha =>
    intro n Γ hΓ σ σ' hσ he
    have il := have ⟨_, h⟩ := he; Defeq.quotMk_typed h
    exact ⟨_, .quotMkDF ((ihα hΓ hσ ⟨_, il.1⟩).at hE hΓ il.1) ((ihr hΓ hσ ⟨_, il.2.1⟩).at hE hΓ il.2.1)
      ((iha hΓ hσ ⟨_, il.2.2⟩).at hE hΓ il.2.2)⟩
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha =>
    intro n Γ hΓ σ σ' hσ he
    have il := have ⟨_, h⟩ := he; Defeq.quotLift_typed (EnvWF.eqBlock η hE) h
    exact ⟨_, .quotLiftDF ((ihα hΓ hσ ⟨_, il.1⟩).at hE hΓ il.1) ((ihr hΓ hσ ⟨_, il.2.1⟩).at hE hΓ il.2.1)
      ((ihβ hΓ hσ ⟨_, il.2.2.1⟩).at hE hΓ il.2.2.1) ((ihf hΓ hσ ⟨_, il.2.2.2.1⟩).at hE hΓ il.2.2.2.1)
      ((ihh hΓ hσ ⟨_, il.2.2.2.2.1⟩).at hE hΓ il.2.2.2.2.1) ((iha hΓ hσ ⟨_, il.2.2.2.2.2⟩).at hE hΓ il.2.2.2.2.2)⟩
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    intro n Γ hΓ σ σ' hσ he
    have il := have ⟨_, h⟩ := he; Defeq.quotInd_typed h
    have hα' := (ihα hΓ hσ ⟨_, il.1⟩).at hE hΓ il.1
    have hr' := (ihr hΓ hσ ⟨_, il.2.1⟩).at hE hΓ il.2.1
    have hβ' := (ihβ hΓ hσ ⟨_, il.2.2.1⟩).at hE hΓ il.2.2.1
    have ha' := (iha hΓ hσ ⟨_, il.2.2.2.2⟩).at hE hΓ il.2.2.2.2
    exact ⟨_, .quotIndDF hα' hr' hβ' ((ihf hΓ hσ ⟨_, il.2.2.2.1⟩).at hE hΓ il.2.2.2.1) ha'
      (.appDF (.quotDF hα'.left hr'.left) .sortDF hβ' ha' .sortDF)⟩
  | app f a ihf iha =>
    intro n Γ hΓ σ σ' hσ he
    have ⟨_, h⟩ := he
    have ⟨_, _, hf, ha, _⟩ := h.app_inv
    exact cv_app hE hΓ he (ihf hΓ hσ ⟨_, hf⟩) (iha hΓ hσ ⟨_, ha⟩)
  | lam t b iht ihb =>
    intro n Γ hΓ σ σ' hσ he
    have ⟨_, h⟩ := he
    have ⟨_, ht, hb, _⟩ := Defeq.lam_inv h
    have hΓ' := hΓ.snoc ht
    have hdom : E[Γ] ⊢ t.subst σ ≡ t.subst σ' typ := have ⟨_, h⟩ := ht; .ofDefEq ((iht hΓ hσ ⟨_, h⟩).at hE hΓ h)
    exact ⟨_, TypeEq.lam_congr hdom ((ihb hΓ' (cv_lift hΓ' hσ) ⟨_, hb⟩).at hE hΓ' hb)⟩
  | forallE t b iht ihb =>
    intro n Γ hΓ σ σ' hσ he
    have ⟨_, h⟩ := he
    have ⟨ht, hb⟩ := h.forallE_inv
    have hΓ' := hΓ.snoc ht
    have hdom : E[Γ] ⊢ t.subst σ ≡ t.subst σ' typ := have ⟨_, h⟩ := ht; .ofDefEq ((iht hΓ hσ ⟨_, h⟩).at hE hΓ h)
    have ⟨_, hb⟩ := hb
    have ⟨_, hpi⟩ := (TypeEq.forallE_congr hdom (.ofDefEq ((ihb hΓ' (cv_lift hΓ' hσ) ⟨_, hb⟩).at hE hΓ' hb))).sort_uniq hE hΓ
    exact ⟨_, hpi⟩
  | letE t v b iht ihv ihb =>
    intro n Γ hΓ σ σ' hσ he
    have ⟨_, h⟩ := he
    have ⟨r, ht, hv, hb, _⟩ := Defeq.letE_inv h
    -- only the instance of the body is typed, so the value extends the substitution
    have hv' := ihv hΓ hσ ⟨_, hv⟩
    have ⟨_, ht⟩ := ht
    have ht' := (iht hΓ hσ ⟨_, ht⟩).at hE hΓ ht
    have hvv := hv'.at hE hΓ hv
    have hbb : E[Γ] ⊢ (b.subst σ.lift).inst (v.subst σ) ≡ (b.subst σ'.lift).inst (v.subst σ') : r := by
      rw [Expr.inst_subst_lift] at hb
      rw [Expr.inst_subst_lift, Expr.inst_subst_lift]
      exact (ihb hΓ (cv_extend hσ hv') ⟨_, hb⟩).at hE hΓ hb
    have ⟨_, hr⟩ := hb.regular
    exact ⟨r, (Defeq.zeta ht hv hr hbb.left).trans
      (hbb.trans (Defeq.zeta ht'.right (.defeqDF ht' hvv.right) hr hbb.right).symm)⟩

/-- `cv_subst` for one variable, at the type of the first instance. -/
theorem cv_inst (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ (n + 1)) {v v' t : Expr ζ ℓ n}
    (hv : Cv E Γ v v') (he : E[Γ] ⊢ e.inst v : t) : E[Γ] ⊢ e.inst v ≡ e.inst v' : t :=
  (cv_subst hE e hΓ (cv_extend (fun i => ⟨_, hΓ.var i⟩) hv) ⟨_, he⟩).at hE hΓ he

end EraseProof.ProgModel.SlowC
