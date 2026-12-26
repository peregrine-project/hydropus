module

public import MetaleanExt.StructSemantics.Interpretation
public import Metalean.Typing.Substitution
public import Metalean.Typing.Context

/-!
# Substitution is composition

For a term typed in `Γ` and a typed substitution `σ : Δ → Γ`, the value of `e.subst σ` at `δ` is
the value of `e` at `v ↦ den Δ (σ v) δ` (`den_subst`). Weakening (`den_wk`) and instantiation
(`den_inst`) are instances. No pullback and no coherence isomorphism occur: both sides are
values, and the levels on binders agree by uniqueness of levels.

The proof is one induction on the typing judgement, parameterised by a class of substitutions
(`SubstClass`). It runs first for renamings, where weakening of the images is immediate, and then
for all typed substitutions, where weakening of the images is the first run. The rules are
lemmas over an arbitrary environment (`subst_lam`, `subst_forallE`, `subst_letE`, …); only the
induction itself fixes the empty environment.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat} (M : StructModel.{w}) (H : HeadSem ζ M) (ν : Param ℓ → Nat)

/-- The value of `e` commutes with every substitution of the class `C`. -/
def SubstOK (C : ∀ {n m : Nat}, Subst ζ ℓ n m → Prop) {n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (e : Expr ζ ℓ n) : Prop :=
  ∀ {m : Nat} (Δ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ n m), E[Δ] ⊢ ok → E[Δ] ⊢ σ ⊣ Γ → C σ →
    ∀ δ, den E M H ν Δ (e.subst σ) δ = den E M H ν Γ e fun v => den E M H ν Δ (σ v) δ

/-- A class of substitutions, closed under lifting, whose images weaken. -/
structure SubstClass where
  C : ∀ {n m : Nat}, Subst ζ ℓ n m → Prop
  lift : ∀ {n m : Nat} {σ : Subst ζ ℓ n m}, C σ → C σ.lift
  wk : ∀ {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, C σ →
    E[Δ] ⊢ ok → E[Δ] ⊢ σ ⊣ Γ → ∀ s, E[Δ] ⊢ s typ → ∀ v δ x,
      den E M H ν (Δ.snoc s) (σ v).wk (Fin.snoc (α := fun _ => M.Obj) δ x) = den E M H ν Δ (σ v) δ

variable {E M H ν}

theorem lift_env (K : SubstClass E M H ν) {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
    {σ : Subst ζ ℓ n m} (hC : K.C σ) (hΔ : E[Δ] ⊢ ok) (hσ : E[Δ] ⊢ σ ⊣ Γ) {s : Expr ζ ℓ m}
    (hs : E[Δ] ⊢ s typ) (δ : Fin m → M.Obj) (x : M.Obj) :
    (fun v => den E M H ν (Δ.snoc s) (σ.lift v) (Fin.snoc (α := fun _ => M.Obj) δ x)) =
      Fin.snoc (α := fun _ => M.Obj) (fun v => den E M H ν Δ (σ v) δ) x := by
  funext v
  cases v using Fin.lastCases with
  | last => simp
  | cast v => rw [Subst.lift_castSucc, K.wk hC hΔ hσ s hs v δ x, Fin.snoc_castSucc]

variable {K : SubstClass E M H ν}

theorem subst_var {n : Nat} {Γ : Ctx ζ ℓ 0 n} (v : Var n) : SubstOK E M H ν K.C Γ (.var v) := by
  intro m Δ σ _ _ _ δ
  simp

theorem subst_sort {n : Nat} {Γ : Ctx ζ ℓ 0 n} (l : Level ℓ) : SubstOK E M H ν K.C Γ (.sort l) := by
  intro m Δ σ _ _ _ δ
  simp

theorem subst_app {n : Nat} {Γ : Ctx ζ ℓ 0 n} {f a : Expr ζ ℓ n}
    (hf : SubstOK E M H ν K.C Γ f) (ha : SubstOK E M H ν K.C Γ a) :
    SubstOK E M H ν K.C Γ (.app f a) := by
  intro m Δ σ hΔ hσ hC δ
  simp only [Expr.subst, den_app]
  rw [hf Δ σ hΔ hσ hC δ, ha Δ σ hΔ hσ hC δ]

theorem subst_letE {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t v : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
    (h : SubstOK E M H ν K.C Γ (e'.inst v)) : SubstOK E M H ν K.C Γ (.letE t v e') := by
  intro m Δ σ hΔ hσ hC δ
  simp only [Expr.subst, den_letE]
  rw [← Expr.inst_subst]
  exact h Δ σ hΔ hσ hC δ

variable (hE : EnvWF E)
include hE

theorem subst_lam {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {e' t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (he' : E[Γ.snoc t] ⊢ e' : t') (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (iht : SubstOK E M H ν K.C Γ t) (ihe' : SubstOK E M H ν K.C (Γ.snoc t) e') :
    SubstOK E M H ν K.C Γ (.lam t e') := by
  intro m Δ σ hΔ hσ hC δ
  have hts : E[Δ] ⊢ t.subst σ : .sort l₁ := by simpa using ht.substitution hσ
  have hΔt : E[Δ.snoc (t.subst σ)] ⊢ ok := hΔ.snoc ⟨l₁, hts⟩
  have hσ' := SubstWF.lift ⟨l₁, ht⟩ hσ
  have hl : bodyLevel E (Δ.snoc (t.subst σ)) (e'.subst σ.lift) = l₂ :=
    bodyLevel_eq hE hΔt (he'.substitution hσ') (by simpa using ht'.substitution hσ')
  have hl' : bodyLevel E (Γ.snoc t) e' = l₂ := bodyLevel_eq hE (hΓ.snoc ⟨l₁, ht⟩) he' ht'
  simp only [Expr.subst, den_lam]
  rw [hl, hl', iht Δ σ hΔ hσ hC δ]
  congr 1
  funext x
  rw [ihe' _ σ.lift hΔt hσ' (K.lift hC) (Fin.snoc δ x), lift_env K hC hΔ hσ ⟨l₁, hts⟩ δ x]

theorem subst_forallE {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (iht : SubstOK E M H ν K.C Γ t) (iht' : SubstOK E M H ν K.C (Γ.snoc t) t') :
    SubstOK E M H ν K.C Γ (.forallE t t') := by
  intro m Δ σ hΔ hσ hC δ
  have hts : E[Δ] ⊢ t.subst σ : .sort l₁ := by simpa using ht.substitution hσ
  have hΔt : E[Δ.snoc (t.subst σ)] ⊢ ok := hΔ.snoc ⟨l₁, hts⟩
  have hσ' := SubstWF.lift ⟨l₁, ht⟩ hσ
  have hl : tyLevel E (Δ.snoc (t.subst σ)) (t'.subst σ.lift) = l₂ :=
    tyLevel_eq hE hΔt (by simpa using ht'.substitution hσ')
  have hl' : tyLevel E (Γ.snoc t) t' = l₂ := tyLevel_eq hE (hΓ.snoc ⟨l₁, ht⟩) ht'
  simp only [Expr.subst, den_forallE]
  rw [hl, hl']
  have hA := iht Δ σ hΔ hσ hC δ
  congr 2
  · rw [hA]
  · rw [hA]
    apply heq_of_eq
    funext x
    rw [iht' _ σ.lift hΔt hσ' (K.lift hC), lift_env K hC hΔ hσ ⟨l₁, hts⟩ δ]

omit hE

/-! ## Heads

A head is interpreted argument-wise, so it commutes with a substitution when its arguments do. -/

theorem subst_const {n : Nat} {Γ : Ctx ζ ℓ 0 n} {kind : ConstKind} {nl : Nat}
    (η : Head ζ (.const kind nl)) (ls : Fin nl → Level ℓ) :
    SubstOK E M H ν K.C Γ (.const η ls) := by
  intro m Δ σ _ _ _ δ
  simp

theorem subst_ind {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} (hps : ∀ p, SubstOK E M H ν K.C Γ (ps p))
    (his : ∀ i, SubstOK E M H ν K.C Γ (is i)) : SubstOK E M H ν K.C Γ (.ind η s ls ps is) := by
  intro m Δ σ hΔ hσ hC δ
  simp only [Expr.subst, den_ind]
  congr 1
  · funext p; exact hps p Δ σ hΔ hσ hC δ
  · funext i; exact his i Δ σ hΔ hσ hC δ

theorem subst_ctor {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hps : ∀ p, SubstOK E M H ν K.C Γ (ps p)) (hfds : ∀ f, SubstOK E M H ν K.C Γ (fds f))
    (hrecFds : ∀ f, SubstOK E M H ν K.C Γ (recFds f)) :
    SubstOK E M H ν K.C Γ (.ctor η s c ls ps fds recFds) := by
  intro m Δ σ hΔ hσ hC δ
  simp only [Expr.subst, den_ctor]
  congr 1
  · funext p; exact hps p Δ σ hΔ hσ hC δ
  · funext f; exact hfds f Δ σ hΔ hσ hC δ
  · funext f; exact hrecFds f Δ σ hΔ hσ hC δ

theorem subst_recr {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
    (hps : ∀ p, SubstOK E M H ν K.C Γ (ps p)) (hms : ∀ t, SubstOK E M H ν K.C Γ (ms t))
    (hmins : ∀ t c, SubstOK E M H ν K.C Γ (mins t c)) (his : ∀ i, SubstOK E M H ν K.C Γ (is i))
    (hmaj : SubstOK E M H ν K.C Γ maj) :
    SubstOK E M H ν K.C Γ (.recr η s ls l ps ms mins is maj) := by
  intro m Δ σ hΔ hσ hC δ
  simp only [Expr.subst, den_recr]
  congr 1
  · funext p; exact hps p Δ σ hΔ hσ hC δ
  · funext t; exact hms t Δ σ hΔ hσ hC δ
  · funext t c; exact hmins t c Δ σ hΔ hσ hC δ
  · funext i; exact his i Δ σ hΔ hσ hC δ
  · exact hmaj Δ σ hΔ hσ hC δ

theorem subst_quot {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l : Level ℓ}
    {α r : Expr ζ ℓ n} (hα : SubstOK E M H ν K.C Γ α) (hr : SubstOK E M H ν K.C Γ r) :
    SubstOK E M H ν K.C Γ (.quot η l α r) := by
  intro m Δ σ hΔ hσ hC δ
  simp only [Expr.subst, den_quot]
  rw [hα Δ σ hΔ hσ hC δ, hr Δ σ hΔ hσ hC δ]

theorem subst_quotMk {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l : Level ℓ}
    {α r a : Expr ζ ℓ n} (hα : SubstOK E M H ν K.C Γ α) (hr : SubstOK E M H ν K.C Γ r)
    (ha : SubstOK E M H ν K.C Γ a) : SubstOK E M H ν K.C Γ (.quotMk η l α r a) := by
  intro m Δ σ hΔ hσ hC δ
  simp only [Expr.subst, den_quotMk]
  rw [hα Δ σ hΔ hσ hC δ, hr Δ σ hΔ hσ hC δ, ha Δ σ hΔ hσ hC δ]

theorem subst_quotLift {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l₁ l₂ : Level ℓ}
    {α r β f h a : Expr ζ ℓ n} (hα : SubstOK E M H ν K.C Γ α) (hr : SubstOK E M H ν K.C Γ r)
    (hβ : SubstOK E M H ν K.C Γ β) (hf : SubstOK E M H ν K.C Γ f)
    (hh : SubstOK E M H ν K.C Γ h) (ha : SubstOK E M H ν K.C Γ a) :
    SubstOK E M H ν K.C Γ (.quotLift η l₁ l₂ α r β f h a) := by
  intro m Δ σ hΔ hσ hC δ
  simp only [Expr.subst, den_quotLift]
  rw [hα Δ σ hΔ hσ hC δ, hr Δ σ hΔ hσ hC δ, hβ Δ σ hΔ hσ hC δ, hf Δ σ hΔ hσ hC δ,
    hh Δ σ hΔ hσ hC δ, ha Δ σ hΔ hσ hC δ]

theorem subst_quotInd {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l : Level ℓ}
    {α r β f a : Expr ζ ℓ n} (hα : SubstOK E M H ν K.C Γ α) (hr : SubstOK E M H ν K.C Γ r)
    (hβ : SubstOK E M H ν K.C Γ β) (hf : SubstOK E M H ν K.C Γ f)
    (ha : SubstOK E M H ν K.C Γ a) : SubstOK E M H ν K.C Γ (.quotInd η l α r β f a) := by
  intro m Δ σ hΔ hσ hC δ
  simp only [Expr.subst, den_quotInd]
  rw [hα Δ σ hΔ hσ hC δ, hr Δ σ hΔ hσ hC δ, hβ Δ σ hΔ hσ hC δ, hf Δ σ hΔ hσ hC δ,
    ha Δ σ hΔ hσ hC δ]

/-! ## The induction, in any well-formed environment -/

/-- The empty environment. -/
abbrev E₀ : Env .nil := .nil

theorem envWF_nil : EnvWF E₀ := .nil

include hE in
theorem den_subst_aux (K : SubstClass E M H ν) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {e₁ e₂ t : Expr ζ ℓ n} (h : E[Γ] ⊢ e₁ ≡ e₂ : t) :
    E[Γ] ⊢ ok → SubstOK E M H ν K.C Γ e₁ ∧ SubstOK E M H ν K.C Γ e₂ := by
  induction h with
  | var => exact fun _ => ⟨subst_var _, subst_var _⟩
  | symm _ ih => exact fun hΓ => (ih hΓ).symm
  | trans _ _ ih₁ ih₂ => exact fun hΓ => ⟨(ih₁ hΓ).1, (ih₂ hΓ).2⟩
  | sortDF => exact fun _ => ⟨subst_sort _, subst_sort _⟩
  | constDF => exact fun _ => ⟨subst_const _ _, subst_const _ _⟩
  | indDF _ _ ihps ihis =>
    exact fun hΓ => ⟨subst_ind (fun p => (ihps p hΓ).1) (fun i => (ihis i hΓ).1),
      subst_ind (fun p => (ihps p hΓ).2) (fun i => (ihis i hΓ).2)⟩
  | ctorDF _ _ _ _ _ _ ihps ihfds ihrecFds _ _ _ =>
    exact fun hΓ => ⟨subst_ctor (fun p => (ihps p hΓ).1) (fun f => (ihfds f hΓ).1)
        (fun f => (ihrecFds f hΓ).1),
      subst_ctor (fun p => (ihps p hΓ).2) (fun f => (ihfds f hΓ).2) (fun f => (ihrecFds f hΓ).2)⟩
  | recrDF _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj _ =>
    exact fun hΓ => ⟨subst_recr (fun p => (ihps p hΓ).1) (fun t => (ihms t hΓ).1)
        (fun t c => (ihmins t c hΓ).1) (fun i => (ihis i hΓ).1) (ihmaj hΓ).1,
      subst_recr (fun p => (ihps p hΓ).2) (fun t => (ihms t hΓ).2)
        (fun t c => (ihmins t c hΓ).2) (fun i => (ihis i hΓ).2) (ihmaj hΓ).2⟩
  | appDF _ _ _ _ _ _ _ ihf iha _ =>
    exact fun hΓ => ⟨subst_app (ihf hΓ).1 (iha hΓ).1, subst_app (ihf hΓ).2 (iha hΓ).2⟩
  | lamDF ht ht₁ ht₂ he₁ he₂ iht _ _ ihe₁ ihe₂ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
    exact ⟨subst_lam hE hΓ ht.left he₁.left ht₁ (iht hΓ).1 (ihe₁ hΓ₁).1,
      subst_lam hE hΓ ht.right he₂.right ht₂ (iht hΓ).2 (ihe₂ hΓ₂).2⟩
  | forallEDF ht h₁ h₂ iht ih₁ ih₂ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
    exact ⟨subst_forallE hE hΓ ht.left h₁.left (iht hΓ).1 (ih₁ hΓ₁).1,
      subst_forallE hE hΓ ht.right h₂.right (iht hΓ).2 (ih₂ hΓ₂).2⟩
  | defeqDF _ _ _ ih => exact ih
  | beta ht ht' he' _ _ _ iht _ ihe' ihe _ ihb =>
    intro hΓ
    have hΓt := hΓ.snoc ⟨_, ht⟩
    exact ⟨subst_app (subst_lam hE hΓ ht he' ht' (iht hΓ).1 (ihe' hΓt).1) (ihe hΓ).1,
      (ihb hΓ).1⟩
  | zeta _ _ _ _ _ _ _ ihb => exact fun hΓ => ⟨subst_letE (ihb hΓ).1, (ihb hΓ).1⟩
  | @eta n Γ _ _ e t t' ht ht' htw hew _ iht _ _ ihew ihe =>
    intro hΓ
    have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨_, ht⟩
    have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have hvar := hΓt.var (Fin.last n)
      rwa [Ctx.get_last] at hvar
    have htwk' := ht'.wkFrom Γ #t[t] t
    have hbody : E[Γ.snoc t] ⊢ .app e.wk (.var (Fin.last n)) : t' := by
      have hb := Defeq.appDF htw htwk' hew hvar (by rw [Expr.inst_wkFrom_last]; exact ht')
      rwa [Expr.inst_wkFrom_last] at hb
    exact ⟨subst_lam hE hΓ ht hbody ht' (iht hΓ).1
      (subst_app (ihew hΓt).1 (subst_var _)), (ihe hΓ).1⟩
  | etaStruct _ _ _ _ _ ihmaj ihr => exact fun hΓ => ⟨(ihr hΓ).1, (ihmaj hΓ).1⟩
  | proofIrrel _ _ _ _ ih₁ ih₂ => exact fun hΓ => ⟨(ih₁ hΓ).1, (ih₂ hΓ).1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr => exact fun hΓ => ⟨(ihl hΓ).1, (ihr hΓ).1⟩
  | quotDF _ _ ihα ihr =>
    exact fun hΓ => ⟨subst_quot (ihα hΓ).1 (ihr hΓ).1, subst_quot (ihα hΓ).2 (ihr hΓ).2⟩
  | quotMkDF _ _ _ ihα ihr iha =>
    exact fun hΓ => ⟨subst_quotMk (ihα hΓ).1 (ihr hΓ).1 (iha hΓ).1,
      subst_quotMk (ihα hΓ).2 (ihr hΓ).2 (iha hΓ).2⟩
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact fun hΓ => ⟨subst_quotLift (ihα hΓ).1 (ihr hΓ).1 (ihβ hΓ).1 (ihf hΓ).1 (ihh hΓ).1
        (iha hΓ).1,
      subst_quotLift (ihα hΓ).2 (ihr hΓ).2 (ihβ hΓ).2 (ihf hΓ).2 (ihh hΓ).2 (iha hΓ).2⟩
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha _ =>
    exact fun hΓ => ⟨subst_quotInd (ihα hΓ).1 (ihr hΓ).1 (ihβ hΓ).1 (ihf hΓ).1 (iha hΓ).1,
      subst_quotInd (ihα hΓ).2 (ihr hΓ).2 (ihβ hΓ).2 (ihf hΓ).2 (iha hΓ).2⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr => exact fun hΓ => ⟨(ihl hΓ).1, (ihr hΓ).1⟩
  | delta _ _ _ ihv => exact fun hΓ => ⟨subst_const _ _, (ihv hΓ).1⟩

/-! ## Renamings, weakening, substitution, instantiation -/

/-- Substitutions by variables. -/
def renClass : SubstClass E M H ν where
  C σ := ∀ v, ∃ w, σ v = .var w
  lift := by
    intro n m σ hσ v
    cases v using Fin.lastCases with
    | last => exact ⟨_, Subst.lift_last σ⟩
    | cast v =>
      obtain ⟨w, hw⟩ := hσ v
      exact ⟨_, by rw [Subst.lift_castSucc, hw]; rfl⟩
  wk := by
    intro n m Γ Δ σ hC _ _ s _ v δ x
    obtain ⟨w, hw⟩ := hC v
    rw [hw]
    change den E M H ν _ (.var _) _ = _
    simp [Ren.wkFrom]

/-- Weakening. -/
theorem den_wk (hE : EnvWF E) {m : Nat} {Δ : Ctx ζ ℓ 0 m} (hΔ : E[Δ] ⊢ ok) {s : Expr ζ ℓ m}
    (hs : E[Δ] ⊢ s typ) {u T : Expr ζ ℓ m} (hu : E[Δ] ⊢ u : T) (δ : Fin m → M.Obj)
    (x : M.Obj) :
    den E M H ν (Δ.snoc s) u.wk (Fin.snoc (α := fun _ => M.Obj) δ x) = den E M H ν Δ u δ := by
  have h := (den_subst_aux hE (renClass (M := M) (H := H) (ν := ν)) hu hΔ).1 (Δ.snoc s) Subst.wk (hΔ.snoc hs) (SubstWF.wk s hΔ)
    (fun v => ⟨_, rfl⟩) (Fin.snoc δ x)
  rw [Expr.subst_wk] at h
  rw [h]
  congr 1
  funext v
  simp [Subst.wk]

/-- All typed substitutions. -/
def allClass (hE : EnvWF E) : SubstClass E M H ν where
  C _ := True
  lift _ := trivial
  wk := by
    intro n m Γ Δ σ _ hΔ hσ s hs v δ x
    exact den_wk hE hΔ hs (hσ v) δ x

/-- **Substitution is composition.** -/
theorem den_subst (hE : EnvWF E) {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} (hΓ : E[Γ] ⊢ ok)
    (hΔ : E[Δ] ⊢ ok) {σ : Subst ζ ℓ n m} (hσ : E[Δ] ⊢ σ ⊣ Γ) {e t : Expr ζ ℓ n}
    (he : E[Γ] ⊢ e : t) (δ : Fin m → M.Obj) :
    den E M H ν Δ (e.subst σ) δ = den E M H ν Γ e fun v => den E M H ν Δ (σ v) δ :=
  (den_subst_aux hE (allClass hE (M := M) (H := H) (ν := ν)) he hΓ).1 Δ σ hΔ hσ trivial δ

/-- Instantiation of a bound variable. -/
theorem den_inst (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t v : Expr ζ ℓ n}
    {e' t' : Expr ζ ℓ (n + 1)} (he' : E[Γ.snoc t] ⊢ e' : t') (hv : E[Γ] ⊢ v : t)
    (γ : Fin n → M.Obj) :
    den E M H ν Γ (e'.inst v) γ =
      den E M H ν (Γ.snoc t) e' (Fin.snoc (α := fun _ => M.Obj) γ (den E M H ν Γ v γ)) := by
  have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc (Defeq.regular hv)
  rw [Expr.inst, den_subst hE hΓt hΓ (SubstWF.inst hΓ hv) he' γ]
  congr 1
  funext i
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simp [Subst.id]

end Metalean.StructSemantics
