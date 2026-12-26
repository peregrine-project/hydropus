import NaturalModel.HRelSem
import NaturalModel.RelSound

open Metalean.OldSet

/-!
# The abstraction theorem for the heterogeneous relational denotation

`hrelSoundness`: for a pair `M` of ZF-presented models whose admissible relations satisfy the
laws `HLaws` (the universe is admissible at the next level, admissible relations at a
proposition are proof-irrelevant, admissible relations are closed under `Π`), every derivable
`Γ ⊢ e₁ ≡ e₂ : t`, valuations `γ₁`, `γ₂` (valid in `Z₁`, `Z₂`) and witnesses `ρ` for the
context give

  `tmH e₁ = tmH e₂ ∧ tmH e₁ ∈ app (app (tmH t) ⟦e₁⟧₁) ⟦e₁⟧₂`.

The proof is the induction of `RelSound.lean`, with Metalean's `soundness` replaced by
`zsoundness` for each model, and the three set-model computations (`sortDF`,
`proofIrrel`, `forallEDF`) replaced by the laws `HLaws`. The rules of the atoms are the
hypotheses `HRelAtomRulesS`, with set-level premises (`HRSemS`): the
relational judgement and the judgements `ZDefeq` in both models.
-/

namespace NaturalModel.SetModel

open Metalean ZFSet NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-- The witness of `∀` at codes `A₁`, `A₂`, families `F₁`, `F₂`, the witness `RA` of the domain
and the witnesses `RF` of the family. -/
noncomputable def HModel.piW (M : HModel.{u}) (A₁ A₂ : ZFSet.{u}) (F₁ F₂ : ZFSet.{u} → ZFSet.{u})
    (RA : ZFSet.{u}) (RF : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  Aczel.lam (M.Z₁.car (M.Z₁.pi A₁ F₁)) fun f₁ => Aczel.lam (M.Z₂.car (M.Z₂.pi A₂ F₂)) fun f₂ =>
    Aczel.pi (M.Z₁.car A₁) fun x₁ => Aczel.pi (M.Z₂.car A₂) fun x₂ =>
      Aczel.pi (Aczel.app (Aczel.app RA x₁) x₂) fun r =>
        Aczel.app (Aczel.app (RF x₁ x₂ r) (Aczel.app f₁ x₁)) (Aczel.app f₂ x₂)

/-- **Laws of the admissible relations.** -/
structure HLaws (M : HModel.{u}) : Prop where
  /-- The universe is an admissible relation at the next level. -/
  sort : ∀ l, M.uR l ∈ M.U (l + 1) (M.Z₁.sort l) (M.Z₂.sort l)
  /-- Admissible relations between propositions have at most one witness. -/
  prop : ∀ p₁ p₂ R, p₁ ∈ M.Z₁.car (M.Z₁.sort 0) → p₂ ∈ M.Z₂.car (M.Z₂.sort 0) →
    R ∈ M.U 0 p₁ p₂ → ∀ x₁ ∈ M.Z₁.car p₁, ∀ x₂ ∈ M.Z₂.car p₂,
    ∀ w ∈ Aczel.app (Aczel.app R x₁) x₂, ∀ w' ∈ Aczel.app (Aczel.app R x₁) x₂, w = w'
  /-- Admissible relations are closed under `∀`. -/
  pi : ∀ (l₁ l₂ : Nat) (A₁ A₂ : ZFSet.{u}) (F₁ F₂ : ZFSet.{u} → ZFSet.{u}) (RA : ZFSet.{u})
    (RF : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}),
    A₁ ∈ M.Z₁.car (M.Z₁.sort l₁) → A₂ ∈ M.Z₂.car (M.Z₂.sort l₁) →
    (∀ x₁ ∈ M.Z₁.car A₁, F₁ x₁ ∈ M.Z₁.car (M.Z₁.sort l₂)) →
    (∀ x₂ ∈ M.Z₂.car A₂, F₂ x₂ ∈ M.Z₂.car (M.Z₂.sort l₂)) →
    RA ∈ M.U l₁ A₁ A₂ →
    (∀ x₁ ∈ M.Z₁.car A₁, ∀ x₂ ∈ M.Z₂.car A₂, ∀ r ∈ Aczel.app (Aczel.app RA x₁) x₂,
      RF x₁ x₂ r ∈ M.U l₂ (F₁ x₁) (F₂ x₂)) →
    M.piW A₁ A₂ F₁ F₂ RA RF ∈ M.U (Nat.imax l₁ l₂) (M.Z₁.pi A₁ F₁) (M.Z₂.pi A₂ F₂)

variable (M : HModel.{u}) (ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u})

/-- The set of witnesses that `x₁` and `x₂` are related at `A`. -/
noncomputable def witH {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (A : Expr ζ 0 n)
    (x₁ x₂ : ZFSet.{u}) : ZFSet.{u} :=
  Aczel.app (Aczel.app (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ A) x₁) x₂

/-- A relational valuation of a context: a witness for each variable. -/
def HRelCtx {n : Nat} (Γ : Ctx ζ 0 0 n) (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) : Prop :=
  ∀ v, ρ v ∈ witH M ε₁ ε₂ εR γ₁ γ₂ ρ (Γ.get v) (γ₁ v) (γ₂ v)

theorem HRelCtx.snoc {n : Nat} {Γ : Ctx ζ 0 0 n} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
    {t : Expr ζ 0 n} {x₁ x₂ r : ZFSet.{u}} (hρ : HRelCtx M ε₁ ε₂ εR Γ γ₁ γ₂ ρ)
    (hr : r ∈ witH M ε₁ ε₂ εR γ₁ γ₂ ρ t x₁ x₂) :
    HRelCtx M ε₁ ε₂ εR (Γ.snoc t) (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) := by
  intro v
  cases v using Fin.lastCases with
  | last => simpa [witH, tmH_wk] using hr
  | cast v => simpa [witH, tmH_wk] using hρ v

theorem tmH_wkClosed {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (e : Expr ζ 0 0) :
    tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (e.wkClosed) = tmH M ε₁ ε₂ εR ![] ![] ![] e := by
  induction n with
  | zero =>
    rw [Subsingleton.elim γ₁ ![], Subsingleton.elim γ₂ ![], Subsingleton.elim ρ ![]]
    rfl
  | succ n ih =>
    rw [Expr.wkClosed, ← Fin.snoc_init_self γ₁, ← Fin.snoc_init_self γ₂,
      ← Fin.snoc_init_self ρ, tmH_wk]
    exact ih _ _ _

/-- The relational semantic judgement at valuations `γ₁`, `γ₂` and witnesses `ρ`: equal relational
denotations, and the relational denotation of `e₁` is a witness at `t`. -/
abbrev HRSem {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (e₁ e₂ t : Expr ζ 0 n) : Prop :=
  tmH M ε₁ ε₂ εR γ₁ γ₂ ρ e₁ = tmH M ε₁ ε₂ εR γ₁ γ₂ ρ e₂ ∧
    tmH M ε₁ ε₂ εR γ₁ γ₂ ρ e₁ ∈ witH M ε₁ ε₂ εR γ₁ γ₂ ρ t (zden M.Z₁ ε₁ ![] γ₁ (e₁)) (zden M.Z₂ ε₂ ![] γ₂ (e₁))

/-- The motive of the relational abstraction theorem. -/
def HRMotive {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ t : Expr ζ 0 n) : Prop :=
  ∀ γ₁ γ₂ ρ : Fin n → ZFSet.{u}, ZCtx M.Z₁ ε₁ ![] γ₁ Γ → ZCtx M.Z₂ ε₂ ![] γ₂ Γ →
    HRelCtx M ε₁ ε₂ εR Γ γ₁ γ₂ ρ → HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ e₁ e₂ t

section Cases

variable {E : Env ζ} (L : HLaws M) (hrule₁ : ZRules M.Z₁ E ε₁ ![])
  (hrule₂ : ZRules M.Z₂ E ε₂ ![]) (hE : EnvWF E)

/-- `var`. -/
theorem hcase_var {n : Nat} {Γ : Ctx ζ 0 0 n} (v : Fin n) :
    HRMotive M ε₁ ε₂ εR Γ (.var v) (.var v) (Γ.get v) :=
  fun _ _ _ _ _ hρ => ⟨rfl, hρ v⟩

include hrule₁ hrule₂ hE in
/-- `symm`. -/
theorem hcase_symm {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (ih : HRMotive M ε₁ ε₂ εR Γ e₁ e₂ t) :
    HRMotive M ε₁ ε₂ εR Γ e₂ e₁ t := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨he, hm⟩ := ih γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  unfold HRSem
  rw [← (zsoundness _ hrule₁ hE h γ₁ hγ₁).eq, ← (zsoundness _ hrule₂ hE h γ₂ hγ₂).eq,
    ← he]
  exact ⟨rfl, hm⟩

/-- `trans`. -/
theorem hcase_trans {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ e₃ t : Expr ζ 0 n}
    (ih₁ : HRMotive M ε₁ ε₂ εR Γ e₁ e₂ t) (ih₂ : HRMotive M ε₁ ε₂ εR Γ e₂ e₃ t) :
    HRMotive M ε₁ ε₂ εR Γ e₁ e₃ t := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨he₁, hm⟩ := ih₁ γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  exact ⟨he₁.trans (ih₂ γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1, hm⟩

/-- `defeqDF`. -/
theorem hcase_defeq {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t₁ t₂ : Expr ζ 0 n} {l : Level 0}
    (iht : HRMotive M ε₁ ε₂ εR Γ t₁ t₂ (.sort l)) (ihe : HRMotive M ε₁ ε₂ εR Γ e₁ e₂ t₁) :
    HRMotive M ε₁ ε₂ εR Γ e₁ e₂ t₂ := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨he, hm⟩ := ihe γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  refine ⟨he, ?_⟩
  unfold witH at hm ⊢
  rwa [← (iht γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1]

/-- The witnesses at a universe are the admissible relations. -/
theorem witH_sort {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (l : Level 0) {a₁ a₂ : ZFSet.{u}}
    (h₁ : a₁ ∈ M.Z₁.car (M.Z₁.sort (l.eval ![]))) (h₂ : a₂ ∈ M.Z₂.car (M.Z₂.sort (l.eval ![]))) :
    witH M ε₁ ε₂ εR γ₁ γ₂ ρ (.sort l) a₁ a₂ = M.U (l.eval ![]) a₁ a₂ := by
  unfold witH
  show Aczel.app (Aczel.app (M.uR _) _) _ = _
  rw [HModel.uR, Aczel.app_lam h₁, Aczel.app_lam h₂]

include L in
/-- `sortDF`. -/
theorem hcase_sort {n : Nat} {Γ : Ctx ζ 0 0 n} (l : Level 0) :
    HRMotive M ε₁ ε₂ εR Γ (.sort l) (.sort l) (.sort (.succ l)) := by
  intro γ₁ γ₂ ρ _ _ _
  refine ⟨rfl, ?_⟩
  have h₁ := M.Z₁.sort_mem (l.eval ![])
  have h₂ := M.Z₂.sort_mem (l.eval ![])
  rw [← Level.eval_succ] at h₁ h₂
  show _ ∈ witH M ε₁ ε₂ εR γ₁ γ₂ ρ (.sort (.succ l)) (M.Z₁.sort (l.eval ![]))
    (M.Z₂.sort (l.eval ![]))
  rw [witH_sort M ε₁ ε₂ εR γ₁ γ₂ ρ _ h₁ h₂, Level.eval_succ]
  exact L.sort _

include L hrule₁ hrule₂ hE in
/-- `proofIrrel`: witnesses at a proposition are equal. -/
theorem hcase_proofIrrel {n : Nat} {Γ : Ctx ζ 0 0 n} {p h₁ h₂ : Expr ζ 0 n}
    (hp : E[Γ] ⊢ p : .prop) (hh₁ : E[Γ] ⊢ h₁ : p) (hh₂ : E[Γ] ⊢ h₂ : p)
    (ihp : HRMotive M ε₁ ε₂ εR Γ p p .prop) (ih₁ : HRMotive M ε₁ ε₂ εR Γ h₁ h₁ p)
    (ih₂ : HRMotive M ε₁ ε₂ εR Γ h₂ h₂ p) : HRMotive M ε₁ ε₂ εR Γ h₁ h₂ p := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sp₁ := (zsoundness _ hrule₁ hE hp γ₁ hγ₁).mem
  have sp₂ := (zsoundness _ hrule₂ hE hp γ₂ hγ₂).mem
  have s₁₁ := (zsoundness _ hrule₁ hE hh₁ γ₁ hγ₁).mem
  have s₁₂ := (zsoundness _ hrule₂ hE hh₁ γ₂ hγ₂).mem
  have s₂₁ := (zsoundness _ hrule₁ hE hh₂ γ₁ hγ₁).mem
  have s₂₂ := (zsoundness _ hrule₂ hE hh₂ γ₂ hγ₂).mem
  have e₁ := M.Z₁.prop_irrel _ sp₁ _ s₂₁ _ s₁₁
  have e₂ := M.Z₂.prop_irrel _ sp₂ _ s₂₂ _ s₁₂
  obtain ⟨_, hm₁⟩ := ih₁ γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨_, hm₂⟩ := ih₂ γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  rw [e₁, e₂] at hm₂
  refine ⟨?_, hm₁⟩
  obtain ⟨_, hmp⟩ := ihp γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  rw [witH_sort M ε₁ ε₂ εR γ₁ γ₂ ρ _ sp₁ sp₂] at hmp
  exact L.prop _ _ _ sp₁ sp₂ hmp _ s₁₁ _ s₁₂ _ hm₁ _ hm₂

/-- The witnesses at a `Π`-type are functions of related arguments and their witnesses. -/
theorem witH_forallE {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (A : Expr ζ 0 n)
    (B : Expr ζ 0 (n + 1)) {f₁ f₂ : ZFSet.{u}}
    (h₁ : f₁ ∈ M.Z₁.car (zden M.Z₁ ε₁ ![] γ₁ (.forallE A B)))
    (h₂ : f₂ ∈ M.Z₂.car (zden M.Z₂ ε₂ ![] γ₂ (.forallE A B))) :
    witH M ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE A B) f₁ f₂ =
      Aczel.pi (M.Z₁.car (zden M.Z₁ ε₁ ![] γ₁ A)) fun x₁ =>
        Aczel.pi (M.Z₂.car (zden M.Z₂ ε₂ ![] γ₂ A)) fun x₂ =>
        Aczel.pi (witH M ε₁ ε₂ εR γ₁ γ₂ ρ A x₁ x₂) fun r =>
          witH M ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) B
            (Aczel.app f₁ x₁) (Aczel.app f₂ x₂) := by
  unfold witH
  rw [show tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE A B) =
    Aczel.lam (M.Z₁.car (zden M.Z₁ ε₁ ![] γ₁ (.forallE A B))) fun f₁ =>
    Aczel.lam (M.Z₂.car (zden M.Z₂ ε₂ ![] γ₂ (.forallE A B))) fun f₂ =>
      Aczel.pi (M.Z₁.car (zden M.Z₁ ε₁ ![] γ₁ A)) fun x₁ =>
      Aczel.pi (M.Z₂.car (zden M.Z₂ ε₂ ![] γ₂ A)) fun x₂ =>
        Aczel.pi (Aczel.app (Aczel.app (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ A) x₁) x₂) fun r =>
          Aczel.app (Aczel.app (tmH M ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) B)
            (Aczel.app f₁ x₁)) (Aczel.app f₂ x₂) from rfl, Aczel.app_lam h₁, Aczel.app_lam h₂]


include hrule₁ hrule₂ hE in
/-- `appDF`. -/
theorem hcase_app {n : Nat} {Γ : Ctx ζ 0 0 n} {f₁ f₂ a₁ a₂ t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE t t') (ha : E[Γ] ⊢ a₁ ≡ a₂ : t)
    (ihf : HRMotive M ε₁ ε₂ εR Γ f₁ f₂ (.forallE t t')) (iha : HRMotive M ε₁ ε₂ εR Γ a₁ a₂ t) :
    HRMotive M ε₁ ε₂ εR Γ (.app f₁ a₁) (.app f₂ a₂) (t'.inst a₁) := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨hfe, hfm⟩ := ihf γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨hae, ham⟩ := iha γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sf₁ := zsoundness _ hrule₁ hE hf γ₁ hγ₁
  have sf₂ := zsoundness _ hrule₂ hE hf γ₂ hγ₂
  have sa₁ := zsoundness _ hrule₁ hE ha γ₁ hγ₁
  have sa₂ := zsoundness _ hrule₂ hE ha γ₂ hγ₂
  constructor
  · simp only [tmH]
    rw [hfe, hae, sa₁.eq, sa₂.eq]
  · rw [witH_forallE M ε₁ ε₂ εR γ₁ γ₂ ρ t t' sf₁.mem sf₂.mem] at hfm
    have h1 := aczel_app_mem_pi hfm sa₁.mem
    beta_reduce at h1
    have h2 := aczel_app_mem_pi h1 sa₂.mem
    beta_reduce at h2
    have h3 := aczel_app_mem_pi h2 ham
    beta_reduce at h3
    unfold witH at h3 ⊢
    rw [tmH_inst]
    exact h3

include hrule₁ hrule₂ hE in
/-- `beta`. -/
theorem hcase_beta {n : Nat} {Γ : Ctx ζ 0 0 n} {e t : Expr ζ 0 n} {e' t' : Expr ζ 0 (n + 1)}
    (he : E[Γ] ⊢ e : t) (hd : E[Γ] ⊢ .app (.lam t e') e ≡ e'.inst e : t'.inst e)
    (ihe : HRMotive M ε₁ ε₂ εR Γ e e t) (ihr : HRMotive M ε₁ ε₂ εR Γ (e'.inst e) (e'.inst e) (t'.inst e)) :
    HRMotive M ε₁ ε₂ εR Γ (.app (.lam t e') e) (e'.inst e) (t'.inst e) := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have se₁ := (zsoundness _ hrule₁ hE he γ₁ hγ₁).mem
  have se₂ := (zsoundness _ hrule₂ hE he γ₂ hγ₂).mem
  have heq : tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (.app (.lam t e') e) = tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (e'.inst e) := by
    rw [tmH_inst]
    show Aczel.app (Aczel.app (Aczel.app (Aczel.lam _ _) _) _) _ = _
    simp only [Aczel.app_lam se₁, Aczel.app_lam se₂]
    have hm : tmH M ε₁ ε₂ εR γ₁ γ₂ ρ e ∈
        Aczel.app (Aczel.app (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ t) (zden M.Z₁ ε₁ ![] γ₁ (e))) (zden M.Z₂ ε₂ ![] γ₂ (e)) :=
      (ihe γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
    rw [Aczel.app_lam hm]
  refine ⟨heq, ?_⟩
  rw [heq, (zsoundness _ hrule₁ hE hd γ₁ hγ₁).eq, (zsoundness _ hrule₂ hE hd γ₂ hγ₂).eq]
  exact (ihr γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

include hrule₁ hrule₂ hE in
/-- `zeta`. -/
theorem hcase_zeta {n : Nat} {Γ : Ctx ζ 0 0 n} {t v r : Expr ζ 0 n} {e' : Expr ζ 0 (n + 1)}
    (hd : E[Γ] ⊢ .letE t v e' ≡ e'.inst v : r)
    (ihr : HRMotive M ε₁ ε₂ εR Γ (e'.inst v) (e'.inst v) r) :
    HRMotive M ε₁ ε₂ εR Γ (.letE t v e') (e'.inst v) r := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have heq : tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (.letE t v e') = tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (e'.inst v) := by
    rw [tmH_inst]; rfl
  refine ⟨heq, ?_⟩
  rw [heq, (zsoundness _ hrule₁ hE hd γ₁ hγ₁).eq, (zsoundness _ hrule₂ hE hd γ₂ hγ₂).eq]
  exact (ihr γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

theorem zden_lam {n : Nat} (Z : ZModel.{u}) (ε : Atom ζ 0 → ZFSet.{u}) (γ : Fin n → ZFSet.{u})
    (t : Expr ζ 0 n) (b : Expr ζ 0 (n + 1)) :
    zden Z ε ![] γ (.lam t b) = Aczel.lam (Z.car (zden Z ε ![] γ t)) fun x =>
      zden Z ε ![] (Fin.snoc γ x) b := rfl

include hrule₁ hrule₂ hE in
/-- `lamDF`. -/
theorem hcase_lam {n : Nat} {Γ : Ctx ζ 0 0 n} {l₁ : Level 0} {t₁ t₂ : Expr ζ 0 n}
    {e₁' e₂' t' : Expr ζ 0 (n + 1)} (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁)
    (hd : E[Γ] ⊢ .lam t₁ e₁' ≡ .lam t₂ e₂' : .forallE t₁ t')
    (iht : HRMotive M ε₁ ε₂ εR Γ t₁ t₂ (.sort l₁))
    (ihe₁ : HRMotive M ε₁ ε₂ εR (Γ.snoc t₁) e₁' e₂' t')
    (ihe₂ : HRMotive M ε₁ ε₂ εR (Γ.snoc t₂) e₁' e₂' t') :
    HRMotive M ε₁ ε₂ εR Γ (.lam t₁ e₁') (.lam t₂ e₂') (.forallE t₁ t') := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have st₁ := zsoundness _ hrule₁ hE ht γ₁ hγ₁
  have st₂ := zsoundness _ hrule₂ hE ht γ₂ hγ₂
  have sd₁ := zsoundness _ hrule₁ hE hd γ₁ hγ₁
  have sd₂ := zsoundness _ hrule₂ hE hd γ₂ hγ₂
  have htt := (iht γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1
  constructor
  · simp only [tmH]
    rw [st₁.eq, st₂.eq, htt]
    refine Aczel.lam_congr fun x₁ hx₁ => Aczel.lam_congr fun x₂ hx₂ =>
      Aczel.lam_congr fun r hr => ?_
    exact (ihe₂ _ _ _ (ZCtx.snoc hγ₁ hx₁) (ZCtx.snoc hγ₂ hx₂)
      (HRelCtx.snoc M ε₁ ε₂ εR hρ hr)).1
  · rw [witH_forallE M ε₁ ε₂ εR γ₁ γ₂ ρ t₁ t' sd₁.mem sd₂.mem]
    refine aczel_lam_mem_pi fun x₁ hx₁ => aczel_lam_mem_pi fun x₂ hx₂ =>
      aczel_lam_mem_pi fun r hr => ?_
    have h := (ihe₁ _ _ _ (ZCtx.snoc hγ₁ hx₁) (ZCtx.snoc hγ₂ hx₂)
      (HRelCtx.snoc M ε₁ ε₂ εR hρ hr)).2
    rw [zden_lam, zden_lam, Aczel.app_lam hx₁, Aczel.app_lam hx₂]
    exact h

include L hrule₁ hrule₂ hE in
/-- `forallEDF`. -/
theorem hcase_forallE {n : Nat} {Γ : Ctx ζ 0 0 n} {l₁ l₂ : Level 0} {t₁ t₂ : Expr ζ 0 n}
    {t₁' t₂' : Expr ζ 0 (n + 1)} (h1 : E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁)
    (h2 : E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' : .sort l₂)
    (hd : E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' : .sort (.imax l₁ l₂))
    (ih1 : HRMotive M ε₁ ε₂ εR Γ t₁ t₂ (.sort l₁))
    (ih2 : HRMotive M ε₁ ε₂ εR (Γ.snoc t₁) t₁' t₂' (.sort l₂))
    (ih3 : HRMotive M ε₁ ε₂ εR (Γ.snoc t₂) t₁' t₂' (.sort l₂)) :
    HRMotive M ε₁ ε₂ εR Γ (.forallE t₁ t₁') (.forallE t₂ t₂') (.sort (.imax l₁ l₂)) := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have s1₁ := zsoundness _ hrule₁ hE h1 γ₁ hγ₁
  have s1₂ := zsoundness _ hrule₂ hE h1 γ₂ hγ₂
  have sd₁ := zsoundness _ hrule₁ hE hd γ₁ hγ₁
  have sd₂ := zsoundness _ hrule₂ hE hd γ₂ hγ₂
  obtain ⟨e1, m1⟩ := ih1 γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  rw [witH_sort M ε₁ ε₂ εR γ₁ γ₂ ρ _ s1₁.mem s1₂.mem] at m1
  constructor
  · simp only [tmH]
    rw [sd₁.eq, sd₂.eq, s1₁.eq, s1₂.eq, e1]
    refine Aczel.lam_congr fun f₁ _ => Aczel.lam_congr fun f₂ _ =>
      Aczel.pi_congr fun x₁ hx₁ => Aczel.pi_congr fun x₂ hx₂ => Aczel.pi_congr fun r hr => ?_
    rw [(ih3 _ _ _ (ZCtx.snoc hγ₁ hx₁) (ZCtx.snoc hγ₂ hx₂)
      (HRelCtx.snoc M ε₁ ε₂ εR hρ hr)).1]
  · rw [witH_sort M ε₁ ε₂ εR γ₁ γ₂ ρ _ sd₁.mem sd₂.mem, Level.eval_imax]
    exact L.pi _ _ _ _ _ _ _ _ s1₁.mem s1₂.mem
      (fun x₁ hx₁ => (zsoundness _ hrule₁ hE h2 _ (ZCtx.snoc hγ₁ hx₁)).mem)
      (fun x₂ hx₂ => (zsoundness _ hrule₂ hE h2 _ (ZCtx.snoc hγ₂ hx₂)).mem) m1
      fun x₁ hx₁ x₂ hx₂ r hr => by
        have m2 := (ih2 _ _ _ (ZCtx.snoc hγ₁ hx₁) (ZCtx.snoc hγ₂ hx₂)
          (HRelCtx.snoc M ε₁ ε₂ εR hρ hr)).2
        rwa [witH_sort M ε₁ ε₂ εR _ _ _ _ (zsoundness _ hrule₁ hE h2 _ (ZCtx.snoc hγ₁ hx₁)).mem
          (zsoundness _ hrule₂ hE h2 _ (ZCtx.snoc hγ₂ hx₂)).mem] at m2


/-- `constDF`, from `RelAtomRules.decl`. -/
theorem hcase_const {n : Nat} {Γ : Ctx ζ 0 0 n} {kind : ConstKind} {nlevels : Nat}
    (η : Head ζ (.const kind nlevels)) (ls : Fin nlevels → Level 0)
    (hdeclR : εR (.const η ls) ∈ witH M ε₁ ε₂ εR ![] ![] ![] (E.get η).constType{ls}
      (ε₁ (.const η ls)) (ε₂ (.const η ls))) :
    HRMotive M ε₁ ε₂ εR Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed := by
  intro γ₁ γ₂ ρ _ _ _
  refine ⟨rfl, ?_⟩
  unfold witH at hdeclR ⊢
  rw [tmH_wkClosed]
  exact hdeclR

include hrule₁ hrule₂ hE in
/-- `delta`, from `RelAtomRules.delta`. -/
theorem hcase_delta {n : Nat} {Γ : Ctx ζ 0 0 n} {nlevels : Nat}
    {η : Head ζ (.const .def nlevels)} {ls : Fin nlevels → Level 0}
    (hdeltaR : εR (.const η ls) = tmH M ε₁ ε₂ εR ![] ![] ![] (E.get η).defValue{ls})
    (hd : E[Γ] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed)
    (ihv : HRMotive M ε₁ ε₂ εR Γ (E.get η).defValue{ls}.wkClosed
      (E.get η).defValue{ls}.wkClosed (E.get η).constType{ls}.wkClosed) :
    HRMotive M ε₁ ε₂ εR Γ (.const η ls) (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have heq : tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (.const η ls) =
      tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (E.get η).defValue{ls}.wkClosed := by
    rw [tmH_wkClosed]
    exact hdeltaR
  refine ⟨heq, ?_⟩
  rw [heq, (zsoundness _ hrule₁ hE hd γ₁ hγ₁).eq, (zsoundness _ hrule₂ hE hd γ₂ hγ₂).eq]
  exact (ihv γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

include hrule₁ hrule₂ hE in
/-- `eta`. -/
theorem hcase_eta {n : Nat} {Γ : Ctx ζ 0 0 n} {e t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)}
    (he : E[Γ] ⊢ e : .forallE t t')
    (hd : E[Γ] ⊢ .lam t (.app e.wk (.var (Fin.last n))) ≡ e : .forallE t t')
    (ihe : HRMotive M ε₁ ε₂ εR Γ e e (.forallE t t')) :
    HRMotive M ε₁ ε₂ εR Γ (.lam t (.app e.wk (.var (Fin.last n)))) e (.forallE t t') := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have se₁ := zsoundness _ hrule₁ hE he γ₁ hγ₁
  have se₂ := zsoundness _ hrule₂ hE he γ₂ hγ₂
  have hm₀ := (ihe γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  have hm := hm₀
  rw [witH_forallE M ε₁ ε₂ εR γ₁ γ₂ ρ t t' se₁.mem se₂.mem] at hm
  have heq : tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (.lam t (.app e.wk (.var (Fin.last n)))) =
      tmH M ε₁ ε₂ εR γ₁ γ₂ ρ e := by
    have hbody : ∀ x₁ x₂ r, tmH M ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r)
        (.app e.wk (.var (Fin.last n))) =
        Aczel.app (Aczel.app (Aczel.app (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ e) x₁) x₂) r := by
      intro x₁ x₂ r
      simp only [tmH, tmH_wk, Fin.snoc_last]
      simp!
    simp only [tmH] at hbody ⊢
    simp only [hbody]
    conv_rhs => rw [← aczel_lam_app hm]
    refine Aczel.lam_congr fun x₁ hx₁ => ?_
    have h1 := aczel_app_mem_pi hm hx₁
    conv_rhs => rw [← aczel_lam_app h1]
    refine Aczel.lam_congr fun x₂ hx₂ => ?_
    have h2 := aczel_app_mem_pi h1 hx₂
    exact aczel_lam_app h2
  refine ⟨heq, ?_⟩
  rw [heq, (zsoundness _ hrule₁ hE hd γ₁ hγ₁).eq, (zsoundness _ hrule₂ hE hd γ₂ hγ₂).eq]
  exact hm₀

end Cases

/-- The relational judgement and the two set-level judgements. -/
def HRSemS {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (e₁ e₂ t : Expr ζ 0 n) : Prop :=
  HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ e₁ e₂ t ∧ ZDefeq M.Z₁ ε₁ ![] γ₁ e₁ e₂ t ∧ ZDefeq M.Z₂ ε₂ ![] γ₂ e₁ e₂ t

structure HRelInductiveRulesS
    {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) : Prop where
  ind : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {s ps₁ ps₂ is₁ is₂},
    (∀ p, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p) (ps₂ p)
      (I.paramType ls ps₁ p)) →
    (∀ i, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (is₁ i) (is₂ i)
      (I.indexType ls s ps₁ is₁ i)) →
    HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂)
      (.sort I.level{ls})
  ctor : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
      {s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂},
    (∀ p, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p) (ps₂ p)
      (I.paramType ls ps₁ p)) →
    (∀ f, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (fds₁ f) (fds₂ f)
      (((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
    (∀ f, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (recFds₁ f) (recFds₂ f)
      (((I.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁))) →
    HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (fun i => (I.ctors s c).targetIndex ls ps₁ fds₁ i))
  recr : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
      {s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    I.RecAllowed l →
    (∀ p, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p) (ps₂ p)
      (I.paramType ls ps₁ p)) →
    (∀ s, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ s) (ms₂ s)
      (I.motiveType η ls ps₁ l s)) →
    (∀ s c, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ s c) (mins₂ s c)
      (I.caseFnType η ls ps₁ ms₁ s c)) →
    (∀ i, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (is₁ i) (is₂ i)
      (I.indexType ls s ps₁ is₁ i)) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (maj₁) (maj₂)
      (.ind η s ls ps₁ is₁) →
    HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  iota : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l ps ms mins s c fds recFds},
    I.LargeElim →
    (∀ p, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (ps p) (ps p)
      (I.paramType ls ps p)) →
    (∀ s, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (ms s) (ms s)
      (I.motiveType η ls ps l s)) →
    (∀ s c, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (mins s c) (mins s c)
      (I.caseFnType η ls ps ms s c)) →
    (∀ f, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (fds f) (fds f)
      (((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (recFds f) (recFds f)
      (((I.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ (I.iotaLhs η ls l ps ms mins s c fds recFds)
      (I.iotaRhs η ls l ps ms mins s c fds recFds)
      (I.iotaType η ls ps ms s c fds recFds)
  etaStruct : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
      {s c ps is maj} (h : I.IsStructure s c),
    (∀ p, HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (ps p) (ps p) (I.paramType ls ps p)) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (maj) (maj)
      (.ind η s ls ps is) →
    HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ (h.rebuildTerm η ls ps maj) (maj)
      (.ind η s ls ps is)

structure HRelQuotRulesS
    (η : Head ζ .quot) (eqHead : Head ζ (.inductive Eq.sig)) : Prop where
  quot : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l α₁ α₂ r₁ r₂},
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ (.quot η l α₁ r₁) (.quot η l α₂ r₂)
      (.sort (.max .one l))
  quotMk : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l α₁ α₂ r₁ r₂ a₁ a₂},
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (a₁) (a₂)
      (α₁) →
    HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂)
      (.quot η l α₁ r₁)
  quotLift : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂},
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l₁) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (β₁) (β₂)
      (.sort l₂) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (f₁) (f₂)
      (.forallE α₁ β₁.wk) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (h₁) (h₂)
      (Quot.compatType eqHead l₂ α₁ r₁ β₁ f₁) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (a₁) (a₂)
      (.quot η l₁ α₁ r₁) →
    HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂)
      (β₁)
  quotInd : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂},
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (β₁) (β₂)
      (Quot.motiveType η l α₁ r₁) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (f₁) (f₂)
      (Quot.minorType η l α₁ r₁ β₁) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (a₁) (a₂)
      (.quot η l α₁ r₁) →
    HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂)
      (.app β₁ a₁)
  quotIota : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ α r β f h a},
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (α) (α)
      (.sort l₁) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (r) (r)
      (Quot.relType α) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (β) (β)
      (.sort l₂) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (f) (f)
      (.forallE α β.wk) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (h) (h)
      (Quot.compatType eqHead l₂ α r β f) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (a) (a)
      (α) →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) β →
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ (.app f a) (.app f a) β →
    HRSem M ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) (.app f a)
      (β)

structure HRelAtomRulesS (E : Env ζ) : Prop where
  /-- The relational interpretation of each constant is a witness at its type (the relational
  counterpart of `SemDecls`). -/
  decl : ∀ {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels))
    (ls : Fin nlevels → Level 0),
    εR (.const η ls) ∈ witH M ε₁ ε₂ εR ![] ![] ![] (E.get η).constType{ls} (ε₁ (.const η ls))
      (ε₂ (.const η ls))
  /-- Definitions unfold relationally (the relational counterpart of `SemDeclRules.delta`). -/
  delta : ∀ {nlevels : Nat} (η : Head ζ (.const .def nlevels)) (ls : Fin nlevels → Level 0),
    εR (.const η ls) = tmH M ε₁ ε₂ εR ![] ![] ![] (E.get η).defValue{ls}
  /-- The relational rules of each inductive block. -/
  inductiveRules : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0),
    HRelInductiveRulesS M ε₁ ε₂ εR (E.get η).block η ls
  /-- The relational rules of each quotient. -/
  quotientRules : ∀ η : Head ζ .quot, HRelQuotRulesS M ε₁ ε₂ εR η (E.get η).eqHead


section Premises

variable {E : Env ζ} (hrule₁ : ZRules M.Z₁ E ε₁ ![])
  (hrule₂ : ZRules M.Z₂ E ε₂ ![]) (hE : EnvWF E)

include hrule₁ hrule₂ hE

theorem hrsemS_of {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (ih : HRMotive M ε₁ ε₂ εR Γ e₁ e₂ t) (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (γ₁ γ₂ ρ : Fin n → ZFSet.{u})
    (hγ₁ : ZCtx M.Z₁ ε₁ ![] γ₁ Γ) (hγ₂ : ZCtx M.Z₂ ε₂ ![] γ₂ Γ) (hρ : HRelCtx M ε₁ ε₂ εR Γ γ₁ γ₂ ρ) :
    HRSemS M ε₁ ε₂ εR γ₁ γ₂ ρ e₁ e₂ t :=
  ⟨ih γ₁ γ₂ ρ hγ₁ hγ₂ hρ, zsoundness _ hrule₁ hE h γ₁ hγ₁,
    zsoundness _ hrule₂ hE h γ₂ hγ₂⟩

end Premises

section Main

variable {E : Env ζ} (L : HLaws M) (hrule₁ : ZRules M.Z₁ E ε₁ ![])
  (hrule₂ : ZRules M.Z₂ E ε₂ ![]) (hE : EnvWF E)
  {εR} (hA : HRelAtomRulesS M ε₁ ε₂ εR E)

include L hrule₁ hrule₂ hE hA

/-- **The abstraction theorem from the relational atom rules with set-level premises.** -/
theorem hrelSoundness {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) : HRMotive M ε₁ ε₂ εR Γ e₁ e₂ t := by
  suffices H : E[Γ] ⊢ e₁ ≡ e₂ : t → HRMotive M ε₁ ε₂ εR Γ e₁ e₂ t from H h
  induction h with
  | var => exact fun _ => hcase_var M ε₁ ε₂ εR _
  | symm h ih => exact fun _ => hcase_symm M ε₁ ε₂ εR hrule₁ hrule₂ hE h (ih h)
  | trans h₁ h₂ ih₁ ih₂ => exact fun _ => hcase_trans M ε₁ ε₂ εR (ih₁ h₁) (ih₂ h₂)
  | sortDF => exact fun _ => hcase_sort M ε₁ ε₂ εR L _
  | @constDF _ _ _ _ η ls _ _ _ => exact fun _ => hcase_const M ε₁ ε₂ εR η ls (hA.decl η ls)
  | indDF hps his ihps ihis =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).ind
      (fun p => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihps p (hps p)) (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) fun i => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihis i (his i)) (his i) γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  | ctorDF hps hfds hrecs _ _ _ ihps ihfds ihrecs _ _ _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).ctor
      (fun p => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihps p (hps p)) (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (fun f => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihfds f (hfds f)) (hfds f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      fun f => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihrecs f (hrecs f)) (hrecs f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  | recrDF hallowed hps hms hmins his hmaj _ ihps ihms ihmins ihis ihmaj _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).recr hallowed
      (fun p => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihps p (hps p)) (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (fun s => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihms s (hms s)) (hms s) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun s c => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihmins s c (hmins s c)) (hmins s c) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun i => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihis i (his i)) (his i) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihmaj hmaj) hmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | appDF _ _ hf ha _ _ _ ihf iha _ =>
    exact fun _ => hcase_app M ε₁ ε₂ εR hrule₁ hrule₂ hE hf ha (ihf hf) (iha ha)
  | lamDF ht _ _ he₁ he₂ iht _ _ ihe₁ ihe₂ =>
    exact fun hd => hcase_lam M ε₁ ε₂ εR hrule₁ hrule₂ hE ht hd (iht ht)
      (ihe₁ he₁) (ihe₂ he₂)
  | forallEDF h1 h2 h3 ih1 ih2 ih3 =>
    exact fun hd => hcase_forallE M ε₁ ε₂ εR L hrule₁ hrule₂ hE h1 h2 hd (ih1 h1)
      (ih2 h2) (ih3 h3)
  | defeqDF ht he iht ihe => exact fun _ => hcase_defeq M ε₁ ε₂ εR (iht ht) (ihe he)
  | beta _ _ _ he _ hr _ _ _ ihe _ ihr =>
    exact fun hd => hcase_beta M ε₁ ε₂ εR hrule₁ hrule₂ hE he hd (ihe he) (ihr hr)
  | zeta _ _ _ hr _ _ _ ihr =>
    exact fun hd => hcase_zeta M ε₁ ε₂ εR hrule₁ hrule₂ hE hd (ihr hr)
  | eta _ _ _ _ he _ _ _ _ ihe =>
    exact fun hd => hcase_eta M ε₁ ε₂ εR hrule₁ hrule₂ hE he hd (ihe he)
  | etaStruct h hps hmaj _ ihps ihmaj _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).etaStruct h
      (fun p => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihps p (hps p)) (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihmaj hmaj) hmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | proofIrrel hp hh₁ hh₂ ihp ih₁ ih₂ =>
    exact fun _ => hcase_proofIrrel M ε₁ ε₂ εR L hrule₁ hrule₂ hE hp hh₁ hh₂ (ihp hp)
      (ih₁ hh₁) (ih₂ hh₂)
  | iota hallowed hps hms hmins hfds hrecs _ _ _ ihps ihms ihmins ihfds ihrecs _ _ _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).iota hallowed
      (fun p => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihps p (hps p)) (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (fun s => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihms s (hms s)) (hms s) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun s c => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihmins s c (hmins s c)) (hmins s c) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun f => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihfds f (hfds f)) (hfds f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) fun f => hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihrecs f (hrecs f)) (hrecs f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  | quotDF hα hr ihα ihr =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quot
      (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihα hα) hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihr hr) hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotMkDF hα hr ha ihα ihr iha =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotMk
      (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihα hα) hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihr hr) hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (iha ha) ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotLiftDF hα hr hβ hf hh ha ihα ihr ihβ ihf ihh iha =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotLift
      (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihα hα) hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihr hr) hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihβ hβ) hβ γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihf hf) hf γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihh hh) hh γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (iha ha) ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotIndDF hα hr hβ hf ha _ ihα ihr ihβ ihf iha _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotInd
      (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihα hα) hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihr hr) hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihβ hβ) hβ γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihf hf) hf γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (iha ha) ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotIota hα hr hβ hf hh ha hl hrr ihα ihr ihβ ihf ihh iha ihl ihrr =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotIota
      (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihα hα) hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihr hr) hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihβ hβ) hβ γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihf hf) hf γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihh hh) hh γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (iha ha) ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihl hl) hl γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (hrsemS_of M ε₁ ε₂ εR hrule₁ hrule₂ hE (ihrr hrr) hrr γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | @delta _ _ _ η ls _ _ hv _ ihv =>
    exact fun hd => hcase_delta M ε₁ ε₂ εR hrule₁ hrule₂ hE (hA.delta η ls) hd (ihv hv)

end Main
