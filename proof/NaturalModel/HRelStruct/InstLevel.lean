import NaturalModel.HRelStruct.Subst
import MetaleanExt.StructSemantics.LevelInst

/-!
# Level instantiation for `denH`

`denH_instLevel`: for a term typed in `Γ` and a level substitution `ls`, the relational denotation
of `e{ls}` in `Γ{ls}` at the level valuation `ν` is that of `e` in `Γ` at `Level.eval ν ∘ ls`.
A port of Metalean's `den_instLevel` (`StructSemantics/LevelInst.lean`): one induction on the
typing judgement, carrying `den_instLevel`'s statement in both models (`InstOK3`).
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet

universe w

variable {ζ : Sigs} {E : Env ζ} {ℓ ℓ' : Nat} {M : HModelS.{w}} {H₁ : HeadSem ζ M.M₁}
  {H₂ : HeadSem ζ M.M₂} {HR : HeadSemH ζ M} {ls : Param ℓ → Level ℓ'} {ν : Param ℓ' → Nat}

variable (E M H₁ H₂ HR ls ν) in
/-- `den_instLevel`'s statement in both models and for `denH`. -/
def InstOK3 {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) : Prop :=
  InstOK E H₁ ls ν Γ e ∧ InstOK E H₂ ls ν Γ e ∧
    ∀ (γ₁ : Fin n → M.M₁.Obj) (γ₂ : Fin n → M.M₂.Obj) (ρ : Fin n → ZFSet.{w}),
      denH E M H₁ H₂ HR ν (Γ{ls}) (e{ls}) γ₁ γ₂ ρ =
        denH E M H₁ H₂ HR (Level.eval ν ∘ ls) Γ e γ₁ γ₂ ρ

theorem trip_instLevel {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e : Expr ζ ℓ n}
    (h : InstOK3 E M H₁ H₂ HR ls ν Γ e) (γ₁ : Fin n → M.M₁.Obj) (γ₂ : Fin n → M.M₂.Obj)
    (ρ : Fin n → ZFSet.{w}) :
    trip E M H₁ H₂ ν (Γ{ls}) (e{ls}) γ₁ γ₂ (denH E M H₁ H₂ HR ν (Γ{ls}) (e{ls}) γ₁ γ₂ ρ) =
      trip E M H₁ H₂ (Level.eval ν ∘ ls) Γ e γ₁ γ₂
        (denH E M H₁ H₂ HR (Level.eval ν ∘ ls) Γ e γ₁ γ₂ ρ) := by
  simp only [trip]
  rw [h.1 γ₁, h.2.1 γ₂, h.2.2 γ₁ γ₂ ρ]

variable (hE : EnvWF E)
include hE

theorem instH_lam {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {e' t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (he' : E[Γ.snoc t] ⊢ e' : t') (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (iht : InstOK3 E M H₁ H₂ HR ls ν Γ t) (ihe' : InstOK3 E M H₁ H₂ HR ls ν (Γ.snoc t) e') :
    InstOK3 E M H₁ H₂ HR ls ν Γ (.lam t e') := by
  refine ⟨inst_lam hE hΓ ht he' ht' iht.1 ihe'.1, inst_lam hE hΓ ht he' ht' iht.2.1 ihe'.2.1, ?_⟩
  intro γ₁ γ₂ ρ
  have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨l₁, ht⟩
  have hl : bodyLevel E (Γ{ls}.snoc t{ls}) e'{ls} = l₂{ls} :=
    bodyLevel_eq hE (CtxWF.instLevel ls hΓt) (he'.instLevel ls) (ht'.instLevel ls)
  have hl' : bodyLevel E (Γ.snoc t) e' = l₂ := bodyLevel_eq hE hΓt he' ht'
  rw [Expr.inst_lam, denH_lam, denH_lam, hl, hl', Level.eval_inst, iht.2.2 γ₁ γ₂ ρ,
    iht.1 γ₁, iht.2.1 γ₂]
  refine if_congr Iff.rfl rfl ?_
  refine congrArg _ (funext fun a₁ => congrArg _ (funext fun a₂ => congrArg _ (funext fun r => ?_)))
  exact ihe'.2.2 _ _ _

theorem instH_forallE {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (iht : InstOK3 E M H₁ H₂ HR ls ν Γ t) (iht' : InstOK3 E M H₁ H₂ HR ls ν (Γ.snoc t) t') :
    InstOK3 E M H₁ H₂ HR ls ν Γ (.forallE t t') := by
  have h₁ : InstOK E H₁ ls ν Γ (.forallE t t') := inst_forallE hE hΓ ht ht' iht.1 iht'.1
  have h₂ : InstOK E H₂ ls ν Γ (.forallE t t') := inst_forallE hE hΓ ht ht' iht.2.1 iht'.2.1
  refine ⟨h₁, h₂, ?_⟩
  intro γ₁ γ₂ ρ
  have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨l₁, ht⟩
  have hl : tyLevel E (Γ{ls}.snoc t{ls}) t'{ls} = l₂{ls} :=
    tyLevel_eq hE (CtxWF.instLevel ls hΓt) (ht'.instLevel ls)
  have hl' : tyLevel E (Γ.snoc t) t' = l₂ := tyLevel_eq hE hΓt ht'
  have e₁ := h₁ γ₁
  have e₂ := h₂ γ₂
  rw [Expr.inst_forallE] at e₁ e₂
  rw [Expr.inst_forallE, denH_forallE, denH_forallE, hl, hl', Level.eval_inst, e₁, e₂,
    iht.2.2 γ₁ γ₂ ρ, iht.1 γ₁, iht.2.1 γ₂]
  refine congrArg _ (funext fun f₁ => congrArg _ (funext fun f₂ => congrArg _ ?_))
  refine congrArg _ (funext fun a₁ => congrArg _ (funext fun a₂ => congrArg _ (funext fun r => ?_)))
  exact congrArg (fun R => M.witAt R _ _) (iht'.2.2 _ _ _)

theorem instH_aux {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) :
    E[Γ] ⊢ ok → InstOK3 E M H₁ H₂ HR ls ν Γ e₁ ∧ InstOK3 E M H₁ H₂ HR ls ν Γ e₂ := by
  have hvar : ∀ {n} {Γ : Ctx ζ ℓ 0 n} (v : Var n), InstOK3 E M H₁ H₂ HR ls ν Γ (.var v) :=
    fun v => ⟨fun γ => by simp, fun γ => by simp, fun γ₁ γ₂ ρ => by simp⟩
  have hsort : ∀ {n} {Γ : Ctx ζ ℓ 0 n} (l : Level ℓ), InstOK3 E M H₁ H₂ HR ls ν Γ (.sort l) :=
    fun l => ⟨fun γ => by rw [Expr.inst_sort, den_sort, den_sort, sortVal, sortVal, Level.eval_inst],
      fun γ => by rw [Expr.inst_sort, den_sort, den_sort, sortVal, sortVal, Level.eval_inst],
      fun γ₁ γ₂ ρ => by rw [Expr.inst_sort, denH_sort, denH_sort, Level.eval_inst]⟩
  have happ : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {f a : Expr ζ ℓ n}, InstOK3 E M H₁ H₂ HR ls ν Γ f →
      InstOK3 E M H₁ H₂ HR ls ν Γ a → InstOK3 E M H₁ H₂ HR ls ν Γ (.app f a) :=
    fun hf ha => ⟨fun γ => by rw [Expr.instL_app, den_app, den_app, hf.1 γ, ha.1 γ],
      fun γ => by rw [Expr.instL_app, den_app, den_app, hf.2.1 γ, ha.2.1 γ],
      fun γ₁ γ₂ ρ => by
        rw [Expr.instL_app, denH_app, denH_app, hf.2.2 γ₁ γ₂ ρ, ha.2.2 γ₁ γ₂ ρ, ha.1 γ₁,
          ha.2.1 γ₂]⟩
  have hlet : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {t v : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)},
      InstOK3 E M H₁ H₂ HR ls ν Γ (e'.inst v) → InstOK3 E M H₁ H₂ HR ls ν Γ (.letE t v e') :=
    fun hb => ⟨fun γ => by rw [Expr.inst_letE, den_letE, den_letE, ← Expr.instL_inst]; exact hb.1 γ,
      fun γ => by rw [Expr.inst_letE, den_letE, den_letE, ← Expr.instL_inst]; exact hb.2.1 γ,
      fun γ₁ γ₂ ρ => by
        rw [Expr.inst_letE, denH_letE, denH_letE, ← Expr.instL_inst]; exact hb.2.2 γ₁ γ₂ ρ⟩
  have hind : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s us}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n},
      (∀ p, InstOK3 E M H₁ H₂ HR ls ν Γ (ps p)) → (∀ i, InstOK3 E M H₁ H₂ HR ls ν Γ (is i)) →
      InstOK3 E M H₁ H₂ HR ls ν Γ (.ind η s us ps is) := by
    intro n Γ ι η s us ps is hps his
    refine ⟨fun γ => ?_, fun γ => ?_, fun γ₁ γ₂ ρ => ?_⟩
    · have h1 := fun p => (hps p).1 γ
      have h2 := fun i => (his i).1 γ
      simp only [Expr.inst_ind, den_ind, InstLevel.inst_apply, Level.eval_inst, h1, h2]
    · have h1 := fun p => (hps p).2.1 γ
      have h2 := fun i => (his i).2.1 γ
      simp only [Expr.inst_ind, den_ind, InstLevel.inst_apply, Level.eval_inst, h1, h2]
    · have h1 := fun p => trip_instLevel (hps p) γ₁ γ₂ ρ
      have h2 := fun i => trip_instLevel (his i) γ₁ γ₂ ρ
      simp only [Expr.inst_ind, denH_ind, InstLevel.inst_apply, Level.eval_inst, h1, h2]
  have hctor : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s c us}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
      {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n},
      (∀ p, InstOK3 E M H₁ H₂ HR ls ν Γ (ps p)) → (∀ f, InstOK3 E M H₁ H₂ HR ls ν Γ (fds f)) →
      (∀ f, InstOK3 E M H₁ H₂ HR ls ν Γ (recFds f)) →
      InstOK3 E M H₁ H₂ HR ls ν Γ (.ctor η s c us ps fds recFds) := by
    intro n Γ ι η s c us ps fds recFds hps hfds hrec
    refine ⟨fun γ => ?_, fun γ => ?_, fun γ₁ γ₂ ρ => ?_⟩
    · have h1 := fun p => (hps p).1 γ
      have h2 := fun f => (hfds f).1 γ
      have h3 := fun f => (hrec f).1 γ
      simp only [Expr.inst_ctor, den_ctor, InstLevel.inst_apply, Level.eval_inst, h1, h2, h3]
    · have h1 := fun p => (hps p).2.1 γ
      have h2 := fun f => (hfds f).2.1 γ
      have h3 := fun f => (hrec f).2.1 γ
      simp only [Expr.inst_ctor, den_ctor, InstLevel.inst_apply, Level.eval_inst, h1, h2, h3]
    · have h1 := fun p => trip_instLevel (hps p) γ₁ γ₂ ρ
      have h2 := fun f => trip_instLevel (hfds f) γ₁ γ₂ ρ
      have h3 := fun f => trip_instLevel (hrec f) γ₁ γ₂ ρ
      simp only [Expr.inst_ctor, denH_ctor, InstLevel.inst_apply, Level.eval_inst, h1, h2, h3]
  have hrecr : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s us u}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
      {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
      {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n},
      (∀ p, InstOK3 E M H₁ H₂ HR ls ν Γ (ps p)) → (∀ t, InstOK3 E M H₁ H₂ HR ls ν Γ (ms t)) →
      (∀ t c, InstOK3 E M H₁ H₂ HR ls ν Γ (mins t c)) →
      (∀ i, InstOK3 E M H₁ H₂ HR ls ν Γ (is i)) → InstOK3 E M H₁ H₂ HR ls ν Γ maj →
      InstOK3 E M H₁ H₂ HR ls ν Γ (.recr η s us u ps ms mins is maj) := by
    intro n Γ ι η s us u ps ms mins is maj hps hms hmins his hmaj
    refine ⟨fun γ => ?_, fun γ => ?_, fun γ₁ γ₂ ρ => ?_⟩
    · have h1 := fun p => (hps p).1 γ
      have h2 := fun t => (hms t).1 γ
      have h3 := fun t c => (hmins t c).1 γ
      have h4 := fun i => (his i).1 γ
      simp only [Expr.inst_recr, den_recr, InstLevel.inst_apply, Level.eval_inst, h1, h2, h3, h4,
        hmaj.1 γ]
    · have h1 := fun p => (hps p).2.1 γ
      have h2 := fun t => (hms t).2.1 γ
      have h3 := fun t c => (hmins t c).2.1 γ
      have h4 := fun i => (his i).2.1 γ
      simp only [Expr.inst_recr, den_recr, InstLevel.inst_apply, Level.eval_inst, h1, h2, h3, h4,
        hmaj.2.1 γ]
    · have h1 := fun p => trip_instLevel (hps p) γ₁ γ₂ ρ
      have h2 := fun t => trip_instLevel (hms t) γ₁ γ₂ ρ
      have h3 := fun t c => trip_instLevel (hmins t c) γ₁ γ₂ ρ
      have h4 := fun i => trip_instLevel (his i) γ₁ γ₂ ρ
      simp only [Expr.inst_recr, denH_recr, InstLevel.inst_apply, Level.eval_inst, h1, h2, h3, h4,
        trip_instLevel hmaj γ₁ γ₂ ρ]
  have hconst : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {kind nl} {η : Head ζ (.const kind nl)} {us},
      InstOK3 E M H₁ H₂ HR ls ν Γ (.const η us) := by
    intro n Γ kind nl η us
    exact ⟨fun γ => by simp only [Expr.inst_const, den_const, InstLevel.inst_apply, Level.eval_inst],
      fun γ => by simp only [Expr.inst_const, den_const, InstLevel.inst_apply, Level.eval_inst],
      fun γ₁ γ₂ ρ => by
        simp only [Expr.inst_const, denH_const, InstLevel.inst_apply, Level.eval_inst]⟩
  have hquot : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l} {α r : Expr ζ ℓ n},
      InstOK3 E M H₁ H₂ HR ls ν Γ α → InstOK3 E M H₁ H₂ HR ls ν Γ r →
      InstOK3 E M H₁ H₂ HR ls ν Γ (.quot η l α r) := by
    intro n Γ η l α r hα hr
    exact ⟨fun γ => by simp only [Expr.inst_quot, den_quot, Level.eval_inst, hα.1 γ, hr.1 γ],
      fun γ => by simp only [Expr.inst_quot, den_quot, Level.eval_inst, hα.2.1 γ, hr.2.1 γ],
      fun γ₁ γ₂ ρ => by
        simp only [Expr.inst_quot, denH_quot, Level.eval_inst, trip_instLevel hα γ₁ γ₂ ρ,
          trip_instLevel hr γ₁ γ₂ ρ]⟩
  have hquotMk : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l} {α r a : Expr ζ ℓ n},
      InstOK3 E M H₁ H₂ HR ls ν Γ α → InstOK3 E M H₁ H₂ HR ls ν Γ r →
      InstOK3 E M H₁ H₂ HR ls ν Γ a → InstOK3 E M H₁ H₂ HR ls ν Γ (.quotMk η l α r a) := by
    intro n Γ η l α r a hα hr ha
    exact ⟨fun γ => by
        simp only [Expr.inst_quotMk, den_quotMk, Level.eval_inst, hα.1 γ, hr.1 γ, ha.1 γ],
      fun γ => by
        simp only [Expr.inst_quotMk, den_quotMk, Level.eval_inst, hα.2.1 γ, hr.2.1 γ, ha.2.1 γ],
      fun γ₁ γ₂ ρ => by
        simp only [Expr.inst_quotMk, denH_quotMk, Level.eval_inst, trip_instLevel hα γ₁ γ₂ ρ,
          trip_instLevel hr γ₁ γ₂ ρ, trip_instLevel ha γ₁ γ₂ ρ]⟩
  have hquotLift : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l₁ l₂}
      {α r β f h a : Expr ζ ℓ n},
      InstOK3 E M H₁ H₂ HR ls ν Γ α → InstOK3 E M H₁ H₂ HR ls ν Γ r →
      InstOK3 E M H₁ H₂ HR ls ν Γ β → InstOK3 E M H₁ H₂ HR ls ν Γ f →
      InstOK3 E M H₁ H₂ HR ls ν Γ h → InstOK3 E M H₁ H₂ HR ls ν Γ a →
      InstOK3 E M H₁ H₂ HR ls ν Γ (.quotLift η l₁ l₂ α r β f h a) := by
    intro n Γ η l₁ l₂ α r β f h a hα hr hβ hf hh ha
    exact ⟨fun γ => by
        simp only [Expr.inst_quotLift, den_quotLift, Level.eval_inst, hα.1 γ, hr.1 γ, hβ.1 γ,
          hf.1 γ, hh.1 γ, ha.1 γ],
      fun γ => by
        simp only [Expr.inst_quotLift, den_quotLift, Level.eval_inst, hα.2.1 γ, hr.2.1 γ,
          hβ.2.1 γ, hf.2.1 γ, hh.2.1 γ, ha.2.1 γ],
      fun γ₁ γ₂ ρ => by
        simp only [Expr.inst_quotLift, denH_quotLift, Level.eval_inst, trip_instLevel hα γ₁ γ₂ ρ,
          trip_instLevel hr γ₁ γ₂ ρ, trip_instLevel hβ γ₁ γ₂ ρ, trip_instLevel hf γ₁ γ₂ ρ,
          trip_instLevel hh γ₁ γ₂ ρ, trip_instLevel ha γ₁ γ₂ ρ]⟩
  have hquotInd : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l} {α r β f a : Expr ζ ℓ n},
      InstOK3 E M H₁ H₂ HR ls ν Γ α → InstOK3 E M H₁ H₂ HR ls ν Γ r →
      InstOK3 E M H₁ H₂ HR ls ν Γ β → InstOK3 E M H₁ H₂ HR ls ν Γ f →
      InstOK3 E M H₁ H₂ HR ls ν Γ a → InstOK3 E M H₁ H₂ HR ls ν Γ (.quotInd η l α r β f a) := by
    intro n Γ η l α r β f a hα hr hβ hf ha
    exact ⟨fun γ => by
        simp only [Expr.inst_quotInd, den_quotInd, Level.eval_inst, hα.1 γ, hr.1 γ, hβ.1 γ,
          hf.1 γ, ha.1 γ],
      fun γ => by
        simp only [Expr.inst_quotInd, den_quotInd, Level.eval_inst, hα.2.1 γ, hr.2.1 γ, hβ.2.1 γ,
          hf.2.1 γ, ha.2.1 γ],
      fun γ₁ γ₂ ρ => by
        simp only [Expr.inst_quotInd, denH_quotInd, Level.eval_inst, trip_instLevel hα γ₁ γ₂ ρ,
          trip_instLevel hr γ₁ γ₂ ρ, trip_instLevel hβ γ₁ γ₂ ρ, trip_instLevel hf γ₁ γ₂ ρ,
          trip_instLevel ha γ₁ γ₂ ρ]⟩
  induction h with
  | var => exact fun _ => ⟨hvar _, hvar _⟩
  | symm _ ih => exact fun hΓ => (ih hΓ).symm
  | trans _ _ ih₁ ih₂ => exact fun hΓ => ⟨(ih₁ hΓ).1, (ih₂ hΓ).2⟩
  | sortDF => exact fun _ => ⟨hsort _, hsort _⟩
  | constDF => exact fun _ => ⟨hconst, hconst⟩
  | indDF _ _ ihps ihis =>
    exact fun hΓ => ⟨hind (fun p => (ihps p hΓ).1) (fun i => (ihis i hΓ).1),
      hind (fun p => (ihps p hΓ).2) (fun i => (ihis i hΓ).2)⟩
  | ctorDF _ _ _ _ _ _ ihps ihfds ihrecFds _ _ _ =>
    exact fun hΓ => ⟨hctor (fun p => (ihps p hΓ).1) (fun f => (ihfds f hΓ).1)
        (fun f => (ihrecFds f hΓ).1),
      hctor (fun p => (ihps p hΓ).2) (fun f => (ihfds f hΓ).2) (fun f => (ihrecFds f hΓ).2)⟩
  | recrDF _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj _ =>
    exact fun hΓ => ⟨hrecr (fun p => (ihps p hΓ).1) (fun t => (ihms t hΓ).1)
        (fun t c => (ihmins t c hΓ).1) (fun i => (ihis i hΓ).1) (ihmaj hΓ).1,
      hrecr (fun p => (ihps p hΓ).2) (fun t => (ihms t hΓ).2)
        (fun t c => (ihmins t c hΓ).2) (fun i => (ihis i hΓ).2) (ihmaj hΓ).2⟩
  | appDF _ _ _ _ _ _ _ ihf iha _ =>
    exact fun hΓ => ⟨happ (ihf hΓ).1 (iha hΓ).1, happ (ihf hΓ).2 (iha hΓ).2⟩
  | lamDF ht ht₁ ht₂ he₁ he₂ iht _ _ ihe₁ ihe₂ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
    exact ⟨instH_lam hE hΓ ht.left he₁.left ht₁ (iht hΓ).1 (ihe₁ hΓ₁).1,
      instH_lam hE hΓ ht.right he₂.right ht₂ (iht hΓ).2 (ihe₂ hΓ₂).2⟩
  | forallEDF ht h₁ h₂ iht ih₁ ih₂ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
    exact ⟨instH_forallE hE hΓ ht.left h₁.left (iht hΓ).1 (ih₁ hΓ₁).1,
      instH_forallE hE hΓ ht.right h₂.right (iht hΓ).2 (ih₂ hΓ₂).2⟩
  | defeqDF _ _ _ ih => exact ih
  | beta ht ht' he' _ _ _ iht _ ihe' ihe _ ihb =>
    intro hΓ
    have hΓt := hΓ.snoc ⟨_, ht⟩
    exact ⟨happ (instH_lam hE hΓ ht he' ht' (iht hΓ).1 (ihe' hΓt).1) (ihe hΓ).1, (ihb hΓ).1⟩
  | zeta _ _ _ _ _ _ _ ihb => exact fun hΓ => ⟨hlet (ihb hΓ).1, (ihb hΓ).1⟩
  | @eta n Γ _ _ e t t' ht ht' htw hew _ iht _ _ ihew ihe =>
    intro hΓ
    have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨_, ht⟩
    have hv : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have hv := hΓt.var (Fin.last n)
      rwa [Ctx.get_last] at hv
    have htwk' := ht'.wkFrom Γ #t[t] t
    have hbody : E[Γ.snoc t] ⊢ .app e.wk (.var (Fin.last n)) : t' := by
      have hb := Defeq.appDF htw htwk' hew hv (by rw [Expr.inst_wkFrom_last]; exact ht')
      rwa [Expr.inst_wkFrom_last] at hb
    exact ⟨instH_lam hE hΓ ht hbody ht' (iht hΓ).1 (happ (ihew hΓt).1 (hvar _)), (ihe hΓ).1⟩
  | etaStruct _ _ _ _ _ ihmaj ihr => exact fun hΓ => ⟨(ihr hΓ).1, (ihmaj hΓ).1⟩
  | proofIrrel _ _ _ _ ih₁ ih₂ => exact fun hΓ => ⟨(ih₁ hΓ).1, (ih₂ hΓ).1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr => exact fun hΓ => ⟨(ihl hΓ).1, (ihr hΓ).1⟩
  | quotDF _ _ ihα ihr =>
    exact fun hΓ => ⟨hquot (ihα hΓ).1 (ihr hΓ).1, hquot (ihα hΓ).2 (ihr hΓ).2⟩
  | quotMkDF _ _ _ ihα ihr iha =>
    exact fun hΓ => ⟨hquotMk (ihα hΓ).1 (ihr hΓ).1 (iha hΓ).1,
      hquotMk (ihα hΓ).2 (ihr hΓ).2 (iha hΓ).2⟩
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact fun hΓ => ⟨hquotLift (ihα hΓ).1 (ihr hΓ).1 (ihβ hΓ).1 (ihf hΓ).1 (ihh hΓ).1 (iha hΓ).1,
      hquotLift (ihα hΓ).2 (ihr hΓ).2 (ihβ hΓ).2 (ihf hΓ).2 (ihh hΓ).2 (iha hΓ).2⟩
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha _ =>
    exact fun hΓ => ⟨hquotInd (ihα hΓ).1 (ihr hΓ).1 (ihβ hΓ).1 (ihf hΓ).1 (iha hΓ).1,
      hquotInd (ihα hΓ).2 (ihr hΓ).2 (ihβ hΓ).2 (ihf hΓ).2 (iha hΓ).2⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr => exact fun hΓ => ⟨(ihl hΓ).1, (ihr hΓ).1⟩
  | delta _ _ _ ihv => exact fun hΓ => ⟨hconst, (ihv hΓ).1⟩

omit hE in
/-- **Level instantiation** for the relational denotation: the value of `e{ls}` at `ν` is the
value of `e` at `Level.eval ν ∘ ls`. -/
theorem denH_instLevel (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {e t : Expr ζ ℓ n} (he : E[Γ] ⊢ e : t) (γ₁ : Fin n → M.M₁.Obj) (γ₂ : Fin n → M.M₂.Obj)
    (ρ : Fin n → ZFSet.{w}) :
    denH E M H₁ H₂ HR ν (Γ{ls}) (e{ls}) γ₁ γ₂ ρ =
      denH E M H₁ H₂ HR (Level.eval ν ∘ ls) Γ e γ₁ γ₂ ρ :=
  (instH_aux hE he hΓ).1.2.2 γ₁ γ₂ ρ

end NaturalModel.HRelStruct
