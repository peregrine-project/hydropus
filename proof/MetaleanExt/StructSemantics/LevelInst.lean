module

public import MetaleanExt.StructSemantics.Substitution
public import Metalean.Typing.InstLevel

/-!
# Level instantiation

For a term typed in `Γ` and a level substitution `ls`, the value of `e{ls}` in `Γ{ls}` at the level
valuation `ν` is the value of `e` in `Γ` at `Level.eval ν ∘ ls` (`den_instLevel`). The levels on
binders agree since `Level.eval ν l{ls} = Level.eval (Level.eval ν ∘ ls) l` (`Level.eval_inst`)
and typing is stable under level instantiation (`Defeq.instLevel`, `CtxWF.instLevel`).
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} (E : Env ζ) {ℓ ℓ' : Nat} {M : StructModel.{w}} (H : HeadSem ζ M)
  (ls : Param ℓ → Level ℓ') (ν : Param ℓ' → Nat)

/-- The value of `e{ls}` is the value of `e` at the composite valuation. -/
def InstOK {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) : Prop :=
  ∀ γ, den E M H ν (Γ{ls}) (e{ls}) γ = den E M H (Level.eval ν ∘ ls) Γ e γ

variable {E H ls ν} (hE : EnvWF E)
include hE

theorem inst_lam {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {e' t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (he' : E[Γ.snoc t] ⊢ e' : t') (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (iht : InstOK E H ls ν Γ t) (ihe' : InstOK E H ls ν (Γ.snoc t) e') :
    InstOK E H ls ν Γ (.lam t e') := by
  intro γ
  have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨l₁, ht⟩
  have hl : bodyLevel E (Γ{ls}.snoc t{ls}) e'{ls} = l₂{ls} :=
    bodyLevel_eq hE (CtxWF.instLevel ls hΓt) (he'.instLevel ls) (ht'.instLevel ls)
  have hl' : bodyLevel E (Γ.snoc t) e' = l₂ := bodyLevel_eq hE hΓt he' ht'
  rw [Expr.inst_lam, den_lam, den_lam, hl, hl', Level.eval_inst, iht γ]
  congr 1
  funext x
  exact ihe' _

theorem inst_forallE {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (iht : InstOK E H ls ν Γ t) (iht' : InstOK E H ls ν (Γ.snoc t) t') :
    InstOK E H ls ν Γ (.forallE t t') := by
  intro γ
  have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨l₁, ht⟩
  have hl : tyLevel E (Γ{ls}.snoc t{ls}) t'{ls} = l₂{ls} :=
    tyLevel_eq hE (CtxWF.instLevel ls hΓt) (ht'.instLevel ls)
  have hl' : tyLevel E (Γ.snoc t) t' = l₂ := tyLevel_eq hE hΓt ht'
  rw [Expr.inst_forallE, den_forallE, den_forallE, hl, hl', Level.eval_inst]
  have hA := iht γ
  congr 2
  · rw [hA]
  · rw [hA]
    apply heq_of_eq
    funext x
    exact congrArg _ (iht' _)

theorem instLevel_aux {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) :
    E[Γ] ⊢ ok → InstOK E H ls ν Γ e₁ ∧ InstOK E H ls ν Γ e₂ := by
  have hvar : ∀ {n} {Γ : Ctx ζ ℓ 0 n} (v : Var n), InstOK E H ls ν Γ (.var v) :=
    fun v γ => by simp
  have hsort : ∀ {n} {Γ : Ctx ζ ℓ 0 n} (l : Level ℓ), InstOK E H ls ν Γ (.sort l) :=
    fun l γ => by rw [Expr.inst_sort, den_sort, den_sort, sortVal, sortVal, Level.eval_inst]
  have happ : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {f a : Expr ζ ℓ n}, InstOK E H ls ν Γ f →
      InstOK E H ls ν Γ a → InstOK E H ls ν Γ (.app f a) :=
    fun hf ha γ => by rw [Expr.instL_app, den_app, den_app, hf γ, ha γ]
  have hlet : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {t v : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)},
      InstOK E H ls ν Γ (e'.inst v) → InstOK E H ls ν Γ (.letE t v e') :=
    fun hb γ => by rw [Expr.inst_letE, den_letE, den_letE, ← Expr.instL_inst]; exact hb γ
  have hind : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s us}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n},
      (∀ p, InstOK E H ls ν Γ (ps p)) → (∀ i, InstOK E H ls ν Γ (is i)) →
      InstOK E H ls ν Γ (.ind η s us ps is) := by
    intro n Γ ι η s us ps is hps his γ
    simp only [InstOK] at hps his
    simp only [Expr.inst_ind, den_ind, InstLevel.inst_apply, Level.eval_inst, hps, his]
  have hctor : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s c us}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
      {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n},
      (∀ p, InstOK E H ls ν Γ (ps p)) → (∀ f, InstOK E H ls ν Γ (fds f)) →
      (∀ f, InstOK E H ls ν Γ (recFds f)) → InstOK E H ls ν Γ (.ctor η s c us ps fds recFds) := by
    intro n Γ ι η s c us ps fds recFds hps hfds hrec γ
    simp only [InstOK] at hps hfds hrec
    simp only [Expr.inst_ctor, den_ctor, InstLevel.inst_apply, Level.eval_inst, hps, hfds, hrec]
  have hrecr : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s us u}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
      {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
      {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n},
      (∀ p, InstOK E H ls ν Γ (ps p)) → (∀ t, InstOK E H ls ν Γ (ms t)) →
      (∀ t c, InstOK E H ls ν Γ (mins t c)) → (∀ i, InstOK E H ls ν Γ (is i)) →
      InstOK E H ls ν Γ maj → InstOK E H ls ν Γ (.recr η s us u ps ms mins is maj) := by
    intro n Γ ι η s us u ps ms mins is maj hps hms hmins his hmaj γ
    simp only [InstOK] at hps hms hmins his hmaj
    simp only [Expr.inst_recr, den_recr, InstLevel.inst_apply, Level.eval_inst, hps, hms, hmins,
      his, hmaj]
  have hconst : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {kind nl} {η : Head ζ (.const kind nl)} {us},
      InstOK E H ls ν Γ (.const η us) := by
    intro n Γ kind nl η us γ
    simp only [Expr.inst_const, den_const, InstLevel.inst_apply, Level.eval_inst]
  have hquot : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l} {α r : Expr ζ ℓ n},
      InstOK E H ls ν Γ α → InstOK E H ls ν Γ r → InstOK E H ls ν Γ (.quot η l α r) := by
    intro n Γ η l α r hα hr γ
    simp only [Expr.inst_quot, den_quot, Level.eval_inst, hα γ, hr γ]
  have hquotMk : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l} {α r a : Expr ζ ℓ n},
      InstOK E H ls ν Γ α → InstOK E H ls ν Γ r → InstOK E H ls ν Γ a →
      InstOK E H ls ν Γ (.quotMk η l α r a) := by
    intro n Γ η l α r a hα hr ha γ
    simp only [Expr.inst_quotMk, den_quotMk, Level.eval_inst, hα γ, hr γ, ha γ]
  have hquotLift : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l₁ l₂}
      {α r β f h a : Expr ζ ℓ n},
      InstOK E H ls ν Γ α → InstOK E H ls ν Γ r → InstOK E H ls ν Γ β → InstOK E H ls ν Γ f →
      InstOK E H ls ν Γ h → InstOK E H ls ν Γ a →
      InstOK E H ls ν Γ (.quotLift η l₁ l₂ α r β f h a) := by
    intro n Γ η l₁ l₂ α r β f h a hα hr hβ hf hh ha γ
    simp only [Expr.inst_quotLift, den_quotLift, Level.eval_inst, hα γ, hr γ, hβ γ, hf γ, hh γ,
      ha γ]
  have hquotInd : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l} {α r β f a : Expr ζ ℓ n},
      InstOK E H ls ν Γ α → InstOK E H ls ν Γ r → InstOK E H ls ν Γ β → InstOK E H ls ν Γ f →
      InstOK E H ls ν Γ a → InstOK E H ls ν Γ (.quotInd η l α r β f a) := by
    intro n Γ η l α r β f a hα hr hβ hf ha γ
    simp only [Expr.inst_quotInd, den_quotInd, Level.eval_inst, hα γ, hr γ, hβ γ, hf γ, ha γ]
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
    exact ⟨inst_lam hE hΓ ht.left he₁.left ht₁ (iht hΓ).1 (ihe₁ hΓ₁).1,
      inst_lam hE hΓ ht.right he₂.right ht₂ (iht hΓ).2 (ihe₂ hΓ₂).2⟩
  | forallEDF ht h₁ h₂ iht ih₁ ih₂ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
    exact ⟨inst_forallE hE hΓ ht.left h₁.left (iht hΓ).1 (ih₁ hΓ₁).1,
      inst_forallE hE hΓ ht.right h₂.right (iht hΓ).2 (ih₂ hΓ₂).2⟩
  | defeqDF _ _ _ ih => exact ih
  | beta ht ht' he' _ _ _ iht _ ihe' ihe _ ihb =>
    intro hΓ
    have hΓt := hΓ.snoc ⟨_, ht⟩
    exact ⟨happ (inst_lam hE hΓ ht he' ht' (iht hΓ).1 (ihe' hΓt).1) (ihe hΓ).1, (ihb hΓ).1⟩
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
    exact ⟨inst_lam hE hΓ ht hbody ht' (iht hΓ).1 (happ (ihew hΓt).1 (hvar _)), (ihe hΓ).1⟩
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
variable (M H ls ν) in
/-- **Level instantiation**: the value of `e{ls}` at `ν` is the value of `e` at
`Level.eval ν ∘ ls`. -/
theorem den_instLevel (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {e t : Expr ζ ℓ n}
    (he : E[Γ] ⊢ e : t) (γ : Fin n → M.Obj) :
    den E M H ν (Γ{ls}) (e{ls}) γ = den E M H (Level.eval ν ∘ ls) Γ e γ :=
  (instLevel_aux hE he hΓ).1 γ

end Metalean.StructSemantics
