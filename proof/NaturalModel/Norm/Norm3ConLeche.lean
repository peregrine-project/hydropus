import NaturalModel.Norm.ConLeche
import Metalean.Injectivity.Inversion
import NaturalModel.Norm.Norm2MutualProp
import CLAccept.Main
import CLAccept.Kit
import ConLeche.Verify.BinderLoop
import CLAccept.G3.Axiom
import EraseProof.BErase.CtorInv
import NaturalModel.Norm.Norm2RecrOpt

/-!
# Variable-headed terms

`VarHead e`: the Metalean term `e` is a variable applied to arguments.
-/

namespace NaturalModel.Norm

open Metalean CLAccept

variable {ζ : Sigs}

/-- **The image of the bridge** at depth `d`: con-leche terms `a`, `b` over a context that the
bridge relates (`CtxOK`), whose free variables are typed by it (`FvTys`), with translations `x`,
`y` typed at one type `A`. -/
structure BridgePair (E : Env ζ) (B : CBinds ζ) (lps : LvCtx) {d : Nat} (Γ : Ctx ζ lps.ℓ 0 d)
    (tys : Nat → CExpr) (a b : CExpr) (x y A : Expr ζ lps.ℓ d) : Prop where
  ctx : CtxOK E B lps Γ tys
  fva : FvTys tys d a
  fvb : FvTys tys d b
  tra : TrX B lps d d a x
  trb : TrX B lps d d b y
  tyx : E[Γ] ⊢ x : A
  tyy : E[Γ] ⊢ y : A

/-! ## (i) Partial correctness -/

/-- **The `true` runs** (every environment and context the bridge relates): a run of con-leche's
conversion check that returns `true` on two translations typed at one type gives their
conversion at that type. Con-leche's run gives a derivation (`isDefEqCore_bridge`), the
derivation a Metalean conversion or two proofs (`defeq_ml`), and proof irrelevance at the common
type closes the second case (`ConvOK.typed`). -/
theorem isDefEqCore_true_sound {E : Env ζ} {B : CBinds ζ} {lps : LvCtx} {env : ConLeche.Env}
    (hEC : EnvCorr E B lps env) (hO : Open E B lps env) {d : Nat} {a b : CExpr}
    {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d}
    (hp : BridgePair E B lps Γ tys a b x y A)
    (hrun : ConLeche.isDefEqCore .verified false env d a b = .ok true) : E[Γ] ⊢ x ≡ y : A :=
  ConvOK.typed hEC.wf hp.ctx.wf
    (defeq_ml hEC hO (ConLeche.RulesG.isDefEqCore_bridge hrun) Γ tys hp.ctx hp.fva hp.fvb x y A A
      hp.tra hp.trb hp.tyx hp.tyy) hp.tyx hp.tyy

/-- **The open step of the `false` runs on con-leche's side.** Lennon-Bertrand's decomposition: a
conversion checker does not refute a conversion when it is complete for its own rules and its rules
are complete for the typed conversion. The second is stated by `RulesCompleteSteps`; the first is
this field. -/
structure DefeqFalseSteps (E : Env ζ) (B : CBinds ζ) (lps : LvCtx) (env : ConLeche.Env) :
    Prop where
  /-- **Completeness of the algorithm for its rules** (con-leche's side): a run on a conversion
  that con-leche's rules derive does not return `false`. -/
  algoComplete : ∀ {d : Nat} {a b : CExpr}, ConLeche.RulesG.DefEq env d a b →
    ConLeche.isDefEqCore .verified false env d a b ≠ .ok false

/-! ### Injectivity: what Metalean's definitional inversion gives -/

section Inversion
variable {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

/-- Injectivity of sorts (`TypeEq.sort_model_inj`). -/
theorem conv_sort_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {l₁ l₂ : Level ℓ}
    (h : E[Γ] ⊢ .sort l₁ ≡ .sort l₂ typ) : l₁ = l₂ :=
  TypeEq.sort_model_inj hE hΓ h

/-- Injectivity of Π-types (`TypeEq.forallE_model_inj`). -/
theorem conv_forallE_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t₁ t₂ : Expr ζ ℓ n}
    {t₁' t₂' : Expr ζ ℓ (n + 1)} (h : E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ) :
    E[Γ] ⊢ t₁ ≡ t₂ typ ∧ E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' typ :=
  let h' := TypeEq.forallE_model_inj hE hΓ h
  ⟨h'.1, h'.2.1⟩

/-- Injectivity of inductive types (`Defeq.ind_model_inv`). -/
theorem conv_ind_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls₁ ls₂ : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
    {X : Expr ζ ℓ n} (h : E[Γ] ⊢ .ind η s ls₁ ps₁ is₁ ≡ .ind η s ls₂ ps₂ is₂ : X) :
    ls₁ = ls₂ ∧ (∀ p, ∃ t : Expr ζ ℓ n, E[Γ] ⊢ ps₁ p ≡ ps₂ p : t) ∧
      ∀ i, ∃ t : Expr ζ ℓ n, E[Γ] ⊢ is₁ i ≡ is₂ i : t :=
  Defeq.ind_model_inv hE hΓ h

/-- Injectivity of quotient types (upstream's `TypeEq.quot_inj`). -/
theorem conv_quot_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {η : Head ζ .quot} {u u' : Level ℓ}
    {α α' r r' : Expr ζ ℓ n} (h : E[Γ] ⊢ .quot η u α r ≡ .quot η u' α' r' typ) :
    u = u' ∧ E[Γ] ⊢ α ≡ α' : .sort u ∧ E[Γ] ⊢ r ≡ r' : Quot.relType α :=
  Metalean.TypeEq.quot_inj hE hΓ h

/-- No confusion of sorts and Π-types, from Metalean's domain model (`Metalean/Injectivity/`):
convertible types have equal values (`typeValue_eq`), and the values of a sort and of a Π-type have
different head layers. -/
theorem conv_sort_forallE (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {l : Level ℓ} {t : Expr ζ ℓ n}
    {t' : Expr ζ ℓ (n + 1)} : ¬ E[Γ] ⊢ .sort l ≡ .forallE t t' typ := by
  intro h
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp [value, eval_eq E Γ (.sort _), evaluate, eval_pi, pi] at e

/-- **Injectivity of λ**, from weakening, application to the new variable and β: two convertible
λ-terms have convertible domains, and convertible bodies in the context extended by the left
domain, at the codomain of the left λ's type. -/
theorem conv_lam_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {A₁ A₂ T : Expr ζ ℓ n}
    {b₁ b₂ : Expr ζ ℓ (n + 1)} (h : E[Γ] ⊢ .lam A₁ b₁ ≡ .lam A₂ b₂ : T) :
    ∃ B₁ : Expr ζ ℓ (n + 1), E[Γ] ⊢ T ≡ .forallE A₁ B₁ typ ∧ E[Γ] ⊢ A₁ ≡ A₂ typ ∧
      E[Γ.snoc A₁] ⊢ b₁ ≡ b₂ : B₁ := by
  obtain ⟨B₁, -, hb₁, hT₁⟩ := Defeq.lam_inv h.left
  obtain ⟨B₂, -, hb₂, hT₂⟩ := Defeq.lam_inv h.right
  obtain ⟨hA, hB⟩ := conv_forallE_inj hE hΓ (hT₁.symm.trans hT₂)
  obtain ⟨l₁, hA₁⟩ := hA.left
  have hΓ1 : E[Γ.snoc A₁] ⊢ ok := hΓ.snoc ⟨_, hA₁⟩
  obtain ⟨l₂, hB₁⟩ := hB.left
  obtain ⟨k, hAk⟩ := TypeEq.sort_uniq hE hΓ hA
  -- the conversion at `Π A₁ B₁`, weakened by `A₁`
  have hc : E[Γ] ⊢ .lam A₁ b₁ ≡ .lam A₂ b₂ : .forallE A₁ B₁ := hT₁.conv h
  have hw := hc.wk A₁
  simp only [Expr.wk, Expr.wkFrom_lam (le_refl n), Expr.wkFrom_forallE (le_refl n)] at hw
  have hv : E[Γ.snoc A₁] ⊢ .var (Fin.last n) : A₁.wk := hΓ1.varLast
  have hA₁w : E[Γ.snoc A₁] ⊢ A₁.wkFrom n : .sort l₁ := by simpa [Expr.wk] using hA₁.wk A₁
  have hB₁w : E[(Γ.snoc A₁).snoc (A₁.wkFrom n)] ⊢ B₁.wkFrom n : .sort l₂ :=
    Defeq.wkFrom Γ (Ctx.nil.snoc A₁) A₁ hB₁
  have hb₁w : E[(Γ.snoc A₁).snoc (A₁.wkFrom n)] ⊢ b₁.wkFrom n : B₁.wkFrom n :=
    Defeq.wkFrom Γ (Ctx.nil.snoc A₁) A₁ hb₁
  -- β on the left
  have β₁ := Defeq.beta hA₁w hB₁w hb₁w hv
    (by rw [Expr.inst_wkFrom_last]; exact hB₁) (by rw [Expr.inst_wkFrom_last, Expr.inst_wkFrom_last]; exact hb₁)
  rw [Expr.inst_wkFrom_last, Expr.inst_wkFrom_last] at β₁
  -- application congruence
  have happ := Defeq.appDF hA₁w hB₁w hw hv (by rw [Expr.inst_wkFrom_last]; exact hB₁)
  rw [Expr.inst_wkFrom_last] at happ
  -- β on the right, in the context extended by `A₁`
  have hA₂w : E[Γ.snoc A₁] ⊢ A₂.wkFrom n : .sort k := by simpa [Expr.wk] using hAk.right.wk A₁
  obtain ⟨l₃, hB₂t⟩ := hB.right
  have hB₂w : E[(Γ.snoc A₁).snoc (A₂.wkFrom n)] ⊢ B₂.wkFrom n : .sort l₃ :=
    Defeq.wkFrom Γ (Ctx.nil.snoc A₂) A₁ (Defeq.snocConvTy hA hB₂t)
  have hb₂w : E[(Γ.snoc A₁).snoc (A₂.wkFrom n)] ⊢ b₂.wkFrom n : B₂.wkFrom n :=
    Defeq.wkFrom Γ (Ctx.nil.snoc A₂) A₁ hb₂
  have hAkw : E[Γ.snoc A₁] ⊢ A₁.wkFrom n ≡ A₂.wkFrom n : .sort k := by
    simpa [Expr.wk] using hAk.wk A₁
  have hv₂ : E[Γ.snoc A₁] ⊢ .var (Fin.last n) : A₂.wkFrom n :=
    (TypeEq.ofDefEq hAkw).conv (by simpa [Expr.wk] using hv)
  have β₂ := Defeq.beta hA₂w hB₂w hb₂w hv₂
    (by rw [Expr.inst_wkFrom_last]; exact hB₂t) (by rw [Expr.inst_wkFrom_last, Expr.inst_wkFrom_last]; exact Defeq.snocConvTy hA.symm hb₂)
  rw [Expr.inst_wkFrom_last, Expr.inst_wkFrom_last] at β₂
  exact ⟨B₁, hT₁, hA, (β₁.symm.trans happ).trans (hB.symm.conv β₂)⟩

/-- **A λ-term against any term of its Π-type**: the body is convertible with the other side,
weakened and applied to the new variable (weakening, application and β, as in
`conv_lam_inj`). -/
theorem conv_lam_app (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {A₁ f : Expr ζ ℓ n}
    {b₁ B₁ : Expr ζ ℓ (n + 1)} (h : E[Γ] ⊢ .lam A₁ b₁ ≡ f : .forallE A₁ B₁) :
    E[Γ.snoc A₁] ⊢ b₁ ≡ .app f.wk (.var (Fin.last n)) : B₁ := by
  obtain ⟨B, -, hb₁, hT₁⟩ := Defeq.lam_inv h.left
  obtain ⟨hA, hB⟩ := conv_forallE_inj hE hΓ hT₁
  obtain ⟨l₁, hA₁⟩ := hA.left
  obtain ⟨l₂, hB₁⟩ := hB.left
  have hb₁' : E[Γ.snoc A₁] ⊢ b₁ : B₁ := hB.symm.conv hb₁
  have hΓ1 : E[Γ.snoc A₁] ⊢ ok := hΓ.snoc ⟨_, hA₁⟩
  have hw := h.wk A₁
  simp only [Expr.wk, Expr.wkFrom_lam (le_refl n), Expr.wkFrom_forallE (le_refl n)] at hw
  have hv : E[Γ.snoc A₁] ⊢ .var (Fin.last n) : A₁.wk := hΓ1.varLast
  have hA₁w : E[Γ.snoc A₁] ⊢ A₁.wkFrom n : .sort l₁ := by simpa [Expr.wk] using hA₁.wk A₁
  have hB₁w : E[(Γ.snoc A₁).snoc (A₁.wkFrom n)] ⊢ B₁.wkFrom n : .sort l₂ :=
    Defeq.wkFrom Γ (Ctx.nil.snoc A₁) A₁ hB₁
  have hb₁w : E[(Γ.snoc A₁).snoc (A₁.wkFrom n)] ⊢ b₁.wkFrom n : B₁.wkFrom n :=
    Defeq.wkFrom Γ (Ctx.nil.snoc A₁) A₁ hb₁'
  have β₁ := Defeq.beta hA₁w hB₁w hb₁w hv
    (by rw [Expr.inst_wkFrom_last]; exact hB₁)
    (by rw [Expr.inst_wkFrom_last, Expr.inst_wkFrom_last]; exact hb₁')
  rw [Expr.inst_wkFrom_last, Expr.inst_wkFrom_last] at β₁
  have happ := Defeq.appDF hA₁w hB₁w hw hv (by rw [Expr.inst_wkFrom_last]; exact hB₁)
  rw [Expr.inst_wkFrom_last] at happ
  exact β₁.symm.trans happ

/-- **Injectivity of constructors** at a block that is not a proposition: from Metalean's model
(`EraseProof.CtorInv.Defeq.ctor_model_inv`), and at a structure from the ι rule of its
projections (`EraseProof.CtorInv.Defeq.struct_ctor_inv`; a structure has no recursive field). -/
theorem conv_ctor_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {rfs₁ rfs₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (hl : (E.get η).block.level{ls} ≠ .zero)
    (h : E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ rfs₁ ≡ .ctor η s c ls ps₂ fds₂ rfs₂ : T) :
    (∀ f, ∃ A, E[Γ] ⊢ fds₁ f ≡ fds₂ f : A) ∧ ∀ f, ∃ A, E[Γ] ⊢ rfs₁ f ≡ rfs₂ f : A := by
  by_cases hst : (E.get η).block.IsStructure s c
  · exact ⟨EraseProof.CtorInv.Defeq.struct_ctor_inv hE hΓ hst h,
      fun f => (hst.no_recursive.false f).elim⟩
  · exact EraseProof.CtorInv.Defeq.ctor_model_inv hE hΓ (by simpa using hl) hst h

/-- **No confusion of distinct constructors** at a block that is not a proposition: from
Metalean's model (`EraseProof.CtorInv.Defeq.ctor_model_idx_eq`); a structure has one
constructor. -/
theorem conv_ctor_noConf (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c c' : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {fds₁ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {fds₂ : Fin (ι.ctors s c').nfields → Expr ζ ℓ n}
    {rfs₁ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    {rfs₂ : Fin (ι.ctors s c').nrecFields → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (hl : (E.get η).block.level{ls} ≠ .zero)
    (h : E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ rfs₁ ≡ .ctor η s c' ls ps₂ fds₂ rfs₂ : T) : c = c' := by
  by_cases hst : (E.get η).block.IsStructure s c
  · exact (hst.ctor_unique c').symm
  · exact EraseProof.CtorInv.Defeq.ctor_model_idx_eq hE hΓ (by simpa using hl) hst h

end Inversion

/-- **The inversion fact that the model does not give**, at closed levels (NF-A): the
characterisation of neutral conversion for variables at the inductive types whose relation is
`IndEl` (a block of level other than `0` without structure constructor: no proof irrelevance and
no structure η there). Injectivity and no confusion of constructors are theorems
(`conv_ctor_inj`, `conv_ctor_noConf`), and this field follows from the open steps of
normalization (`convInversionSteps_of_recr`); over `[Nat]` it holds (`convInversionSteps_natEnv`). -/
structure ConvInversionSteps (E : Env ζ) : Prop where
  /-- Neutral conversion for variables at the inductive types of blocks of level other than `0`
  without structure constructor: convertible variables are equal. -/
  varNeutral : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {v w : Fin n},
    E[Γ] ⊢ ok → (E.get η).block.level{ls}.eval ![] ≠ 0 →
    (∀ s c, ¬ (E.get η).block.IsStructure s c) →
    E[Γ] ⊢ .var v ≡ .var w : .ind η s ls ps is → v = w

/-- **The relation at a non-structural inductive type of a block of level other than `0`** is
`IndEl`: the other cases of `TyB2` do not apply to a weak-head normal `ind` (`WhNfX.det`; a
proposition by `Defeq.ind_inv`). -/
theorem TyB2.indEl_of_ind {E : Env ζ} (hE : EnvWF E) {K n : Nat} {Γ : Ctx ζ 0 0 n}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {is : Fin (ι.nindices s) → Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ (.ind η s ls ps is) P)
    (hΓ : E[Γ] ⊢ ok) (hl : (E.get η).block.level{ls} ≠ .zero)
    (hns : ∀ s c, ¬ (E.get η).block.IsStructure s c) {t t' : Expr ζ 0 n} (hP : P t t') :
    ∃ PF : FRel ζ ι n, IndEl E Γ η ls PF s t t' := by
  rw [TyB2_eq] at h
  cases h with
  | prop hT _ =>
    obtain ⟨-, -, -, -, hT'⟩ := hT.ind_inv
    exact absurd (TypeEq.sort_inj hE hΓ hT').symm hl
  | ne _ _ hT he _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ne he) .refl hT
    subst this; cases he
  | univ l' _ _ hT _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.sort l') .refl hT
    cases this
  | pi PA PB _ _ hT _ _ _ _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) .refl hT
    cases this
  | ind PF _ _ _ hT _ _ hP' =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hT
    cases this
    exact ⟨_, ((hP' t t').mp hP).2⟩
  | struct hst PF _ _ _ hT _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hT
    cases this
    exact (hns _ _ hst).elim

/-- **Convertible variables at a non-structural inductive type of a block of level other than `0`
are equal**, from the fundamental lemma of `Norm2` (`fundId2`, with `indRulesValid_of_recr`): the
relation there is `IndEl` (`TyB2.indEl_of_ind`); a variable does not reduce to a constructor, and
two variables related as neutrals are the same variable. -/
theorem conv_var_ind_eq {E : Env ζ} (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRecrValid E)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {v w : Fin n} (hΓ : E[Γ] ⊢ ok)
    (hl : (E.get η).block.level{ls}.eval ![] ≠ 0)
    (hns : ∀ s c, ¬ (E.get η).block.IsStructure s c)
    (h : E[Γ] ⊢ .var v ≡ .var w : .ind η s ls ps is) : v = w := by
  obtain ⟨K, P, hT, -, hP⟩ := fundId2 hE hN (indRulesValid_of_recr hE hN hR) hΓ h
  have hl' : (E.get η).block.level{ls} ≠ .zero := fun h0 => hl (by rw [h0]; simp)
  obtain ⟨PF, hI⟩ := TyB2.indEl_of_ind hE hT hΓ hl' hns hP
  cases hI with
  | ctor h1 _ _ _ _ _ =>
    have := WhNfX.det (.ne (.var v)) (.ctor _ _ _ _ _ _ _) .refl h1
    cases this
  | ne hne =>
    obtain ⟨e, e', h1, h2, h3⟩ := hne
    have he := WhNfX.det (.ne (.var v)) (.ne h3.isNe.1) .refl h1
    have he' := WhNfX.det (.ne (.var w)) (.ne h3.isNe.2) .refl h2
    subst he he'
    cases h3
    rfl

/-- **`ConvInversionSteps` follows from the open steps of normalization** (`IndRecrValid`):
`conv_var_ind_eq`. -/
theorem convInversionSteps_of_recr {E : Env ζ} (hE : EnvWF E) (hN : NFASigs ζ)
    (hR : IndRecrValid E) : ConvInversionSteps E :=
  ⟨fun hΓ hl hns h => conv_var_ind_eq hE hN hR hΓ hl hns h⟩

/-- `RecSort` of a block from `RecSort` of its image under a map of signatures (`RecSort` reads
the signature and the structure constructors, which the map preserves). -/
theorem RecSort.of_map {ζ₀ ζ₁ : Sigs} {ι : IndSig} {I : Inductive ζ₀ ι} (q : ζ₀ ⟶ ζ₁)
    (h : RecSort (I.map q)) : RecSort I :=
  ⟨h.1, h.2.1, fun s c hs => h.2.2 s c (hs.map q)⟩

/-- **The open recursor steps hold over an environment whose blocks are `RecSort` and not
propositions** (`Nat`, `List α`, binary trees, mutual blocks of such sorts): the premises of
`recrDF` exclude `RecSort` blocks, and those of `recrDFProp` blocks of level `0`. -/
theorem indRecrValid_of_recSort {E : Env ζ}
    (hRS : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), RecSort (E.get η).block)
    (hL : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0),
      (E.get η).block.level{ls} ≠ .zero) : IndRecrValid E where
  recrDF := by
    intro ζ₀ E₀ p _ n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂
      _ _ _ _ _ _ _ hnrs
    refine (hnrs (RecSort.of_map p.sigs ?_)).elim
    have h := hRS (η.map p.sigs)
    rwa [Env.get_map, Entry.block_map] at h
  recrDFProp := by
    intro ζ₀ E₀ p _ n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ _ _ hz
    refine (hL (η.map p.sigs) ls ?_).elim
    rw [Env.get_map, Entry.block_map]
    exact hz

/-! ## (ii) Termination on the image of NF-A -/

/-- **Termination of the runs** over an environment the bridge relates: con-leche's runs of
`whnf` on the translation of a typed term and of `isDefEqCore` on two translations typed at one
type answer. -/
structure ConLecheTerm (E : Env ζ) (B : CBinds ζ) (lps : LvCtx) (env : ConLeche.Env) : Prop where
  /-- `whnf` answers on the translation of a typed term. -/
  whnf : ∀ {d : Nat} {e : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {x A : Expr ζ lps.ℓ d}, CtxOK E B lps Γ tys → FvTys tys d e → TrX B lps d d e x →
      E[Γ] ⊢ x : A → ∃ w, ConLeche.whnf .verified false env d e = .ok w
  /-- `isDefEqCore` answers on two translations typed at one type. -/
  defeq : ∀ {d : Nat} {a b : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ lps.ℓ d}, BridgePair E B lps Γ tys a b x y A →
      ∃ v, ConLeche.isDefEqCore .verified false env d a b = .ok v

/-- **(ii) Termination on the image of NF-A**, first statement: over every NF-A environment that
the bridge relates, at every level context, the runs answer (`ConLecheTerm`). False
(`not_conLecheTermNFAStatement`); restated as `ConLecheTermNFAClosedStatement`. -/
def ConLecheTermNFAStatement : Prop :=
  ∀ {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (lps : LvCtx) (env : ConLeche.Env),
    NFAEnv E → EnvWF E → EnvCorr E B lps env → ConLecheTerm E B lps env

/-- **(ii) Termination on the image of NF-A at closed levels**, the restatement of
`ConLecheTermNFAStatement` (false at a level context with a parameter,
`not_conLecheTermNFAStatement`: a run of `isDefEqCore` whose level comparison exhausts
con-leche's fuel is an error, a decline, not an answer). -/
def ConLecheTermNFAClosedStatement : Prop :=
  ∀ {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env),
    NFAEnv E → EnvWF E → EnvCorr E B (.ofNames []) env → ConLecheTerm E B (.ofNames []) env

/-! ## The predicate -/

/-- A comparison problem: the depth and the two con-leche terms. -/
abbrev CmpProb : Type := Nat × CExpr × CExpr

/-- The subproblems of a comparison after `whnf` of both sides: for two Π-types the domains and
the bodies opened with the right domain (the premises of `DefEq.forallE`), for two applications
the functions and the arguments (the premises of `DefEq.app`), for two λ-terms the domains, the
opened bodies and their inferred types (the premises of `DefEqLams.inner`). -/
inductive CmpSub (env : ConLeche.Env) : CmpProb → CmpProb → Prop
  | dom {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.forallE ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.forallE ty₂ body₂) →
      CmpSub env (d, ty₁, ty₂) (d, a, b)
  | body {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.forallE ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.forallE ty₂ body₂) →
      CmpSub env (d + 1, body₁.instantiate1 (.fvar d ty₂), body₂.instantiate1 (.fvar d ty₂))
        (d, a, b)
  | appFn {d : Nat} {a b f₁ a₁ f₂ a₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.app f₁ a₁) →
      ConLeche.whnf .verified false env d b = .ok (.app f₂ a₂) →
      CmpSub env (d, f₁, f₂) (d, a, b)
  | appArg {d : Nat} {a b f₁ a₁ f₂ a₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.app f₁ a₁) →
      ConLeche.whnf .verified false env d b = .ok (.app f₂ a₂) →
      CmpSub env (d, a₁, a₂) (d, a, b)
  | lamDom {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.lam ty₂ body₂) →
      CmpSub env (d, ty₁, ty₂) (d, a, b)
  | lamBody {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.lam ty₂ body₂) →
      CmpSub env (d + 1, body₁.instantiate1 (.fvar d ty₂), body₂.instantiate1 (.fvar d ty₂))
        (d, a, b)
  | lamTy {d : Nat} {a b ty₁ body₁ ty₂ body₂ t₁ t₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.lam ty₂ body₂) →
      ConLeche.RulesG.Infer env .full (d + 1) (body₁.instantiate1 (.fvar d ty₂)) t₁ →
      ConLeche.RulesG.Infer env .full (d + 1) (body₂.instantiate1 (.fvar d ty₂)) t₂ →
      CmpSub env (d + 1, t₁, t₂) (d, a, b)
  | etaDom {d : Nat} {a b ty₁ body₁ w tw ty₂ Bc : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok w →
      ConLeche.RulesG.Infer env .io d w tw → ConLeche.RulesG.Red env d tw (.forallE ty₂ Bc) →
      CmpSub env (d, ty₂, ty₁) (d, a, b)
  | etaBody {d : Nat} {a b ty₁ body₁ w : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok w →
      CmpSub env (d + 1, body₁.instantiate1 (.fvar d ty₁), .app w (.fvar d ty₁)) (d, a, b)
  | etaTy {d : Nat} {a b ty₁ body₁ w tw ty₂ Bc t₁ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok w →
      ConLeche.RulesG.Infer env .io d w tw → ConLeche.RulesG.Red env d tw (.forallE ty₂ Bc) →
      ConLeche.RulesG.Infer env .full (d + 1) (body₁.instantiate1 (.fvar d ty₁)) t₁ →
      CmpSub env (d + 1, t₁, Bc.instantiate1 (.fvar d ty₁)) (d, a, b)
  | etaDom' {d : Nat} {a b ty₁ body₁ w tw ty₂ Bc : CExpr} :
      ConLeche.whnf .verified false env d b = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d a = .ok w →
      ConLeche.RulesG.Infer env .io d w tw → ConLeche.RulesG.Red env d tw (.forallE ty₂ Bc) →
      CmpSub env (d, ty₂, ty₁) (d, a, b)
  | etaBody' {d : Nat} {a b ty₁ body₁ w : CExpr} :
      ConLeche.whnf .verified false env d b = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d a = .ok w →
      CmpSub env (d + 1, body₁.instantiate1 (.fvar d ty₁), .app w (.fvar d ty₁)) (d, a, b)
  | etaTy' {d : Nat} {a b ty₁ body₁ w tw ty₂ Bc t₁ : CExpr} :
      ConLeche.whnf .verified false env d b = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d a = .ok w →
      ConLeche.RulesG.Infer env .io d w tw → ConLeche.RulesG.Red env d tw (.forallE ty₂ Bc) →
      ConLeche.RulesG.Infer env .full (d + 1) (body₁.instantiate1 (.fvar d ty₁)) t₁ →
      CmpSub env (d + 1, t₁, Bc.instantiate1 (.fvar d ty₁)) (d, a, b)

/-- A sort or a Π-type (con-leche's term formers). -/
def SortOrPi : CExpr → Prop
  | .sort _ => True
  | .forallE _ _ => True
  | _ => False

/-- A λ-term (con-leche). -/
def IsLam : CExpr → Prop
  | .lam _ _ => True
  | _ => False

/-- A free variable applied to arguments (con-leche). -/
def FvarSpine : CExpr → Prop
  | .fvar _ _ => True
  | .app f _ => FvarSpine f
  | _ => False

/-- A variable applied to arguments (Metalean). -/
def VarHead {ℓ n : Nat} : Expr ζ ℓ n → Prop
  | .var _ => True
  | .app f _ => VarHead f
  | _ => False

/-- The translation of a free variable applied to arguments is a variable applied to arguments. -/
theorem trX_varHead {B : CBinds ζ} {lps : LvCtx} {d : Nat} {e : CExpr} {x : Expr ζ lps.ℓ d}
    (h : TrX B lps d d e x) (hf : FvarSpine e) : VarHead x := by
  induction e generalizing x with
  | fvar i ty => cases h; trivial
  | app f a ihf _ =>
    cases h with
    | app h₁ _ =>
      have hv := ihf h₁ hf
      exact hv
  | bvar _ => exact hf.elim
  | sort _ => exact hf.elim
  | const _ _ => exact hf.elim
  | lam _ _ _ _ => exact hf.elim
  | forallE _ _ _ _ => exact hf.elim
  | letE _ _ _ _ _ _ => exact hf.elim
  | lit _ => exact hf.elim
  | proj _ _ _ _ => exact hf.elim

/-- **Types with η-like conversions of their neutral elements**: propositions (proof
irrelevance), types convertible to a structure (η of structures, unit-like types), and Π-types
whose codomain is one of these (η of functions). Two distinct neutral elements of such a type
can be convertible. -/
inductive EtaType (E : Env ζ) {ℓ : Nat} : ∀ {n : Nat}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Prop
  | prop {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} : E[Γ] ⊢ A : .prop → EtaType E Γ A
  | struct {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} {ι : IndSig}
      {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
      {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
      {is : Fin (ι.nindices s) → Expr ζ ℓ n} :
      E[Γ] ⊢ A ≡ .ind η s ls ps is typ → (E.get η).block.IsStructure s c → EtaType E Γ A
  | pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A B : Expr ζ ℓ n} {C : Expr ζ ℓ (n + 1)} :
      E[Γ] ⊢ A ≡ .forallE B C typ → EtaType E (Γ.snoc B) C → EtaType E Γ A

/-- **A spine comparison of two typed variable-headed terms is a conversion** (closed levels,
the level of `NeEqX`): by recursion on the spine, with the inversion of applications
(`Defeq.app_inv`), uniqueness of types (`Defeq.uniqTy`) and the congruence of application
(`Defeq.appDF`, `Defeq.inst_congr`). A building block of `neConv` and of `uniq`. -/
theorem neEqX_varHead_defeq {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) :
    ∀ {x y : Expr ζ 0 n}, VarHead x → NeEqX E Γ x y → ∀ {T T' : Expr ζ 0 n},
      E[Γ] ⊢ x : T → E[Γ] ⊢ y : T' → E[Γ] ⊢ x ≡ y : T
  | .var _, _, _, h, _, _, hx, _ => by
    cases h
    exact hx
  | .app f a, _, hv, h, _, _, hx, hy => by
    cases h with
    | app hff haa =>
      obtain ⟨t₁, t', hf, ha, hT⟩ := hx.app_inv
      obtain ⟨t₂, t'', hf', _, _⟩ := hy.app_inv
      have ih := neEqX_varHead_defeq hE hΓ (x := f) hv hff hf hf'
      have hA := Defeq.uniqTy hE hΓ haa.left ha
      have ha₂ := hA.conv haa
      obtain ⟨l, hPi⟩ := Defeq.regular hf
      obtain ⟨⟨l₁, ht₁⟩, ⟨l₂, ht'⟩⟩ := hPi.forallE_inv
      have hc := Defeq.inst_congr ht' ha₂
      simp only [Expr.inst] at hc
      exact hT.symm.conv (Defeq.appDF ht₁ ht' ih ha₂ hc)
  | .sort _, _, hv, _, _, _, _, _ => hv.elim
  | .const _ _, _, hv, _, _, _, _, _ => hv.elim
  | .lam _ _, _, hv, _, _, _, _, _ => hv.elim
  | .forallE _ _, _, hv, _, _, _, _, _ => hv.elim
  | .letE _ _ _, _, hv, _, _, _, _, _ => hv.elim
  | .ind _ _ _ _ _, _, hv, _, _, _, _, _ => hv.elim
  | .ctor _ _ _ _ _ _ _, _, hv, _, _, _, _, _ => hv.elim
  | .recr _ _ _ _ _ _ _ _ _, _, hv, _, _, _, _, _ => hv.elim
  | .quot _ _ _ _, _, hv, _, _, _, _, _ => hv.elim
  | .quotMk _ _ _ _ _, _, hv, _, _, _, _, _ => hv.elim
  | .quotLift _ _ _ _ _ _ _ _ _, _, hv, _, _, _, _, _ => hv.elim
  | .quotInd _ _ _ _ _ _ _, _, hv, _, _, _, _, _ => hv.elim

/-- A variable applied to arguments is a weak-head neutral. -/
theorem VarHead.isNeX {E : Env ζ} {ℓ : Nat} : ∀ {n : Nat} {x : Expr ζ ℓ n}, VarHead x → IsNeX E x
  | _, .var v, _ => .var v
  | _, .app f a, h => .app a (VarHead.isNeX (x := f) h)
  | _, .sort _, h => h.elim
  | _, .const _ _, h => h.elim
  | _, .lam _ _, h => h.elim
  | _, .forallE _ _, h => h.elim
  | _, .letE _ _ _, h => h.elim
  | _, .ind _ _ _ _ _, h => h.elim
  | _, .ctor _ _ _ _ _ _ _, h => h.elim
  | _, .recr _ _ _ _ _ _ _ _ _, h => h.elim
  | _, .quot _ _ _ _, h => h.elim
  | _, .quotMk _ _ _ _ _, h => h.elim
  | _, .quotLift _ _ _ _ _ _ _ _ _, h => h.elim
  | _, .quotInd _ _ _ _ _ _ _, h => h.elim

/-- **Related variable-headed terms at a type without η-like conversions, whose weak-head form is
not a Π-type, have comparable spines**: the cases of `TyB2` there compare the spines of
neutrals (`NeRX`, `NeCompat2`, `IndEl.ne`); `prop` and structures are `EtaType`s. -/
theorem neEqX_of_tyB2 {E : Env ζ} (hE : EnvWF E) {K n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {A : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (hT : TyB2 E K Γ A P) (hη : ¬ EtaType E Γ A)
    (hpi : ∀ (B : Expr ζ 0 n) (C : Expr ζ 0 (n + 1)), ¬ E ⊢ A ⤳ₓ* .forallE B C)
    {x y : Expr ζ 0 n} (hx : VarHead x) (hy : VarHead y) (hP : P x y) : NeEqX E Γ x y := by
  have hxn : IsNeX E x := hx.isNeX
  have hyn : IsNeX E y := hy.isNeX
  have fromNeRX : NeRX E Γ x y → NeEqX E Γ x y := fun ⟨e, e', h1, h2, h3⟩ => by
    have he := WhNfX.det (.ne hxn) (.ne h3.isNe.1) .refl h1
    have he' := WhNfX.det (.ne hyn) (.ne h3.isNe.2) .refl h2
    subst he he'
    exact h3
  rw [TyB2_eq] at hT
  cases hT with
  | prop hA _ => exact (hη (.prop hA)).elim
  | ne _ _ _ _ hP' => exact fromNeRX ((hP' x y).mp hP).2
  | univ _ _ _ _ hP' =>
    obtain ⟨w, w', h1, hw, h2, hw', h5⟩ := ((hP' x y).mp hP).2.2
    have e1 := WhNfX.det (.ne hxn) hw .refl h1
    have e2 := WhNfX.det (.ne hyn) hw' .refl h2
    subst e1 e2
    exact h5 (.inl hxn)
  | pi _ _ _ _ hred _ _ _ _ _ _ => exact (hpi _ _ hred).elim
  | ind _ _ _ _ _ _ _ hP' =>
    cases ((hP' x y).mp hP).2 with
    | ctor h1 _ _ _ _ _ =>
      have := WhNfX.det (.ne hxn) (.ctor _ _ _ _ _ _ _) .refl h1
      subst this
      exact hx.elim
    | ne hne => exact fromNeRX hne
  | struct hst _ _ _ hA hred _ _ _ =>
    exact (hη (.struct (TypeEq.ofDefEq (WHRedXS.defeq hE hΓ hred hA)) hst)).elim

/-- **The characterisation of neutral conversion at closed levels, at types whose weak-head form is
not a Π-type**, from the open recursor steps of normalization (`IndRecrValid`, through the
fundamental lemma `fundId2`): the conclusion of `RulesCompleteSteps.neConv` there. -/
theorem neConv_closed {E : Env ζ} (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRecrValid E)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {x y A : Expr ζ 0 n} (hx : VarHead x)
    (hy : VarHead y) (h : E[Γ] ⊢ x ≡ y : A) (hη : ¬ EtaType E Γ A)
    (hpi : ∀ (B : Expr ζ 0 n) (C : Expr ζ 0 (n + 1)), ¬ E ⊢ A ⤳ₓ* .forallE B C) :
    (∃ v, x = .var v ∧ y = .var v) ∨
      ∃ (f₁ a₁ f₂ a₂ T T' : Expr ζ 0 n), x = .app f₁ a₁ ∧ y = .app f₂ a₂ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : T ∧ E[Γ] ⊢ a₁ ≡ a₂ : T' := by
  obtain ⟨K, P, hT, -, hP⟩ := fundId2 hE hN (indRulesValid_of_recr hE hN hR) hΓ h
  have hne := neEqX_of_tyB2 hE hΓ hT hη hpi hx hy hP
  cases hne with
  | var v => exact .inl ⟨v, rfl, rfl⟩
  | @app f _ _ _ _ hff haa =>
    obtain ⟨_, _, hf, _, _⟩ := h.left.app_inv
    obtain ⟨_, _, hf', _, _⟩ := h.right.app_inv
    exact .inr ⟨_, _, _, _, _, _, rfl, rfl, neEqX_varHead_defeq hE hΓ (x := f) hx hff hf hf', haa⟩
  | «opaque» => exact hx.elim
  | recr => exact hx.elim
  | recrP => exact hx.elim
  | recrE => exact hx.elim

/-- **The open steps of the completeness of con-leche's rules for the typed conversion.** With
termination of `whnf` (`ConLecheTerm.whnf`), the injectivity of sorts and Π-types
(`conv_sort_inj`, `conv_forallE_inj`) and their no confusion (`conv_sort_forallE`), these give the
completeness of con-leche's rules for the typed conversion (the proof by induction on the
comparison's subproblems, removed by `Norm4` with termination, `not_conLecheTerm`). Witnesses: `rulesCompleteSteps_witness`, `proofInfer_witness`,
`inferFull_witness`, `inferPi_witness`, `neConv_witness`, `whnfOther_witness` (over `[c : Type]`). -/
structure RulesCompleteSteps (E : Env ζ) (B : CBinds ζ) (lps : LvCtx) (env : ConLeche.Env) :
    Prop where
  /-- **Normalization, as well-foundedness of the comparison's subproblems** on the bridge's
  image: a convertible pair is accessible for `CmpSub`. -/
  acc : ∀ {d : Nat} {a b : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ lps.ℓ d}, BridgePair E B lps Γ tys a b x y A → E[Γ] ⊢ x ≡ y : A →
      Acc (CmpSub env) (d, a, b)
  /-- **Con-leche's level comparison is complete** (con-leche's side) for two levels with one
  translation. False for con-leche at the pinned version at a level context with a parameter
  (`not_levelComplete`: its comparison has fuel), so `RulesCompleteSteps` holds at most at closed
  levels, where this field is a theorem (`levelComplete_closed`). The kernel comparison of
  Lean ≥ 4.38 (lean4#15198, Lean4Lean's complete level equality as a fallback) is complete; the
  premise in the form that excludes only wrong `false` answers is `LevelNoFalseNeg`. -/
  levelComplete : ∀ {u v : ConLeche.Level} {l : Level lps.ℓ}, TrL lps u = some l →
    TrL lps v = some l → ConLeche.Level.isEquiv u v = some true
  /-- **Con-leche infers proofs to be proofs** (con-leche's side): on the translation of a term
  whose type is a proposition, the io-inferred type has an io-inferred type that reduces to a sort
  equivalent to `0` (the premises of `DefEq.proofIrrel`). -/
  proofInfer : ∀ {d : Nat} {a : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {x A : Expr ζ lps.ℓ d}, CtxOK E B lps Γ tys → FvTys tys d a → TrX B lps d d a x →
    E[Γ] ⊢ x : A → E[Γ] ⊢ A : .prop →
      ∃ (ta tta : CExpr) (u : ConLeche.Level), ConLeche.RulesG.Infer env .io d a ta ∧
        ConLeche.RulesG.Infer env .io d ta tta ∧ ConLeche.RulesG.Red env d tta (.sort u) ∧
        ConLeche.Level.isEquiv u .zero = some true
  /-- **Con-leche's inference is complete on the image** (con-leche's side): the full-grade
  inferred type of the translation of a typed term translates to a type convertible with the
  term's type. -/
  inferFull : ∀ {d : Nat} {a : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {x A : Expr ζ lps.ℓ d}, CtxOK E B lps Γ tys → FvTys tys d a → TrX B lps d d a x →
    E[Γ] ⊢ x : A →
      ∃ (t : CExpr) (T : Expr ζ lps.ℓ d), ConLeche.RulesG.Infer env .full d a t ∧
        FvTys tys d t ∧ TrX B lps d d t T ∧ E[Γ] ⊢ T ≡ A typ
  /-- **Con-leche's io-inference at a Π-type** (con-leche's side): an output of `whnf` that is
  not a λ-term, whose translation is typed at a Π-type, is io-neutral, and its io-inferred type
  reduces to a Π-type whose translation is convertible with that Π-type (the premises of
  `DefEq.eta` about the neutral side). -/
  inferPi : ∀ {d : Nat} {b w : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {y A₁ : Expr ζ lps.ℓ d} {B₁ : Expr ζ lps.ℓ (d + 1)},
    ConLeche.whnf .verified false env d b = .ok w → ¬ IsLam w → CtxOK E B lps Γ tys →
    FvTys tys d w → TrX B lps d d w y → E[Γ] ⊢ y : .forallE A₁ B₁ →
      w.ioNeutral = true ∧
      ∃ (tw ty₂ Bc : CExpr) (T₂ : Expr ζ lps.ℓ d) (B₂ : Expr ζ lps.ℓ (d + 1)),
        ConLeche.RulesG.Infer env .io d w tw ∧ ConLeche.RulesG.Red env d tw (.forallE ty₂ Bc) ∧
        FvTys tys d ty₂ ∧ FvTys tys d Bc ∧ TrX B lps d d ty₂ T₂ ∧ TrX B lps d (d + 1) Bc B₂ ∧
        E[Γ] ⊢ .forallE T₂ B₂ ≡ .forallE A₁ B₁ typ
  /-- **The characterisation of neutral conversion** (Metalean's side): two variables applied to
  arguments, convertible at a type without η-like conversions of its neutral elements, are the
  same variable, or applications with convertible functions and convertible arguments. -/
  neConv : ∀ {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n} {x y A : Expr ζ lps.ℓ n}, VarHead x → VarHead y →
    E[Γ] ⊢ x ≡ y : A → ¬ EtaType E Γ A →
      (∃ v, x = .var v ∧ y = .var v) ∨
      ∃ (f₁ a₁ f₂ a₂ T T' : Expr ζ lps.ℓ n), x = .app f₁ a₁ ∧ y = .app f₂ a₂ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : T ∧ E[Γ] ⊢ a₁ ≡ a₂ : T'
  /-- **The other weak-head forms**: two outputs of `whnf` whose translations are convertible at
  one type that is not a proposition, neither of them a λ-term, not both sorts or Π-types, nor
  both free variables applied to arguments at a type without η-like conversions, are related by
  con-leche's rules (applied constants of inductive types, constructors and recursors,
  structures and unit-like types, literals and projections, and mixed forms: the cases where
  Lennon-Bertrand's argument uses the inversions of constructors, `conv_ctor_inj`,
  `conv_ctor_noConf`, and of neutrals, `ConvInversionSteps`). -/
  whnfOther : ∀ {d : Nat} {a b wa wb : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ lps.ℓ d},
    ConLeche.whnf .verified false env d a = .ok wa →
    ConLeche.whnf .verified false env d b = .ok wb →
    BridgePair E B lps Γ tys wa wb x y A → E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop →
    ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb ∧ ¬ EtaType E Γ A) →
    ¬ IsLam wa → ¬ IsLam wb → ConLeche.RulesG.DefEq env d wa wb

/-! ## What follows from normalization -/

/-- **The reduct of a `whnf` run has the normal form of the term**: at closed levels, over an
environment with normal forms (`NormResult`, from the open steps of normalization,
`normNFA_of_etaSteps`), the reduct of a run of `whnf` on the translation of a typed term
translates to a term with the same normal form. -/
theorem whnf_nf_eq {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hEC : EnvCorr E B (.ofNames []) env) (hO : Open E B (.ofNames []) env) (hN : NormResult E)
    {d : Nat} {e w : CExpr} {Γ : Ctx ζ 0 0 d} {tys : Nat → CExpr} {x A : Expr ζ 0 d}
    (hΓ : CtxOK E B (.ofNames []) Γ tys) (hfe : FvTys tys d e) (hx : TrX B (.ofNames []) d d e x)
    (hxA : E[Γ] ⊢ x : A) (hrun : ConLeche.whnf .verified false env d e = .ok w) :
    ∃ x', TrX B (.ofNames []) d d w x' ∧ E[Γ] ⊢ x' : A ∧
      NormResult.nf E Γ A x' = NormResult.nf E Γ A x := by
  obtain ⟨x', hx', -, hxx'⟩ :=
    red_ml hEC hO (ConLeche.RulesG.whnf_bridge hrun) Γ tys hΓ hfe x A hx hxA
  exact ⟨x', hx', hxx'.right, ((hN.defeq_iff hΓ.wf hxA hxx'.right).1 hxx').symm⟩

/-! ## Witnesses -/

/-- A run of `isDefEqCore` on one term twice answers `true` (the syntactic fast path of
`defeqBody`). -/
theorem isDefEqCore_self (env : ConLeche.Env) (d : Nat) (a : CExpr) :
    ConLeche.isDefEqCore .verified false env d a a = .ok true := by
  rw [ConLeche.isDefEqCore_unfold]
  simp [ConLeche.defeqBody]
  rfl

/-- `Prop` twice, in the empty environment and context, typed at `Type`: a pair of the bridge's
image. -/
theorem bridgePair_prop :
    BridgePair (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [])
      (.nil : Ctx .nil (LvCtx.ofNames []).ℓ 0 0) (fun _ => .bvar 0) (.sort .zero) (.sort .zero)
      (.sort .zero) (.sort .zero) (.sort (.succ .zero)) :=
  ⟨ctxOK_nil, (TrX.sort le_rfl rfl : TrX (CBinds.empty .nil) (.ofNames []) 0 0 (.sort .zero)
      (.sort .zero)).fvTys_zero _ 0,
    (TrX.sort le_rfl rfl : TrX (CBinds.empty .nil) (.ofNames []) 0 0 (.sort .zero)
      (.sort .zero)).fvTys_zero _ 0, .sort le_rfl rfl, .sort le_rfl rfl, Defeq.sortDF, Defeq.sortDF⟩

/-- **Witness of `DefeqFalseSteps`**: the hypothesis and the conclusion of `algoComplete` at
`Prop ≡ Prop` over the empty environment (con-leche's rules derive the conversion by reflexivity
and the run answers `true`); and the hypotheses and the conclusion of the completeness of the
rules for the typed conversion there (the pair is in the bridge's image, the translations are `≡`, and the rules derive the
conversion). -/
theorem defeqFalseSteps_witness :
    (ConLeche.RulesG.DefEq ConLeche.Env.empty 0 (.sort .zero) (.sort .zero) ∧
      ConLeche.isDefEqCore .verified false ConLeche.Env.empty 0 (.sort .zero) (.sort .zero) ≠
        .ok false) ∧
    (BridgePair (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [])
        (.nil : Ctx .nil (LvCtx.ofNames []).ℓ 0 0) (fun _ => .bvar 0) (.sort .zero) (.sort .zero)
        (.sort .zero) (.sort .zero) (.sort (.succ .zero)) ∧
      (Env.nil : Env .nil)[(.nil : Ctx .nil 0 0 0)] ⊢ .sort .zero ≡ .sort .zero :
        .sort (.succ .zero) ∧
      ConLeche.RulesG.DefEq ConLeche.Env.empty 0 (.sort .zero) (.sort .zero)) :=
  ⟨⟨.refl, by rw [isDefEqCore_self]; exact fun h => by cases h⟩,
    ⟨bridgePair_prop, Defeq.sortDF, .refl⟩⟩

/-- **Witness of `ConLecheTermNFAClosedStatement`**: its hypotheses at the empty environment (NF-A, well
formed, related to con-leche's empty environment) and the conclusions of the two fields of
`ConLecheTerm` at `Prop` (`whnf` returns `Prop`; `isDefEqCore` answers `true`). -/
theorem conLecheTermNFA_witness :
    (NFAEnv (Env.nil : Env .nil) ∧ EnvWF (Env.nil : Env .nil) ∧
      EnvCorr (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames []) ConLeche.Env.empty) ∧
    (CtxOK (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [])
        (.nil : Ctx .nil (LvCtx.ofNames []).ℓ 0 0) (fun _ => .bvar 0) ∧
      FvTys (fun _ => .bvar 0) 0 (.sort .zero) ∧
      TrX (CBinds.empty .nil) (.ofNames []) 0 0 (.sort .zero) (.sort .zero) ∧
      (Env.nil : Env .nil)[(.nil : Ctx .nil 0 0 0)] ⊢ .sort .zero : .sort (.succ .zero) ∧
      ∃ w, ConLeche.whnf .verified false ConLeche.Env.empty 0 (.sort .zero) = .ok w) ∧
    (BridgePair (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [])
        (.nil : Ctx .nil (LvCtx.ofNames []).ℓ 0 0) (fun _ => .bvar 0) (.sort .zero) (.sort .zero)
        (.sort .zero) (.sort .zero) (.sort (.succ .zero)) ∧
      ∃ v, ConLeche.isDefEqCore .verified false ConLeche.Env.empty 0 (.sort .zero) (.sort .zero) =
        .ok v) :=
  ⟨⟨.nil, .nil, envCorr_empty _⟩,
    ⟨ctxOK_nil, bridgePair_prop.fva, .sort le_rfl rfl, Defeq.sortDF,
      ⟨_, ConLeche.whnf_sort _ _ _⟩⟩,
    ⟨bridgePair_prop, ⟨_, isDefEqCore_self _ _ _⟩⟩⟩

/-- `whnf` is the identity on a λ. -/
theorem whnf_lam_id (env : ConLeche.Env) (d : Nat) (t b : CExpr) :
    ConLeche.whnf .verified false env d (.lam t b) = .ok (.lam t b) := by
  obtain ⟨k, hk⟩ := ConLeche.whnfLoopFuel_succ
  rw [ConLeche.whnf_unfold]
  show ConLeche.whnfLoop (ConLeche.pureFns .verified false env) env d ConLeche.whnfLoopFuel _ = _
  rw [hk]
  show ConLeche.whnfStep (ConLeche.pureFns .verified false env) env d _ (.lam t b) = _
  unfold ConLeche.whnfStep
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  rfl

/-! ### `levelComplete` is false at a level parameter

Con-leche's level comparison has fuel (`ConLeche.Level.defaultFuel`): `leqCore` peels one `max`
per unit along its left spine, and `simplify` keeps a left-nested chain of `max` over one
parameter, so the chain one deeper than the fuel exhausts it (con-leche's fixtures
`tests/e2e/level_fuel_*` decline on it). Its translation is the parameter. -/

/-- `max (… (max p p) …) p`, with `k` nested `max`. -/
def maxChain (p : ConLeche.Name) : Nat → ConLeche.Level
  | 0 => .param p
  | k + 1 => .max (maxChain p k) (.param p)

theorem simplify_maxChain (p : ConLeche.Name) :
    ∀ k, ConLeche.Level.simplify (maxChain p k) = maxChain p k
  | 0 => rfl
  | k + 1 => by
    simp only [maxChain, ConLeche.Level.simplify, simplify_maxChain p k]
    cases k <;> rfl

theorem leqCore_maxChain (p : ConLeche.Name) :
    ∀ fuel k, fuel ≤ k → ConLeche.Level.leqCore fuel (maxChain p k) (.param p) 0 = none
  | 0, _, _ => by simp [ConLeche.Level.leqCore]
  | _ + 1, 0, h => absurd h (by omega)
  | fuel + 1, k + 1, h => by
    have ih := leqCore_maxChain p fuel k (by omega)
    simp [ConLeche.Level.leqCore, ConLeche.Level.rest, maxChain, ih]

theorem maxChain_succ_ne (p : ConLeche.Name) (k : Nat) : maxChain p (k + 1) ≠ .param p := by
  intro h
  cases h

/-- **The comparison of the chain one deeper than the fuel with the parameter is exhausted.** -/
theorem isEquiv_maxChain (p : ConLeche.Name) :
    ConLeche.Level.isEquiv (maxChain p (ConLeche.Level.defaultFuel + 1)) (.param p) = none := by
  have hne := maxChain_succ_ne p ConLeche.Level.defaultFuel
  have hb : (maxChain p (ConLeche.Level.defaultFuel + 1) == .param p) = false :=
    beq_eq_false_iff_ne.mpr hne
  have hl : ConLeche.Level.leq (maxChain p (ConLeche.Level.defaultFuel + 1)) (.param p) = none := by
    simp only [ConLeche.Level.leq, simplify_maxChain]
    exact leqCore_maxChain p _ _ (by omega)
  have hsu : ConLeche.Level.simplify (.param p) = .param p := rfl
  simp [ConLeche.Level.isEquiv, hb, simplify_maxChain, hsu, hne, hl]

theorem finIdxOf_single (p : ConLeche.Name) : [p].finIdxOf? p = some ⟨0, by simp⟩ := by
  rw [List.finIdxOf?_eq_some_iff]
  simp

/-- The translation of the parameter. -/
theorem trL_param (p : ConLeche.Name) :
    TrL (.ofNames [p]) (.param p) = some (.param ⟨0, by simp [LvCtx.ofNames]⟩) := by
  simp only [TrL, LvCtx.ofNames, finIdxOf_single]
  rfl

/-- The translation of the chain is the parameter. -/
theorem trL_maxChain (p : ConLeche.Name) :
    ∀ k, TrL (.ofNames [p]) (maxChain p k) = TrL (.ofNames [p]) (.param p)
  | 0 => rfl
  | k + 1 => by
    have ih := trL_maxChain p k
    have h1 : TrL (.ofNames [p]) (maxChain p (k + 1)) =
        (do pure (.max (← TrL (.ofNames [p]) (maxChain p k))
          (← TrL (.ofNames [p]) (.param p)))) := rfl
    rw [h1, ih, trL_param p]
    exact congrArg some (Level.ext fun ν => by simp)

/-- **`levelComplete` is false at a level parameter** for con-leche at the pinned version: the
chain one deeper than con-leche's fuel and the parameter have one translation, and their
comparison is exhausted (`isEquiv_maxChain`). The failure concerns con-leche's comparison (it has
fuel); the kernel comparison of Lean ≥ 4.38 (lean4#15198) is complete. An exhausted comparison is
a decline, which `LevelNoFalseNeg` does not exclude. -/
theorem not_levelComplete (p : ConLeche.Name) :
    ¬ ∀ {u v : ConLeche.Level} {l : Level (LvCtx.ofNames [p]).ℓ}, TrL (.ofNames [p]) u = some l →
      TrL (.ofNames [p]) v = some l → ConLeche.Level.isEquiv u v = some true := by
  intro h
  have := h ((trL_maxChain p (ConLeche.Level.defaultFuel + 1)).trans (trL_param p)) (trL_param p)
  rw [isEquiv_maxChain] at this
  cases this

/-- **`RulesCompleteSteps` fails at every level context of one parameter** (`not_levelComplete`).
-/
theorem not_rulesCompleteSteps_param {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (p : ConLeche.Name) : ¬ RulesCompleteSteps E B (.ofNames [p]) env :=
  fun h => not_levelComplete p h.levelComplete

/-- A level with a translation in the level context of `ks` has its parameters among `ks`. -/
theorem trL_allParamsDefined {ks : List ConLeche.Name} :
    ∀ {u : ConLeche.Level} {l : Level (LvCtx.ofNames ks).ℓ}, TrL (.ofNames ks) u = some l →
      ConLeche.Level.allParamsDefined ks u = true
  | .zero, _, _ => rfl
  | .succ u, _, h => by
    cases hu : TrL (.ofNames ks) u with
    | none => simp [TrL, hu] at h
    | some _ => simpa [ConLeche.Level.allParamsDefined] using trL_allParamsDefined hu
  | .max a b, _, h => by
    cases ha : TrL (.ofNames ks) a with
    | none => simp [TrL, ha] at h
    | some _ =>
      cases hb : TrL (.ofNames ks) b with
      | none => simp [TrL, ha, hb] at h
      | some _ =>
        simp [ConLeche.Level.allParamsDefined, trL_allParamsDefined ha, trL_allParamsDefined hb]
  | .imax a b, _, h => by
    cases ha : TrL (.ofNames ks) a with
    | none => simp [TrL, ha] at h
    | some _ =>
      cases hb : TrL (.ofNames ks) b with
      | none => simp [TrL, ha, hb] at h
      | some _ =>
        simp [ConLeche.Level.allParamsDefined, trL_allParamsDefined ha, trL_allParamsDefined hb]
  | .param n, _, h => by
    simp only [ConLeche.Level.allParamsDefined]
    by_contra hn
    have hm : n ∉ ks := fun hm => hn (List.contains_iff_mem.mpr hm)
    have h0 : ks.finIdxOf? n = none := List.finIdxOf?_eq_none_iff.mpr hm
    simp [TrL, LvCtx.ofNames, h0] at h

/-! ### `levelComplete` at closed levels

A closed level simplifies to the numeral of its value (`simplify_closed`: `combining` takes the
maximum of two numerals), so two closed levels with one translation have one simplified form,
and `isEquiv` answers on its second test. -/

/-- The numeral `succ^n zero`. -/
def lvNum : Nat → ConLeche.Level
  | 0 => .zero
  | n + 1 => .succ (lvNum n)

/-- The value of a level whose parameters are read as `0`. -/
def lvVal : ConLeche.Level → Nat
  | .zero => 0
  | .succ u => lvVal u + 1
  | .max u v => Nat.max (lvVal u) (lvVal v)
  | .imax u v => Nat.imax (lvVal u) (lvVal v)
  | .param _ => 0

theorem combining_lvNum :
    ∀ a b, ConLeche.Level.combining (lvNum a) (lvNum b) = lvNum (Nat.max a b)
  | 0, b => by simp [lvNum, ConLeche.Level.combining]
  | a + 1, 0 => by simp [lvNum, ConLeche.Level.combining]
  | a + 1, b + 1 => by
    simp [lvNum, ConLeche.Level.combining, combining_lvNum a b, Nat.succ_max_succ]

/-- **A closed level simplifies to the numeral of its value.** -/
theorem simplify_closed : ∀ u : ConLeche.Level, ConLeche.Level.allParamsDefined [] u = true →
    ConLeche.Level.simplify u = lvNum (lvVal u)
  | .zero, _ => rfl
  | .succ u, h => by
    simp [ConLeche.Level.simplify, lvVal, lvNum,
      simplify_closed u (by simpa [ConLeche.Level.allParamsDefined] using h)]
  | .max u v, h => by
    simp only [ConLeche.Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [ConLeche.Level.simplify, simplify_closed u h.1, simplify_closed v h.2,
      combining_lvNum, lvVal]
  | .imax u v, h => by
    simp only [ConLeche.Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [ConLeche.Level.simplify, simplify_closed u h.1, simplify_closed v h.2, lvVal]
    rcases lvVal u with _ | _ | a <;> rcases lvVal v with _ | b <;> simp [lvNum, Nat.imax]
    exact (combining_lvNum (a + 2) (b + 1)).trans (congrArg lvNum (Nat.succ_max_succ (a + 1) b))
  | .param _, h => by simp [ConLeche.Level.allParamsDefined] at h

/-- The translation of a closed level evaluates to its value. -/
theorem trL_closed_eval : ∀ (u : ConLeche.Level) {l : Level (LvCtx.ofNames []).ℓ},
    TrL (.ofNames []) u = some l → ∀ ν, Level.eval ν l = lvVal u
  | .zero, _, h, _ => by
    simp only [TrL, Option.some.injEq] at h
    subst h
    rfl
  | .succ u, _, h, ν => by
    cases hu : TrL (.ofNames []) u with
    | none => simp [TrL, hu] at h
    | some _ =>
      simp only [TrL, hu, Option.map_some, Option.some.injEq] at h
      subst h
      simp [trL_closed_eval u hu ν, lvVal]
  | .max a b, _, h, ν => by
    cases ha : TrL (.ofNames []) a with
    | none => simp [TrL, ha] at h
    | some _ =>
      cases hb : TrL (.ofNames []) b with
      | none => simp [TrL, ha, hb] at h
      | some _ =>
        simp [TrL, ha, hb] at h
        subst h
        simp [trL_closed_eval a ha ν, trL_closed_eval b hb ν, lvVal]
  | .imax a b, _, h, ν => by
    cases ha : TrL (.ofNames []) a with
    | none => simp [TrL, ha] at h
    | some _ =>
      cases hb : TrL (.ofNames []) b with
      | none => simp [TrL, ha, hb] at h
      | some _ =>
        simp [TrL, ha, hb] at h
        subst h
        simp [trL_closed_eval a ha ν, trL_closed_eval b hb ν, lvVal]
  | .param _, _, h, _ => by simp [TrL, LvCtx.ofNames] at h

/-- **`levelComplete` holds at closed levels** (the level context of no names). -/
theorem levelComplete_closed {u v : ConLeche.Level} {l : Level (LvCtx.ofNames []).ℓ}
    (hu : TrL (.ofNames []) u = some l) (hv : TrL (.ofNames []) v = some l) :
    ConLeche.Level.isEquiv u v = some true := by
  have e : lvVal u = lvVal v := by
    rw [← trL_closed_eval u hu (fun _ => 0), trL_closed_eval v hv (fun _ => 0)]
  have hs : ConLeche.Level.simplify u = ConLeche.Level.simplify v := by
    rw [simplify_closed u (trL_allParamsDefined hu), simplify_closed v (trL_allParamsDefined hv),
      e]
  simp [ConLeche.Level.isEquiv, hs]

/-- **Witness of `RulesCompleteSteps`**, fields `acc` and `levelComplete`: their hypotheses and
conclusions at `Prop ≡ Prop` over the empty environment (its weak-head form is a sort, without
subproblems) and at the level `0`. The other fields: `proofInfer_witness`, `inferFull_witness`,
`neConv_witness`, `whnfOther_witness`. -/
theorem rulesCompleteSteps_witness :
    (BridgePair (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [])
        (.nil : Ctx .nil (LvCtx.ofNames []).ℓ 0 0) (fun _ => .bvar 0) (.sort .zero) (.sort .zero)
        (.sort .zero) (.sort .zero) (.sort (.succ .zero)) ∧
      (Env.nil : Env .nil)[(.nil : Ctx .nil 0 0 0)] ⊢ .sort .zero ≡ .sort .zero :
        .sort (.succ .zero) ∧
      Acc (CmpSub ConLeche.Env.empty) (0, .sort .zero, .sort .zero)) ∧
    (TrL (.ofNames []) .zero = some (.zero : Level 0) ∧
      ConLeche.Level.isEquiv .zero .zero = some true) := by
  refine ⟨⟨bridgePair_prop, Defeq.sortDF, Acc.intro _ fun q h => ?_⟩, ⟨rfl, rfl⟩⟩
  cases h with
  | dom h1 _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | body h1 _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | appFn h1 _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | appArg h1 _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | lamDom h1 _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | lamBody h1 _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | lamTy h1 _ _ _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | etaDom h1 _ _ _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | etaBody h1 _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | etaTy h1 _ _ _ _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | etaDom' h1 _ _ _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | etaBody' h1 _ => rw [ConLeche.whnf_sort] at h1; cases h1
  | etaTy' h1 _ _ _ _ => rw [ConLeche.whnf_sort] at h1; cases h1

/-- **Witness of `RulesCompleteSteps.inferFull`**: its hypotheses and conclusion at `Prop` over
the empty environment (con-leche infers `Type`). -/
theorem inferFull_witness :
    CtxOK (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [])
        (.nil : Ctx .nil (LvCtx.ofNames []).ℓ 0 0) (fun _ => .bvar 0) ∧
      FvTys (fun _ => .bvar 0) 0 (.sort .zero) ∧
      TrX (CBinds.empty .nil) (.ofNames []) 0 0 (.sort .zero) (.sort .zero) ∧
      (Env.nil : Env .nil)[(.nil : Ctx .nil 0 0 0)] ⊢ .sort .zero : .sort (.succ .zero) ∧
      ConLeche.RulesG.Infer ConLeche.Env.empty .full 0 (.sort .zero) (.sort (.succ .zero)) ∧
      FvTys (fun _ => .bvar 0) 0 (.sort (.succ .zero)) ∧
      TrX (CBinds.empty .nil) (.ofNames []) 0 0 (.sort (.succ .zero)) (.sort (.succ .zero)) ∧
      (Env.nil : Env .nil)[(.nil : Ctx .nil 0 0 0)] ⊢ .sort (.succ .zero) ≡ .sort (.succ .zero) typ :=
  ⟨ctxOK_nil, trivial, .sort le_rfl rfl, Defeq.sortDF, .sort, trivial, .sort le_rfl rfl,
    TypeEq.ofDefEq Defeq.sortDF⟩

/-- A variable of type `Prop`. -/
theorem varProp_typed :
    (Env.nil : Env .nil)[(Ctx.nil.snoc (.sort .zero) : Ctx .nil 0 0 1)] ⊢ .var 0 : .sort .zero := by
  have hΓ1 : (Env.nil : Env .nil)[(Ctx.nil.snoc (.sort .zero) : Ctx .nil 0 0 1)] ⊢ ok :=
    .snoc .nil ⟨_, Defeq.sortDF⟩
  have hv := hΓ1.var (Fin.last 0)
  rw [Ctx.get_last] at hv
  simpa [Expr.wk, Expr.wkFrom_eq_subst, Expr.subst] using hv

/-- **Witness of `RulesCompleteSteps.neConv`**: its hypotheses and conclusion at a variable `p` of
type `Prop`, compared with itself (`Prop` is not a proposition, not a structure, not a Π-type). -/
theorem neConv_witness :
    VarHead (.var 0 : Expr .nil 0 1) ∧
      (Env.nil : Env .nil)[(Ctx.nil.snoc (.sort .zero) : Ctx .nil 0 0 1)] ⊢ .var 0 ≡ .var 0 :
        .sort .zero ∧
      ¬ EtaType (Env.nil : Env .nil) (Ctx.nil.snoc (.sort .zero) : Ctx .nil 0 0 1) (.sort .zero) ∧
      ∃ v : Fin 1, (.var 0 : Expr .nil 0 1) = .var v ∧ (.var 0 : Expr .nil 0 1) = .var v := by
  have hΓ1 : (Env.nil : Env .nil)[(Ctx.nil.snoc (.sort .zero) : Ctx .nil 0 0 1)] ⊢ ok :=
    .snoc .nil ⟨_, Defeq.sortDF⟩
  refine ⟨trivial, varProp_typed, fun h => ?_, ⟨0, rfl, rfl⟩⟩
  cases h with
  | prop h =>
    have h1 := conv_sort_inj .nil hΓ1 (Defeq.sort_inv h)
    exact Level.succ_ne_zero _ h1.symm
  | @struct _ _ _ _ η _ _ _ _ _ _ _ => cases η
  | pi h _ => exact conv_sort_forallE .nil hΓ1 h

/-- **Witness of `RulesCompleteSteps.proofInfer`**: its hypotheses and conclusion at a proof
`h : P` in the context `P : Prop, h : P` over the empty environment (con-leche infers `P`, then
`Prop`). -/
theorem proofInfer_witness :
    let tys : Nat → CExpr := extendTys (extendTys (fun _ => .bvar 0) 0 (.sort .zero)) 1
      (.fvar 0 (.sort .zero))
    let Γ2 : Ctx .nil (LvCtx.ofNames []).ℓ 0 2 := (Ctx.nil.snoc (.sort .zero)).snoc (.var 0)
    CtxOK (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames []) Γ2 tys ∧
      FvTys tys 2 (.fvar 1 (.fvar 0 (.sort .zero))) ∧
      TrX (CBinds.empty .nil) (.ofNames []) 2 2 (.fvar 1 (.fvar 0 (.sort .zero))) (.var 1) ∧
      (Env.nil : Env .nil)[Γ2] ⊢ .var 1 : .var 0 ∧ (Env.nil : Env .nil)[Γ2] ⊢ .var 0 : .prop ∧
      ∃ (ta tta : CExpr) (u : ConLeche.Level),
        ConLeche.RulesG.Infer ConLeche.Env.empty .io 2 (.fvar 1 (.fvar 0 (.sort .zero))) ta ∧
        ConLeche.RulesG.Infer ConLeche.Env.empty .io 2 ta tta ∧
        ConLeche.RulesG.Red ConLeche.Env.empty 2 tta (.sort u) ∧
        ConLeche.Level.isEquiv u .zero = some true := by
  intro tys Γ2
  have hΓ1 : (Env.nil : Env .nil)[(Ctx.nil.snoc (.sort .zero) : Ctx .nil 0 0 1)] ⊢ ok :=
    .snoc .nil ⟨_, Defeq.sortDF⟩
  have hΓ2 : (Env.nil : Env .nil)[Γ2] ⊢ ok := .snoc hΓ1 ⟨_, varProp_typed⟩
  have hc1 : CtxOK (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [])
      (Ctx.nil.snoc (.sort .zero) : Ctx .nil (LvCtx.ofNames []).ℓ 0 1)
      (extendTys (fun _ => .bvar 0) 0 (.sort .zero)) :=
    ctxOK_nil.snoc (.sort le_rfl rfl) trivial ⟨_, Defeq.sortDF⟩
  have hc2 : CtxOK (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames []) Γ2 tys :=
    hc1.snoc (.fvar (by omega) le_rfl) ⟨by omega, rfl⟩ ⟨_, varProp_typed⟩
  have hv1 : (Env.nil : Env .nil)[Γ2] ⊢ .var 1 : .var 0 := by
    have hv := hΓ2.var (Fin.last 1)
    have e : Γ2.get (Fin.last 1) = .var 0 := rfl
    rw [e] at hv
    exact hv
  have hv0 : (Env.nil : Env .nil)[Γ2] ⊢ .var 0 : .prop := by
    have hv := hΓ2.var (0 : Fin 2)
    have e : Γ2.get (0 : Fin 2) = .prop := rfl
    rw [e] at hv
    exact hv
  exact ⟨hc2, ⟨by omega, rfl⟩, .fvar (by omega) le_rfl, hv1, hv0, .fvar 0 (.sort .zero), .sort .zero,
    .zero, .fvar (by omega), .fvar (by omega), .refl, rfl⟩

/-- `whnf` is the identity on a free variable. -/
theorem whnf_fvar_id (env : ConLeche.Env) (d i : Nat) (ty : CExpr) :
    ConLeche.whnf .verified false env d (.fvar i ty) = .ok (.fvar i ty) := by
  obtain ⟨k, hk⟩ := ConLeche.whnfLoopFuel_succ
  rw [ConLeche.whnf_unfold]
  show ConLeche.whnfLoop (ConLeche.pureFns .verified false env) env d ConLeche.whnfLoopFuel _ = _
  rw [hk]
  show ConLeche.whnfStep (ConLeche.pureFns .verified false env) env d _ (.fvar i ty) = _
  unfold ConLeche.whnfStep
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  rfl

/-- `Prop → Prop` in con-leche. -/
abbrev propToPropC : CExpr := .forallE (.sort .zero) (.sort .zero)

/-- `Prop → Prop` in Metalean. -/
abbrev propToPropM {n : Nat} : Expr .nil 0 n := .forallE (.sort .zero) (.sort .zero)

/-- `λ x. f x`, `f : Prop → Prop` the free variable `0`, in con-leche. -/
abbrev etaLamC : CExpr := .lam (.sort .zero) (.app (.fvar 0 propToPropC) (.bvar 0))

theorem propToPropM_typed {n : Nat} {Γ : Ctx .nil 0 0 n} :
    (Env.nil : Env .nil)[Γ] ⊢ propToPropM : .sort (.imax (.succ .zero) (.succ .zero)) :=
  .forallEDF Defeq.sortDF Defeq.sortDF Defeq.sortDF

/-- `Prop → Prop` is not a proposition. -/
theorem propToPropM_not_prop {n : Nat} {Γ : Ctx .nil 0 0 n} (hΓ : (Env.nil : Env .nil)[Γ] ⊢ ok) :
    ¬ (Env.nil : Env .nil)[Γ] ⊢ propToPropM : .prop := by
  intro h
  obtain ⟨l₁, l₂, h1, h2, h3⟩ := h.forallE_ty_inv
  have hΓ1 : (Env.nil : Env .nil)[Γ.snoc (.sort .zero)] ⊢ ok := hΓ.snoc ⟨_, Defeq.sortDF⟩
  have e1 := conv_sort_inj .nil hΓ (Defeq.sort_inv h1)
  have e2 := conv_sort_inj .nil hΓ1 (Defeq.sort_inv h2)
  have e3 := conv_sort_inj .nil hΓ h3
  subst e1 e2
  have := congrArg (fun l : Level 0 => l.eval ![]) e3
  simp at this

/-- **An instance of the η case of the completeness of the rules for the typed conversion**: `λ x. f x` and `f` in the context
`f : Prop → Prop` (a λ-term and a free variable, convertible by η) are outputs of `whnf` in the
bridge's image, and con-leche's rules relate them by `DefEq.eta`. -/
theorem eta_witness :
    let tys : Nat → CExpr := extendTys (fun _ => .bvar 0) 0 propToPropC
    let Γ1 : Ctx .nil (LvCtx.ofNames []).ℓ 0 1 := Ctx.nil.snoc propToPropM
    ConLeche.whnf .verified false ConLeche.Env.empty 1 etaLamC = .ok etaLamC ∧
      ConLeche.whnf .verified false ConLeche.Env.empty 1 (.fvar 0 propToPropC) =
        .ok (.fvar 0 propToPropC) ∧
      BridgePair (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames []) Γ1 tys etaLamC
        (.fvar 0 propToPropC) (.lam (.sort .zero) (.app (.var 0) (.var 1))) (.var 0) propToPropM ∧
      (Env.nil : Env .nil)[Γ1] ⊢ .lam (.sort .zero) (.app (.var 0) (.var 1)) ≡ .var 0 :
        propToPropM ∧
      ¬ (Env.nil : Env .nil)[Γ1] ⊢ propToPropM : .prop ∧
      ¬ (SortOrPi etaLamC ∧ SortOrPi (.fvar 0 propToPropC)) ∧
      ¬ (FvarSpine etaLamC ∧ FvarSpine (.fvar 0 propToPropC) ∧
        ¬ EtaType (Env.nil : Env .nil) Γ1 propToPropM) ∧
      ¬ (IsLam etaLamC ∧ IsLam (.fvar 0 propToPropC)) ∧
      ConLeche.RulesG.DefEq ConLeche.Env.empty 1 etaLamC (.fvar 0 propToPropC) := by
  intro tys Γ1
  have hΓ1 : (Env.nil : Env .nil)[Γ1] ⊢ ok := .snoc .nil ⟨_, propToPropM_typed⟩
  have hf : (Env.nil : Env .nil)[Γ1] ⊢ .var 0 : propToPropM := by
    have hv := hΓ1.var (0 : Fin 1)
    have e : Γ1.get (0 : Fin 1) = propToPropM := rfl
    rw [e] at hv
    exact hv
  have hΓ2 : (Env.nil : Env .nil)[Γ1.snoc (.sort .zero)] ⊢ ok := hΓ1.snoc ⟨_, Defeq.sortDF⟩
  have hfw := hf.wk (.sort .zero)
  have hη : (Env.nil : Env .nil)[Γ1] ⊢ .lam (.sort .zero) (.app (.var 0) (.var 1)) ≡ .var 0 :
      propToPropM :=
    Defeq.eta (l₁ := .succ .zero) (l₂ := .succ .zero) Defeq.sortDF Defeq.sortDF Defeq.sortDF hfw hf
  have hc : CtxOK (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames []) Γ1 tys :=
    ctxOK_nil.snoc (.forallE (.sort le_rfl rfl) (.sort (by omega) rfl)) ⟨trivial, trivial⟩
      ⟨_, propToPropM_typed⟩
  have htra : TrX (CBinds.empty .nil) (.ofNames []) 1 1 etaLamC
      (.lam (.sort .zero) (.app (.var 0) (.var 1))) :=
    .lam (.sort le_rfl rfl) (.app (.fvar (by omega) (by omega)) (.bvar (by omega)))
  have htrb : TrX (CBinds.empty .nil) (.ofNames []) 1 1 (.fvar 0 propToPropC) (.var 0) :=
    .fvar (by omega) le_rfl
  refine ⟨whnf_lam_id _ _ _ _, whnf_fvar_id _ _ _ _,
    ⟨hc, ⟨trivial, ⟨⟨by omega, rfl⟩, trivial⟩⟩, ⟨by omega, rfl⟩, htra, htrb, hη.left, hf⟩, hη,
    propToPropM_not_prop hΓ1, fun h => h.1, fun h => h.1, fun h => h.2, ?_⟩
  exact .eta (ty₂ := .sort .zero) (B := .sort .zero) rfl (.fvar (by omega)) .refl .refl .refl
    (.app (.fvar (by omega)) .refl (fun _ => .fvar (by omega)) (fun _ => .refl)) .refl

/-- **Witness of `RulesCompleteSteps.inferPi`**: its hypotheses and conclusion at the free
variable `f : Prop → Prop` (io-neutral; con-leche infers its stored type `Prop → Prop`). -/
theorem inferPi_witness :
    let tys : Nat → CExpr := extendTys (fun _ => .bvar 0) 0 propToPropC
    let Γ1 : Ctx .nil (LvCtx.ofNames []).ℓ 0 1 := Ctx.nil.snoc propToPropM
    ConLeche.whnf .verified false ConLeche.Env.empty 1 (.fvar 0 propToPropC) =
        .ok (.fvar 0 propToPropC) ∧ ¬ IsLam (.fvar 0 propToPropC) ∧
      CtxOK (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames []) Γ1 tys ∧
      FvTys tys 1 (.fvar 0 propToPropC) ∧
      TrX (CBinds.empty .nil) (.ofNames []) 1 1 (.fvar 0 propToPropC) (.var 0) ∧
      (Env.nil : Env .nil)[Γ1] ⊢ .var 0 : propToPropM ∧
      (ConLeche.Expr.fvar 0 propToPropC).ioNeutral = true ∧
      ConLeche.RulesG.Infer ConLeche.Env.empty .io 1 (.fvar 0 propToPropC) propToPropC ∧
      ConLeche.RulesG.Red ConLeche.Env.empty 1 propToPropC (.forallE (.sort .zero) (.sort .zero)) ∧
      TrX (CBinds.empty .nil) (.ofNames []) 1 1 (.sort .zero) (.sort .zero) ∧
      TrX (CBinds.empty .nil) (.ofNames []) 1 2 (.sort .zero) (.sort .zero) ∧
      (Env.nil : Env .nil)[Γ1] ⊢ propToPropM ≡ propToPropM typ := by
  intro tys Γ1
  have hΓ1 : (Env.nil : Env .nil)[Γ1] ⊢ ok := .snoc .nil ⟨_, propToPropM_typed⟩
  have hf : (Env.nil : Env .nil)[Γ1] ⊢ .var 0 : propToPropM := by
    have hv := hΓ1.var (0 : Fin 1)
    have e : Γ1.get (0 : Fin 1) = propToPropM := rfl
    rw [e] at hv
    exact hv
  exact ⟨whnf_fvar_id _ _ _ _, fun h => h,
    ctxOK_nil.snoc (.forallE (.sort le_rfl rfl) (.sort (by omega) rfl)) ⟨trivial, trivial⟩
      ⟨_, propToPropM_typed⟩,
    ⟨by omega, rfl⟩, .fvar (by omega) le_rfl, hf, rfl, .fvar (by omega), .refl,
    .sort le_rfl rfl, .sort (by omega) rfl, TypeEq.ofDefEq propToPropM_typed⟩

/-- The axiom `c : Type` (con-leche's declaration, at the anonymous name). -/
def cvAx : ConLeche.ConstantVal := ⟨.anonymous, [], .sort (.succ .zero)⟩

/-- Con-leche's environment `[c : Type]`. -/
def envAx : ConLeche.Env := ⟨.axiomInfo cvAx :: ConLeche.Env.empty.consts, ConLeche.Env.empty.tables⟩

/-- The bindings of `[c : Type]`. -/
abbrev bindsAx : CBinds ((Sigs.nil).snoc (.const .axiom 0)) :=
  extendBindsK (CBinds.empty .nil) cvAx.name .axiom 0

/-- Metalean's environment `[c : Type]`. -/
abbrev axEnv : Env ((Sigs.nil).snoc (.const .axiom 0)) :=
  (Env.nil : Env .nil).snoc (.axiom (.sort (.succ .zero)))

theorem envCorr_ax (lps : LvCtx) : EnvCorr axEnv bindsAx lps envAx :=
  envCorr_axiom (E := (Env.nil : Env .nil)) (B := CBinds.empty .nil) (env := ConLeche.Env.empty)
    (fun lps => envCorr_empty lps) (cv := cvAx) rfl (L₀ := .ofNames []) (LvCtx.ofNames_reads [])
    (t := .sort (.succ .zero)) (t' := .sort (.succ .zero)) (u := .succ (.succ .zero))
    (.sort le_rfl rfl) Defeq.sortDF lps

/-- `whnf` is the identity on the axiom `c`. -/
theorem whnf_constAx (d : Nat) :
    ConLeche.whnf .verified false envAx d (.const cvAx.name List.nil) = .ok (.const cvAx.name List.nil) := by
  obtain ⟨k, hk⟩ := ConLeche.whnfLoopFuel_succ
  rw [ConLeche.whnf_unfold]
  show ConLeche.whnfLoop (ConLeche.pureFns .verified false envAx) envAx d ConLeche.whnfLoopFuel _ = _
  rw [hk]
  show ConLeche.whnfStep (ConLeche.pureFns .verified false envAx) envAx d _
    (.const cvAx.name List.nil) = _
  unfold ConLeche.whnfStep
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  rfl

/-- **Witness of `RulesCompleteSteps.whnfOther`**: its hypotheses and conclusion at the axiom
`c : Type` compared with itself over `[c : Type]` (an applied constant, neither a sort, a Π-type,
a λ-term nor a free variable; its type `Type` is not a proposition). -/
theorem whnfOther_witness :
    EnvCorr axEnv bindsAx (.ofNames []) envAx ∧
    ConLeche.whnf .verified false envAx 0 (.const cvAx.name List.nil) =
      .ok (.const cvAx.name List.nil) ∧
    ∃ x : Expr ((Sigs.nil).snoc (.const .axiom 0)) (LvCtx.ofNames []).ℓ 0,
      BridgePair axEnv bindsAx (.ofNames []) (.nil : Ctx _ (LvCtx.ofNames []).ℓ 0 0)
        (fun _ => .bvar 0) (.const cvAx.name List.nil) (.const cvAx.name List.nil) x x
        (.sort (.succ .zero)) ∧
      axEnv[(.nil : Ctx _ 0 0 0)] ⊢ x ≡ x : .sort (.succ .zero) ∧
      ¬ axEnv[(.nil : Ctx _ 0 0 0)] ⊢ (.sort (.succ .zero) : Expr _ 0 0) : .prop ∧
      ¬ (SortOrPi (.const cvAx.name List.nil) ∧ SortOrPi (.const cvAx.name List.nil)) ∧
      ¬ (FvarSpine (.const cvAx.name List.nil) ∧ FvarSpine (.const cvAx.name List.nil) ∧
        ¬ EtaType axEnv (.nil : Ctx _ 0 0 0) (.sort (.succ .zero))) ∧
      ¬ IsLam (.const cvAx.name List.nil) ∧ ¬ IsLam (.const cvAx.name List.nil) ∧
      ConLeche.RulesG.DefEq envAx 0 (.const cvAx.name List.nil) (.const cvAx.name List.nil) := by
  have hE : EnvWF axEnv := .snoc .nil (.axiom ⟨_, Defeq.sortDF⟩)
  have htr : TrX bindsAx (.ofNames []) 0 0 (.const cvAx.name List.nil) _ := .const le_rfl rfl rfl
  have hty : ∀ ls : Fin 0 → Level 0, axEnv[(.nil : Ctx _ 0 0 0)] ⊢
      (Expr.const Head.here ls : Expr _ 0 0).wkClosed : .sort (.succ .zero) :=
    fun _ => Defeq.constDF (Defeq.sortDF (l := .succ .zero))
  refine ⟨envCorr_ax _, whnf_constAx 0, _, ⟨ctxOK_nil, trivial, trivial, htr, htr, hty _, hty _⟩,
    hty _, fun h => ?_, fun h => h.1, fun h => h.1, fun h => h, fun h => h, .refl⟩
  have h1 := conv_sort_inj hE .nil (Defeq.sort_inv h)
  exact Level.succ_ne_zero _ h1.symm

section NatWitness
open CaseTrees.Indexed.NatBlock

/-- `Nat` is not a structure (two constructors). -/
theorem natEnv_not_structure (s : Fin 1) (c : Fin 2) :
    ¬ (natEnv.get (Head.here : Head (Sigs.nil.snoc (.inductive natSig)) (.inductive natSig))).block.IsStructure
      s c := by
  rw [natEnv_block]
  intro h
  exact absurd (congrArg Fin.val ((h.ctor_unique 0).trans (h.ctor_unique 1).symm)) (by simp)

/-- **Witness of `ConvInversionSteps`** over `[Nat]`: the hypotheses and the conclusion of
`varNeutral` at `n ≡ n : Nat` in the context `n : Nat`. -/
theorem convInversionSteps_witness :
    let ηN : Head (Sigs.nil.snoc (.inductive natSig)) (.inductive natSig) := .here
    natEnv[(Ctx.nil.snoc (natT ηN) : Ctx _ 0 0 1)] ⊢ ok ∧
      ((natEnv.get ηN).block.level{(Fin.elim0 : Fin 0 → Level 0)}).eval ![] ≠ 0 ∧
      (∀ s c, ¬ (natEnv.get ηN).block.IsStructure s c) ∧
      natEnv[(Ctx.nil.snoc (natT ηN) : Ctx _ 0 0 1)] ⊢ .var 0 ≡ .var 0 : natT ηN ∧
      (0 : Fin 1) = 0 := by
  intro ηN
  have hΓ1 : natEnv[(Ctx.nil.snoc (natT ηN) : Ctx _ 0 0 1)] ⊢ ok :=
    .snoc .nil ⟨_, natT_typed natEnv_block⟩
  refine ⟨hΓ1, ?_, natEnv_not_structure, ?_, rfl⟩
  · rw [natEnv_block]; exact level_one_eval rfl _
  · have h := hΓ1.var (Fin.last 0)
    rw [Ctx.get_last, Expr.wk, Expr.wkFrom_eq_subst, natT_subst] at h
    exact h

/-- **`ConvInversionSteps` over `[Nat]`**, without open steps: `Nat` is a `RecSort` block of
level `1` (`indRecrValid_of_recSort`, `convInversionSteps_of_recr`). -/
theorem convInversionSteps_natEnv : ConvInversionSteps natEnv := by
  have hN : NFASigs (Sigs.nil.snoc (.inductive natSig)) := nfAEnv_nat.sigs
  refine convInversionSteps_of_recr (.snoc .nil (.inductive natBlock_wf0)) hN
    (indRecrValid_of_recSort (fun η => ?_) (fun η ls => ?_))
  · cases η with
    | here => exact ⟨fun _ => rfl, hN.arity0 .here, natEnv_not_structure⟩
    | there η => cases η
  · cases η with
    | here => exact natBlock_level_ne natEnv_block ls
    | there η => cases η

end NatWitness

end NaturalModel.Norm
