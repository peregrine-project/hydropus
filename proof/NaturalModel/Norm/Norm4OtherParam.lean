import NaturalModel.Norm.Norm4WitnessParam

/-!
# The field `otherConv` of `NeqSteps` fails at a level parameter

Over `[c.{u} : Type]` at the level context `[u]`, `c.{u}` and `c.{M}` (`M` a `max` chain over
`u` one deeper than con-leche's level fuel) have one translation, so they are convertible, but
con-leche's rules do not relate them: an axiom does not reduce (`red_constU_eq`), and the only rule
relating two applications of one constant with different level lists is `DefEq.const`, whose
level comparison is exhausted (`defEq_constInv`). So the field `otherConv` of
`NeqSteps` fails there (`not_neqSteps_param`), and so does the corresponding step of completeness
for con-leche's rules.
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-- The name `c`. -/
def nameC : ConLeche.Name := .str .anonymous "c"

/-- The axiom `c.{u} : Type` (con-leche). -/
def cvU : ConLeche.ConstantVal := ⟨nameC, [lpU], .sort (.succ .zero)⟩

/-- Con-leche's environment `[c.{u} : Type]`. -/
def envU : ConLeche.Env := ⟨[.axiomInfo cvU], []⟩

theorem find_envU (n : ConLeche.Name) :
    envU.find? n = if nameC = n then some (.axiomInfo cvU) else none := by
  by_cases h : nameC = n
  · subst h
    rfl
  · have h' : (nameC == n) = false := beq_eq_false_iff_ne.mpr h
    simp [envU, ConLeche.Env.find?, ConLeche.ConstantInfo.name,
      ConLeche.ConstantInfo.toConstantVal, cvU, h, h']

/-- An axiom of `[c.{u}]` does not reduce. -/
theorem red_constU_eq {d : Nat} {e e' : CExpr} (h : ConLeche.RulesG.Red envU d e e') :
    ∀ {us : List ConLeche.Level}, e = .const nameC us → e' = .const nameC us := by
  refine ConLeche.RulesG.Red.rec
    (motive_1 := fun _ e e' _ => ∀ {us : List ConLeche.Level}, e = .const nameC us →
      e' = .const nameC us)
    (motive_2 := fun _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ => True) (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True) (motive_7 := fun _ _ _ _ _ => True)
    (motive_8 := fun _ _ _ _ _ => True) (motive_9 := fun _ _ _ _ => True)
    (motive_10 := fun _ _ _ _ _ => True) (motive_11 := fun _ _ _ _ _ => True)
    (motive_12 := fun _ _ _ => True) (motive_13 := fun _ _ _ => True)
    (motive_14 := fun _ _ _ _ => True) (motive_15 := fun _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals
    intros
    first
    | trivial
    | (subst_vars; simp_all [ConLeche.unfoldDefinition, ConLeche.Expr.getAppFn, find_envU])

theorem isEquiv_symm_true {l r : ConLeche.Level} (h : ConLeche.Level.isEquiv l r = some true) :
    ConLeche.Level.isEquiv r l = some true := by
  unfold ConLeche.Level.isEquiv at h ⊢
  by_cases h1 : l = r
  · subst h1
    simp
  have h1' : (l == r) = false := beq_eq_false_iff_ne.mpr h1
  have h2' : (r == l) = false := beq_eq_false_iff_ne.mpr (Ne.symm h1)
  by_cases h3 : ConLeche.Level.simplify l = ConLeche.Level.simplify r
  · simp [h2', h3]
  have h3' : ConLeche.Level.simplify r ≠ ConLeche.Level.simplify l := Ne.symm h3
  simp only [h1', h2', h3, h3', Bool.false_eq_true, ite_false] at h ⊢
  cases hlr : ConLeche.Level.leq l r with
  | none => simp [hlr] at h
  | some b =>
    cases hrl : ConLeche.Level.leq r l with
    | none => cases b <;> simp_all
    | some c => cases b <;> cases c <;> simp_all

theorem isEquivList_symm_true : ∀ {us us' : List ConLeche.Level},
    ConLeche.Level.isEquivList us us' = some true → ConLeche.Level.isEquivList us' us = some true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ConLeche.Level.isEquivList] at h
  | _ :: _, [], h => by simp [ConLeche.Level.isEquivList] at h
  | l :: ls, r :: rs, h => by
    simp only [ConLeche.Level.isEquivList] at h ⊢
    cases he : ConLeche.Level.isEquiv l r with
    | none => simp [he] at h
    | some b =>
      cases b with
      | false => simp [he] at h
      | true =>
        simp only [he] at h
        simp [isEquiv_symm_true he, isEquivList_symm_true (by simpa using h)]

theorem isEquivList_refl : ∀ (us : List ConLeche.Level), ConLeche.Level.isEquivList us us = some true
  | [] => rfl
  | u :: us => by
    have h : ConLeche.Level.isEquiv u u = some true := by simp [ConLeche.Level.isEquiv]
    simp [ConLeche.Level.isEquivList, h, isEquivList_refl us]

/-- Con-leche infers `Type` for `c.{us}`. -/
theorem infer_constU {g : ConLeche.Rules.Grade} {d : Nat} {us : List ConLeche.Level} {t : CExpr}
    (h : ConLeche.RulesG.Infer envU g d (.const nameC us) t) : t = .sort (.succ .zero) := by
  cases h with
  | const hf _ =>
    rw [find_envU] at hf
    simp only [ite_true, Option.some.injEq] at hf
    subst hf
    simp [cvU, ConLeche.ConstantInfo.toConstantVal, ConLeche.Expr.instantiateLevelParams,
      ConLeche.Level.subst]

/-- The invariant of con-leche's rules over `[c.{u}]`: two applications of `c` that the rules
relate have level lists compared `true`. -/
def ConstInv (_d : Nat) (a b : CExpr) : Prop :=
  ∀ {us us' : List ConLeche.Level}, a = .const nameC us → b = .const nameC us' →
    ConLeche.Level.isEquivList us us' = some true

theorem defEq_constInv {d : Nat} {a b : CExpr} (h : ConLeche.RulesG.DefEq envU d a b) :
    ConstInv d a b := by
  refine ConLeche.RulesG.DefEq.rec
    (motive_1 := fun _ e e' _ => ∀ {us : List ConLeche.Level}, e = .const nameC us →
      e' = .const nameC us)
    (motive_2 := fun d a b _ => ConstInv d a b)
    (motive_3 := fun d a b T _ => ∀ u, T = .sort u → ConstInv d a b)
    (motive_4 := fun _ _ _ => True) (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True) (motive_7 := fun _ _ _ _ _ => True)
    (motive_8 := fun _ _ _ _ _ => True) (motive_9 := fun _ _ _ _ => True)
    (motive_10 := fun _ _ _ _ _ => True) (motive_11 := fun _ _ _ _ _ => True)
    (motive_12 := fun _ _ _ => True) (motive_13 := fun _ _ _ => True)
    (motive_14 := fun _ _ _ _ => True) (motive_15 := fun _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals intros
  any_goals
    first
    | trivial
    | exact fun h1 h2 => isEquivList_symm_true (‹ConstInv _ _ _› h2 h1)
    | (subst_vars; simp_all [ConLeche.unfoldDefinition, ConLeche.Expr.getAppFn, find_envU]; done)
    | (unfold ConstInv; intros; subst_vars; simp_all; done)
    | (unfold ConstInv; intro _ _ h1 _; cases h1; done)
  case refine_17 =>
    intro us us' h1 h2
    rw [h1] at h2
    cases h2
    exact isEquivList_refl _
  case refine_19 =>
    rename_i _ _ ihR ihD
    exact fun h1 h2 => ihD (ihR h1) h2
  case refine_26 =>
    intro us us' h1 h2
    subst h1 h2
    cases ‹ConLeche.RulesG.DefEqLams envU _ _ _›
    exact isEquivList_refl _
  case refine_30 =>
    intro us us' h1 _
    subst h1
    have hpa := ‹ConLeche.isProofFast envU.find? envU.findTable? (.const nameC _) = true›
    by_cases hl : us.length = 1 <;>
    simp [ConLeche.isProofFast, ConLeche.proofPW, ConLeche.headProofPW, find_envU,
      ConLeche.ConstantInfo.toConstantVal, cvU, ConLeche.typeSortPW, ConLeche.typeSortPWGo,
      ConLeche.PropWhen.isProp, ConLeche.PropWhen.bindZ, ConLeche.Level.substPW, hl] at hpa
  case refine_31 =>
    intro us us' h1 _
    subst h1
    have hI := infer_constU ‹ConLeche.RulesG.Infer envU _ _ (.const nameC _) _›
    subst hI
    cases ‹ConLeche.RulesG.Infer envU _ _ (.sort _) _›
    have hu := red_sort_eq ‹ConLeche.RulesG.Red envU _ (.sort _) (.sort _)› rfl
    cases hu
    simp_all [isEquiv_two_zero]
  case refine_33 =>
    intro us us' h1 _
    subst h1
    have hI := infer_constU ‹ConLeche.RulesG.Infer envU _ _ (.const nameC _) _›
    subst hI
    have hw := red_sort_eq ‹ConLeche.RulesG.Red envU _ (.sort _) _› rfl
    subst hw
    exact absurd ‹ConLeche.RulesG.UnitLike envU _ (.sort _)› not_unitLike_sort
  case refine_34 =>
    intro us us' h1 h2
    subst h1
    have hI := infer_constU ‹ConLeche.RulesG.Infer envU _ _ (.const nameC _) _›
    subst hI
    exact ‹∀ u, ConLeche.Expr.sort _ = ConLeche.Expr.sort u → ConstInv _ _ _› _ rfl rfl h2

/-! ## Metalean's side and the refutation -/

/-- Metalean's environment `[c.{u} : Type]`. -/
abbrev axEnvU : Env ((Sigs.nil).snoc (.const .axiom 1)) :=
  (Env.nil : Env .nil).snoc (.axiom (.sort (.succ .zero)))

/-- The bindings of `[c.{u}]`. -/
abbrev bindsU : CBinds ((Sigs.nil).snoc (.const .axiom 1)) :=
  extendBindsK (CBinds.empty .nil) nameC .axiom 1

theorem envCorr_U (lps : LvCtx) : EnvCorr axEnvU bindsU lps envU :=
  envCorr_axiom (E := (Env.nil : Env .nil)) (B := CBinds.empty .nil) (env := ConLeche.Env.empty)
    (fun lps => envCorr_empty lps) (cv := cvU) rfl (L₀ := .ofNames [lpU])
    (LvCtx.ofNames_reads [lpU]) (t := .sort (.succ .zero)) (t' := .sort (.succ .zero))
    (u := .succ (.succ .zero)) (.sort le_rfl rfl) Defeq.sortDF lps

/-- `whnf` is the identity on the axiom `c`. -/
theorem whnf_constU (d : Nat) (us : List ConLeche.Level) :
    ConLeche.whnf .verified false envU d (.const nameC us) = .ok (.const nameC us) := by
  obtain ⟨k, hk⟩ := ConLeche.whnfLoopFuel_succ
  rw [ConLeche.whnf_unfold]
  show ConLeche.whnfLoop (ConLeche.pureFns .verified false envU) envU d ConLeche.whnfLoopFuel _ = _
  rw [hk]
  show ConLeche.whnfStep (ConLeche.pureFns .verified false envU) envU d _ (.const nameC us) = _
  unfold ConLeche.whnfStep
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  rfl

/-- The level vector `[u]` (Metalean). -/
abbrev lsU : Fin 1 → Level lpsU.ℓ := fun _ => pU

theorem trLs_param : TrLs lpsU (List.cons (.param lpU) List.nil) 1 = some lsU := by
  simp only [TrLs, List.mapM_cons, List.mapM_nil, trL_param]
  simp

theorem trLs_maxChain :
    TrLs lpsU (List.cons (maxChain lpU (ConLeche.Level.defaultFuel + 1)) List.nil) 1 = some lsU := by
  simp only [TrLs, List.mapM_cons, List.mapM_nil, trL_maxChain, trL_param]
  simp

/-- The constant `c.{u}` (Metalean). -/
abbrev cM : Expr ((Sigs.nil).snoc (.const .axiom 1)) lpsU.ℓ 0 := (Expr.const Head.here lsU).wkClosed

theorem instU : Level.inst lsU (Level.zero.succ : Level 1) = Level.zero.succ :=
  (Level.inst_succ _ _).trans (congrArg Level.succ (Level.inst_zero _))

theorem constType_U :
    (InstLevel.inst lsU (axEnvU.get Head.here).constType).wkClosed =
      (.sort (.succ .zero) : Expr _ lpsU.ℓ 0) := by
  simp [Env.get, InstLevel.inst, Entry.map, Entry.constType, Expr.instL, Expr.map]
  exact instU

theorem cM_typed : axEnvU[(.nil : Ctx _ lpsU.ℓ 0 0)] ⊢ cM : .sort (.succ .zero) := by
  have h := Defeq.constDF (E := axEnvU) (Γ := (.nil : Ctx _ lpsU.ℓ 0 0)) (η := Head.here)
    (ls := lsU) (l := .succ (.succ .zero)) (by rw [constType_U]; exact Defeq.sortDF)
  rw [constType_U] at h
  simpa [cM] using h

/-- **`NeqSteps` fails at a level parameter over `[c.{u} : Type]`**: its field `otherConv` asks
con-leche's rules to relate `c.{M}` and `c.{u}` (`M` the `max` chain over `u` beyond the level
fuel), whose translations are one term of type `Type`; the rules relate two applications of `c`
only with level lists compared `true` (`defEq_constInv`), and that comparison is exhausted.
The same pair refutes the corresponding step of completeness for con-leche's
rules there. -/
theorem not_neqSteps_param : ¬ NeqSteps axEnvU bindsU lpsU envU := by
  intro hS
  have hE : EnvWF axEnvU := .snoc .nil (.axiom ⟨_, Defeq.sortDF⟩)
  have hB : bindsU.const nameC = some ⟨1, fun ls => .const .here ls, fun _ _ => rfl⟩ := by
    simp [bindsU, extendBindsK]
  have hta : TrX bindsU lpsU 0 0 (.const nameC (List.cons (maxChain lpU (ConLeche.Level.defaultFuel + 1)) List.nil)) cM :=
    .const le_rfl hB trLs_maxChain
  have htb : TrX bindsU lpsU 0 0 (.const nameC (List.cons (.param lpU) List.nil)) cM :=
    .const le_rfl hB trLs_param
  have hp : BridgePair axEnvU bindsU lpsU (.nil : Ctx _ lpsU.ℓ 0 0) (fun _ => .bvar 0)
      (.const nameC (List.cons (maxChain lpU (ConLeche.Level.defaultFuel + 1)) List.nil))
      (.const nameC (List.cons (.param lpU) List.nil)) cM cM (.sort (.succ .zero)) :=
    ⟨ctxOK_nil, hta.fvTys_zero _ 0, htb.fvTys_zero _ 0, hta, htb, cM_typed, cM_typed⟩
  have hnp : ¬ axEnvU[(.nil : Ctx _ lpsU.ℓ 0 0)] ⊢ (.sort (.succ .zero) : Expr _ lpsU.ℓ 0) :
      .prop := fun h => by
    have h1 := conv_sort_inj hE .nil (Defeq.sort_inv h)
    exact Level.succ_ne_zero _ h1.symm
  have hD := hS.otherConv (whnf_constU 0 _) (whnf_constU 0 _) hp cM_typed hnp
    (fun h => h.1) (fun h => h.1) id id
  have hinv := defEq_constInv hD rfl rfl
  simp [ConLeche.Level.isEquivList, isEquiv_maxChain] at hinv

/-! ## The field `neInj` of `NeqSteps` at closed levels outside function and structure types -/

/-- **The field `neInj` of `NeqSteps` at closed levels, outside function types and structure
types**, from the open recursor steps of normalization (`IndRecrValid`, through the fact on
convertible neutral terms at closed levels and the fundamental lemma): over an environment without structure constructors, two variables applied to
arguments that are convertible at a type that is not a proposition, not convertible to a Π-type
and not reducing to one decompose as that field says. -/
theorem neInj_closed {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRecrValid E)
    (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {x y A : Expr ζ 0 n} (hx : VarHead x)
    (hy : VarHead y) (h : E[Γ] ⊢ x ≡ y : A) (hnp : ¬ E[Γ] ⊢ A : .prop)
    (hpiC : ∀ (B : Expr ζ 0 n) (C : Expr ζ 0 (n + 1)), ¬ E[Γ] ⊢ A ≡ .forallE B C typ)
    (hpi : ∀ (B : Expr ζ 0 n) (C : Expr ζ 0 (n + 1)), ¬ E ⊢ A ⤳ₓ* .forallE B C) :
    (∃ v, x = .var v ∧ y = .var v) ∨
      ∃ (f₁ a₁ f₂ a₂ T T' : Expr ζ 0 n), x = .app f₁ a₁ ∧ y = .app f₂ a₂ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : T ∧ E[Γ] ⊢ a₁ ≡ a₂ : T' := by
  refine neConv_closed hE hN hR hΓ hx hy h (fun hη => ?_) hpi
  cases hη with
  | prop hA => exact hnp hA
  | struct _ hst => exact hns _ _ _ hst
  | pi hA _ => exact hpiC _ _ hA

/-- **The decision on two free variables of sort type at closed levels**, over an environment
without structure constructors, from `EnvCorr`, `Open` and the open recursor steps of
normalization (`IndRecrValid`, for `neInj_closed`): the run answers, `true` exactly when the
translations are `≡`. -/
theorem isDefEqCore_decides_fvarSorts_closed {ζ : Sigs} {E : Env ζ} {B : CBinds ζ}
    {env : ConLeche.Env} (hEC : EnvCorr E B (.ofNames []) env) (hO : Open E B (.ofNames []) env)
    (hN : NFASigs ζ) (hR : IndRecrValid E)
    (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
    {d i j : Nat} {u v : ConLeche.Level} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}
    (hp : BridgePair E B (.ofNames []) Γ tys (.fvar i (.sort u)) (.fvar j (.sort v)) x y A) :
    ∃ b, ConLeche.isDefEqCore .verified false env d (.fvar i (.sort u)) (.fvar j (.sort v)) =
      .ok b ∧ (b = true ↔ E[Γ] ⊢ x ≡ y : A) := by
  have hE := hEC.wf
  have hΓ := hp.ctx.wf
  obtain ⟨hi, hti⟩ := hp.fva
  obtain ⟨hj, htj⟩ := hp.fvb
  by_cases hij : i = j
  · subst hij
    have huv : (ConLeche.Expr.sort u) = .sort v := hti.trans htj.symm
    rw [huv]
    refine ⟨true, isDefEqCore_self _ _ _, fun _ => ?_, fun _ => rfl⟩
    have hx := hp.tra
    have hy := hp.trb
    rw [huv] at hx
    cases hx
    cases hy
    exact hp.tyx
  refine ⟨false, isDefEqCore_fvar_sorts env hi hj hij u v,
    fun h => (Bool.false_ne_true h).elim, fun hxy => ?_⟩
  have hI : ConLeche.RulesG.Infer env .io d (.fvar i (.sort u)) (.sort u) := .fvar hi
  have hnpC : NotProofC env d (.fvar i (.sort u)) :=
    ⟨.sort u, .sort (.succ u), .succ u, hI, .sort, .refl, isEquiv_succ_zero u⟩
  have hnp := notProofC_ml hEC hO levelFalse_closed hp.ctx hp.fva hp.tra hp.tyx hnpC
  obtain ⟨t', htr, -, hxt⟩ := infer_ml hEC hO hI Γ tys hp.ctx hp.fva x hp.tra
    (fun _ => ⟨A, hp.tyx⟩) (fun h => by cases h)
  obtain ⟨l, -, rfl⟩ := htr.sort_inv
  have hA : E[Γ] ⊢ A ≡ .sort l typ := Defeq.uniqTy hE hΓ hp.tyx hxt
  have hpiC : ∀ (B' : Expr ζ 0 d) (C : Expr ζ 0 (d + 1)), ¬ E[Γ] ⊢ A ≡ .forallE B' C typ :=
    fun B' C h => conv_sort_forallE hE hΓ (hA.symm.trans h)
  have hpi : ∀ (B' : Expr ζ 0 d) (C : Expr ζ 0 (d + 1)), ¬ E ⊢ A ⤳ₓ* .forallE B' C := by
    intro B' C hred
    obtain ⟨k, hk⟩ := Defeq.regular hp.tyx
    exact hpiC B' C (TypeEq.ofDefEq (WHRedXS.defeq hE hΓ hred hk))
  have hx := hp.tra
  have hy := hp.trb
  cases hx
  cases hy
  rcases neInj_closed hE hN hR hns hΓ (by trivial) (by trivial) hxy hnp hpiC hpi with
    ⟨w, h1, h2⟩ | ⟨f₁, a₁, f₂, a₂, T, T', h1, -, -, -⟩
  · cases h1
    cases h2
    exact (hij rfl).elim
  · cases h1

end NaturalModel.Norm
