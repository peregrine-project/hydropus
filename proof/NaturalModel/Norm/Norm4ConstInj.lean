import NaturalModel.Norm.Norm4Spine

/-!
# Rigid constant heads at closed levels

Over faithful bindings (`Faithful`), a con-leche axiom or theorem (a *rigid* constant,
`RigidC`) is translated to a Metalean opaque constant (`NFASigs` has no axioms), and different
rigid constants to different heads (`Faithful.inj`). With the relation `TyB2`
(`neutral_const_apart`, from the open recursor steps `IndRecrValid`, over an environment without
structures) this gives, at closed levels:

* `spines_apart_closed`: an application spine headed by a rigid constant is not convertible to
  a spine headed by a free variable or by another rigid constant, at a type that is not a
  proposition (at every such type: the spines' arguments and lengths are arbitrary);
* `constInj_closed_rigid`: the constant-head step `NeqStepsP.constInj` at `ofNames []` for rigid
  constants. Its remaining cases, a constant that is an inductive type, a constructor or a
  recursor, form the open step given by the field `constInjInd` of `NeqStepsPC`; a definition is
  excluded by the δ-premise and the inference premise;
* `neqStepsP_closed`: `NeqStepsP` at closed levels from the narrower open steps `NeqStepsPC`,
  in which the constant-head step is the field `constInjInd` and the other weak-head forms exclude a
  free-variable spine against a rigid constant (`otherConvPC`).
-/

namespace NaturalModel.Norm

open Metalean CLAccept

variable {ζ : Sigs}

/-! ## Rigid constants and their spines -/

/-- An application spine headed by the constant `c` (con-leche). -/
def ConstSpine (c : ConLeche.Name) : CExpr → Prop
  | .const c' _ => c' = c
  | .app f _ => ConstSpine c f
  | _ => False

/-- An axiom or a theorem. -/
def rigidB : ConLeche.ConstantInfo → Bool
  | .axiomInfo _ => true
  | .thmInfo _ => true
  | _ => false

/-- A rigid constant of con-leche's environment: an axiom or a theorem. -/
def RigidC (env : ConLeche.Env) (c : ConLeche.Name) : Prop :=
  ∃ ci, env.find? c = some ci ∧ rigidB ci = true

theorem kindOK_rigid {ci : ConLeche.ConstantInfo} {k : HCode} (hr : rigidB ci = true)
    (hk : kindOK ci k = true) : ∃ i, k = .const .axiom i ∨ k = .const .opaque i := by
  cases ci <;> simp [rigidB] at hr <;> cases k <;> simp_all [kindOK] <;>
    (rename_i kind i; cases kind <;> simp_all)

/-- The code of a rigid constant's binding under faithful bindings, in an `NFASigs` signature
list: an opaque constant. -/
theorem faithful_rigid_code {B : CBinds ζ} {env : ConLeche.Env} (hF : Faithful B env)
    (hN : NFASigs ζ) {c : ConLeche.Name} {h : CHead ζ} (hB : B.const c = some h)
    (hr : RigidC env c) : ∃ i, headCode h = .const .opaque i := by
  obtain ⟨ci, hf, hrc⟩ := hr
  obtain ⟨ci', hf', hk⟩ := hF.kind hB
  rw [hf] at hf'
  cases hf'
  obtain ⟨i, hi | hi⟩ := kindOK_rigid hrc hk
  · obtain ⟨nl, η, -, -, -⟩ := headCode_const hi
    exact (hN.not_axiom η).elim
  · exact ⟨i, hi⟩

theorem wkClosed_const {ℓ : Nat} {k : ConstKind} {nl : Nat} (η : Head ζ (.const k nl))
    (ls : Fin nl → Level ℓ) : ∀ {n : Nat}, (Expr.const η ls : Expr ζ ℓ 0).wkClosed (n := n) =
      .const η ls
  | 0 => rfl
  | n + 1 => by
    show ((Expr.const η ls : Expr ζ ℓ 0).wkClosed (n := n)).wk = _
    rw [wkClosed_const η ls (n := n)]
    rfl

/-- The translation of a spine headed by a constant bound to an opaque head is a weak-head
neutral headed by that constant. -/
theorem trX_constSpine {E : Env ζ} {B : CBinds ζ} {lps : LvCtx} {d n : Nat} {c : ConLeche.Name}
    {h : CHead ζ} {i : Nat} (hB : B.const c = some h) (hc : headCode h = .const .opaque i) :
    ∀ {e : CExpr} {x : Expr ζ lps.ℓ n}, TrX B lps d n e x → ConstSpine c e →
      IsNeX E x ∧ ∃ (nl : Nat) (η : Head ζ (.const .opaque nl)) (ls : Fin nl → Level lps.ℓ),
        spineConst x = some ⟨.opaque, nl, η, ls⟩ ∧ headIdx η = i := by
  obtain ⟨nl, η, ls₀, hi, hterm⟩ := headCode_const hc
  intro e x hx hs
  induction hx with
  | @const n' c' us h' ls _ hB' _ =>
    simp only [ConstSpine] at hs
    subst hs
    rw [hB] at hB'
    cases hB'
    rw [hterm, wkClosed_const]
    exact ⟨.opaque η _, nl, η, _, rfl, hi⟩
  | app _ _ ihf _ =>
    obtain ⟨hne, nl', η', ls', hsc, hi'⟩ := ihf hs
    exact ⟨.app _ hne, nl', η', ls', hsc, hi'⟩
  | fvar => exact hs.elim
  | bvar => exact hs.elim
  | sort => exact hs.elim
  | lit => exact hs.elim
  | lam => exact hs.elim
  | forallE => exact hs.elim
  | letE => exact hs.elim
  | proj => exact hs.elim

theorem trX_constSpine_bound {B : CBinds ζ} {lps : LvCtx} {d n : Nat} {c : ConLeche.Name} :
    ∀ {e : CExpr} {x : Expr ζ lps.ℓ n}, TrX B lps d n e x → ConstSpine c e →
      ∃ h, B.const c = some h := by
  intro e x hx hs
  induction hx with
  | const _ hB _ =>
    simp only [ConstSpine] at hs
    subst hs
    exact ⟨_, hB⟩
  | app _ _ ihf _ => exact ihf hs
  | _ => exact hs.elim

theorem VarHead.spineConst {ℓ n : Nat} : ∀ {x : Expr ζ ℓ n}, VarHead x → spineConst x = none
  | .var _, _ => rfl
  | .app f _, h => by
    simp only [Norm.spineConst]
    exact VarHead.spineConst (x := f) h

theorem spineConst_ne_of_code {ℓ : Nat} {nl nl' : Nat} {η : Head ζ (.const .opaque nl)}
    {η' : Head ζ (.const .opaque nl')} {ls : Fin nl → Level ℓ} {ls' : Fin nl' → Level ℓ}
    (hne : headIdx η ≠ headIdx η') :
    (some ⟨.opaque, nl, η, ls⟩ : Option (Σ (k : ConstKind) (nl : Nat),
      Head ζ (.const k nl) × (Fin nl → Level ℓ))) ≠ some ⟨.opaque, nl', η', ls'⟩ := by
  intro he
  simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq] at he
  exact hne (by rw [he.1])

/-! ## Spines at closed levels -/

section
variable {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env} (hE : EnvWF E) (hN : NFASigs ζ)
  (hR : IndRecrValid E)
  (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
  (hF : Faithful B env)
include hE hN hR hns hF

/-- **A spine headed by a rigid constant is not convertible to a spine headed by a free variable
or by another rigid constant** at closed levels, at a type that is not a proposition, over
faithful bindings. -/
theorem spines_apart_closed {d : Nat} {a b : CExpr} {c : ConLeche.Name}
    {Γ : Ctx ζ 0 0 d} (hΓ : E[Γ] ⊢ ok) {x y A : Expr ζ 0 d}
    (ha : ConstSpine c a) (hc : RigidC env c) (hx : TrX B (.ofNames []) d d a x)
    (hb : FvarSpine b ∨ ∃ c', c' ≠ c ∧ ConstSpine c' b ∧ RigidC env c')
    (hy : TrX B (.ofNames []) d d b y) (hxy : E[Γ] ⊢ x ≡ y : A) (hnp : ¬ E[Γ] ⊢ A : .prop) :
    False := by
  have hcx := trX_constSpine_bound hx ha
  obtain ⟨h, hB⟩ := hcx
  obtain ⟨i, hi⟩ := faithful_rigid_code hF hN hB hc
  obtain ⟨hnx, nl, η, ls, hsx, hix⟩ := trX_constSpine (E := E) hB hi hx ha
  obtain ⟨l, hA⟩ := Defeq.regular hxy
  have hl : l ≠ .zero := by
    rintro rfl
    exact hnp hA
  rcases hb with hfb | ⟨c', hne, hb, hc'⟩
  · have hv := trX_varHead hy hfb
    refine neutral_const_apart hE hN hR hns hΓ hnx hv.isNeX ?_ hA hl hxy
    intro he
    exact Option.some_ne_none _ (hsx.symm.trans (he.trans hv.spineConst))
  · have hcy := trX_constSpine_bound hy hb
    obtain ⟨h', hB'⟩ := hcy
    obtain ⟨i', hi'⟩ := faithful_rigid_code hF hN hB' hc'
    obtain ⟨hny, nl', η', ls', hsy, hiy⟩ := trX_constSpine (E := E) hB' hi' hy hb
    have hcode := hF.inj hB hB' (Ne.symm hne)
    refine neutral_const_apart hE hN hR hns hΓ hnx hny ?_ hA hl hxy
    intro he
    refine spineConst_ne_of_code (ℓ := 0) ?_ (hsx.symm.trans (he.trans hsy))
    rw [hix, hiy]
    intro hii
    subst hii
    exact hcode (hi.trans hi'.symm)

end

/-! ## The constant-head steps at closed levels -/

/-- Two spines that `spines_apart_closed` separates: one headed by a rigid constant, the other
by a free variable or by another rigid constant (in either order). -/
def SpinesApart (env : ConLeche.Env) (a b : CExpr) : Prop :=
  (∃ c, ConstSpine c a ∧ RigidC env c ∧ (FvarSpine b ∨ ∃ c', c' ≠ c ∧ ConstSpine c' b ∧ RigidC env c')) ∨
  (∃ c, ConstSpine c b ∧ RigidC env c ∧ (FvarSpine a ∨ ∃ c', c' ≠ c ∧ ConstSpine c' a ∧ RigidC env c'))

/-- **The open steps at closed levels over faithful bindings, without the rigid constant heads**:
`NeqStepsP` at `ofNames []` with the constant-head step restricted to pairs where a constant is
not rigid (an inductive type, a constructor or a recursor; `constInjInd`) and the other weak-head
forms restricted to spines that `spines_apart_closed` does not separate (`otherConvPC`). -/
structure NeqStepsPC (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env) : Prop where
  neInj : ∀ {d : Nat} {w tw : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}, CtxOK E B (LvCtx.ofNames []) Γ tys → FvTys tys d w →
    TrX B (LvCtx.ofNames []) d d w x →
    ConLeche.RulesG.Infer env .io d w tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    VarHead x → VarHead y → E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop →
      (∃ v, x = .var v ∧ y = .var v) ∨
      ∃ (f₁ a₁ f₂ a₂ T T' : Expr ζ (LvCtx.ofNames []).ℓ d), x = .app f₁ a₁ ∧ y = .app f₂ a₂ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : T ∧ E[Γ] ⊢ a₁ ≡ a₂ : T'
  /-- **Constants with different names, one of them not rigid** (an inductive type, a constructor
  or a recursor). -/
  constInjInd : ∀ {d : Nat} {c c' : ConLeche.Name} {us us' : List ConLeche.Level} {tw : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d},
    CtxOK E B (.ofNames []) Γ tys → TrX B (.ofNames []) d d (.const c us) x →
    TrX B (.ofNames []) d d (.const c' us') y → c ≠ c' →
    ConLeche.unfoldDefinition env (.const c us) = none →
    ConLeche.unfoldDefinition env (.const c' us') = none →
    ¬ (RigidC env c ∧ RigidC env c') →
    ConLeche.RulesG.Infer env .io d (.const c us) tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop → False
  constLvInj : ∀ {d : Nat} {c : ConLeche.Name} {us us' : List ConLeche.Level} {h : CHead ζ}
    {ls ls' : Fin h.nl → Level (LvCtx.ofNames []).ℓ} {tw : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr} {A : Expr ζ (LvCtx.ofNames []).ℓ d},
    CtxOK E B (.ofNames []) Γ tys → B.const c = some h →
    TrLs (.ofNames []) us h.nl = some ls → TrLs (.ofNames []) us' h.nl = some ls' → ls ≠ ls' →
    ConLeche.unfoldDefinition env (.const c us) = none →
    ConLeche.RulesG.Infer env .io d (.const c us) tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    E[Γ] ⊢ (h.term ls).wkClosed ≡ (h.term ls').wkClosed : A → ¬ E[Γ] ⊢ A : .prop → False
  /-- **The other weak-head forms, without two constant heads and without spines that
  `spines_apart_closed` separates.** -/
  otherConvPC : ∀ {d : Nat} {a b wa wb : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ (LvCtx.ofNames []).ℓ d},
    ConLeche.whnf .verified false env d a = .ok wa →
    ConLeche.whnf .verified false env d b = .ok wb →
    BridgePair E B (LvCtx.ofNames []) Γ tys wa wb x y A → E[Γ] ⊢ x ≡ y : A →
    ¬ E[Γ] ⊢ A : .prop → ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb) →
    ¬ (ConstHead wa ∧ ConstHead wb) → ¬ SpinesApart env wa wb →
    ¬ IsLam wa → ¬ IsLam wb → ConLeche.RulesG.DefEq env d wa wb

section
variable {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env} (hE : EnvWF E) (hN : NFASigs ζ)
  (hR : IndRecrValid E)
  (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
  (hF : Faithful B env)
include hE hN hR hns hF

/-- Translations of spines that `SpinesApart` separates are not convertible (closed levels). -/
theorem spinesApart_closed {d : Nat} {a b : CExpr} {Γ : Ctx ζ 0 0 d} (hΓ : E[Γ] ⊢ ok)
    {x y A : Expr ζ 0 d} (hab : SpinesApart env a b) (hx : TrX B (.ofNames []) d d a x)
    (hy : TrX B (.ofNames []) d d b y) (hxy : E[Γ] ⊢ x ≡ y : A) (hnp : ¬ E[Γ] ⊢ A : .prop) :
    False := by
  rcases hab with ⟨c, ha, hc, hb⟩ | ⟨c, hb, hc, ha⟩
  · exact spines_apart_closed hE hN hR hns hF hΓ ha hc hx hb hy hxy hnp
  · exact spines_apart_closed hE hN hR hns hF hΓ hb hc hy ha hx hxy.symm hnp

/-- **The constant-head step for rigid constants at closed levels** (`NeqStepsP.constInj` at
`ofNames []` for axioms and theorems), over faithful bindings. -/
theorem constInj_closed_rigid {d : Nat} {c c' : ConLeche.Name} {us us' : List ConLeche.Level}
    {Γ : Ctx ζ 0 0 d} {tys : Nat → CExpr} {x y A : Expr ζ 0 d}
    (hΓ : CtxOK E B (.ofNames []) Γ tys) (hx : TrX B (.ofNames []) d d (.const c us) x)
    (hy : TrX B (.ofNames []) d d (.const c' us') y) (hcc : c ≠ c') (hc : RigidC env c)
    (hc' : RigidC env c') (hxy : E[Γ] ⊢ x ≡ y : A) (hnp : ¬ E[Γ] ⊢ A : .prop) : False :=
  spines_apart_closed hE hN hR hns hF hΓ.wf (show ConstSpine c (.const c us) from rfl) hc hx
    (.inr ⟨c', Ne.symm hcc, show ConstSpine c' (.const c' us') from rfl, hc'⟩) hy hxy hnp

/-- **`NeqStepsP` at closed levels from the narrower steps `NeqStepsPC`**, over faithful bindings
and an environment without structures, given the open recursor steps (`IndRecrValid`). -/
theorem neqStepsP_closed (hS : NeqStepsPC E B env) : NeqStepsP E B List.nil env where
  neInj := hS.neInj
  constInj {d c c' us us' tw Γ tys x y A} hΓ hx hy hcc hu hu' hI hU hxy hnp := by
    by_cases hr : RigidC env c ∧ RigidC env c'
    · exact constInj_closed_rigid hE hN hR hns hF hΓ hx hy hcc hr.1 hr.2 hxy hnp
    · exact hS.constInjInd hΓ hx hy hcc hu hu' hr hI hU hxy hnp
  constLvInj := hS.constLvInj
  otherConvP {d a b wa wb Γ tys x y A} hwa hwb hp hxy hnp hsp hne hnc hna hnb := by
    by_cases hab : SpinesApart env wa wb
    · exact (spinesApart_closed hE hN hR hns hF hp.ctx.wf hab hp.tra hp.trb hxy hnp).elim
    · exact hS.otherConvPC hwa hwb hp hxy hnp hsp hne hnc hab hna hnb

/-- **Partial correctness at a closed level context through `AlgNeqP`**: a `false` run with a
refutation derivation refutes the conversion, from `NeqStepsPC`, over faithful bindings. -/
theorem isDefEqCore_false_sound_closedPC (hEC : EnvCorr E B (.ofNames []) env)
    (hO : Open E B (.ofNames []) env) (hS : NeqStepsPC E B env) {d : Nat} {a b : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d} (hp : BridgePair E B (.ofNames []) Γ tys a b x y A)
    (hD : AlgNeqP env d a b) : ∀ A', ¬ E[Γ] ⊢ x ≡ y : A' :=
  isDefEqCore_false_sound_param hEC hO (neqStepsP_closed hE hN hR hns hF hS) hp hD

end

/-- `NeqStepsPC` is weaker than `NeqStepsP` at `ofNames []`: each field has the premises of the
corresponding field and more, so the witnesses of `NeqStepsP` (`neInj_witness_param`,
`constInj_witness`, `otherConvP_of_neqSteps`) are witnesses of its fields. -/
theorem neqStepsPC_of_neqStepsP {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hS : NeqStepsP E B List.nil env) : NeqStepsPC E B env where
  neInj := hS.neInj
  constInjInd hΓ hx hy hcc hu hu' _ hI hU hxy hnp := hS.constInj hΓ hx hy hcc hu hu' hI hU hxy hnp
  constLvInj := hS.constLvInj
  otherConvPC hwa hwb hp hxy hnp hsp hne hnc _ hna hnb :=
    hS.otherConvP hwa hwb hp hxy hnp hsp hne hnc hna hnb

/-- **The hypotheses of the closed-level theorems are satisfiable together**: Metalean's `[Nat]`
is well formed, `NFASigs`, without structures and satisfies the open recursor steps
(`IndRecrValid`, from the sorts of its recursors), and the empty bindings of con-leche's empty environment are faithful
(by the check). -/
theorem closedPC_hyps_witness :
    EnvWF natEnv ∧ NFASigs (Sigs.nil.snoc (.inductive CaseTrees.Indexed.NatBlock.natSig)) ∧ IndRecrValid natEnv ∧
      (∀ {ι : IndSig} (η : Head (Sigs.nil.snoc (.inductive CaseTrees.Indexed.NatBlock.natSig)) (.inductive ι)) s c,
        ¬ (natEnv.get η).block.IsStructure s c) ∧
      Faithful (CBinds.empty (Sigs.nil.snoc (.inductive CaseTrees.Indexed.NatBlock.natSig))) ConLeche.Env.empty := by
  have hN : NFASigs (Sigs.nil.snoc (.inductive CaseTrees.Indexed.NatBlock.natSig)) := nfAEnv_nat.sigs
  refine ⟨EnvWF.snoc .nil (.inductive natBlock_wf0), hN,
    indRecrValid_of_recSort (fun η => ?_) (fun η ls => ?_), fun η s c => ?_,
    faithful_of_check (tbl := List.nil) (fun hB => by cases hB) rfl⟩
  · cases η with
    | here => exact ⟨fun _ => rfl, hN.arity0 .here, natEnv_not_structure⟩
    | there η => cases η
  · cases η with
    | here => exact natBlock_level_ne natEnv_block ls
    | there η => cases η
  · cases η with
    | here => exact natEnv_not_structure s c
    | there η => cases η

end NaturalModel.Norm
