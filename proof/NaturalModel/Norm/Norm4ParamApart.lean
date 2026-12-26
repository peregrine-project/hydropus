import NaturalModel.Norm.Norm4Strengthen

/-!
# Rigid constant heads at a level parameter

A refutation (a conclusion `False` from a conversion) moves from a level context with parameters
to closed levels by instantiating every parameter at `1` (`Defeq.instLevel`): a level that is not
`0` (at some assignment) does not evaluate to `0` when every parameter is `1`
(`level_eq_zero_of_eval_one`), so a type that is not a proposition stays one that is not a
proposition. Application spines keep their heads under the instantiation (`spineIdx_instL`).

So `spines_apart_closed` holds at every level context `ofNames ks` (`spines_apart_param`), and
with it the constant-head step for rigid constants (`constInj_param_rigid`) and the separation of
a free-variable spine from a rigid-constant spine in the other weak-head forms. `NeqStepsPP` is
`NeqStepsP` at `ofNames ks` with these cases removed; `neqStepsP_param` derives `NeqStepsP` from
it over faithful bindings. `neInj` stays open at a parameter: its conclusion is a conversion in the
original context, which an instantiation does not give back.
-/

namespace NaturalModel.Norm

open Metalean CLAccept

variable {ζ : Sigs}

/-! ## Levels at the assignment `1` -/

theorem rawEval_one_zero {ℓ : Nat} : ∀ (r : RawLevel ℓ), r.eval (fun _ => 1) = 0 →
    ∀ ν, r.eval ν = 0
  | .zero, _, _ => rfl
  | .succ _, h, _ => by simp [RawLevel.eval] at h
  | .param _, h, _ => by simp [RawLevel.eval] at h
  | .max a b, h, ν => by
    simp only [RawLevel.eval, Nat.max_def] at h ⊢
    split at h
    · have hb := rawEval_one_zero b h
      have ha : a.eval (fun _ => 1) = 0 := by omega
      rw [rawEval_one_zero a ha ν, hb ν]; rfl
    · have ha := rawEval_one_zero a h
      have hb : b.eval (fun _ => 1) = 0 := by omega
      rw [rawEval_one_zero a h ν, rawEval_one_zero b hb ν]; rfl
  | .imax a b, h, ν => by
    simp only [RawLevel.eval, Nat.imax] at h ⊢
    split at h
    · rename_i hb
      rw [ite_eq_left_iff.mpr (fun h => absurd (rawEval_one_zero b hb ν) h)]
    · rename_i hb
      simp only [Nat.max_def] at h
      split at h <;> omega

/-- **A level evaluating to `0` when every parameter is `1` is `0`.** -/
theorem level_eq_zero_of_eval_one {ℓ : Nat} {l : Level ℓ} (h : l.eval (fun _ => 1) = 0) :
    l = .zero := by
  rcases l with ⟨r⟩
  exact Level.ext fun ν => rawEval_one_zero r h ν

/-- The instantiation of every parameter at `1`. -/
def oneL (ℓ : Nat) : Param ℓ → Level 0 := fun _ => .one

theorem instL_oneL_ne_zero {ℓ : Nat} {l : Level ℓ} (hl : l ≠ .zero) : l{oneL ℓ} ≠ .zero := by
  intro h
  apply hl
  apply level_eq_zero_of_eval_one
  have := congrArg (Level.eval (fun _ => 0)) h
  rw [Level.eval_inst] at this
  simpa [oneL, Function.comp_def] using this

/-! ## Spine heads under instantiation -/

/-- The kind and position of the constant heading an application spine. -/
def spineIdx {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Option (ConstKind × Nat)
  | _, .app f _ => spineIdx f
  | _, .const (kind := k) η _ => some (k, headIdx η)
  | _, _ => none

theorem spineIdx_eq {ℓ : Nat} : ∀ {n : Nat} (e : Expr ζ ℓ n),
    spineIdx e = (spineConst e).map fun s => (s.1, headIdx s.2.2.1)
  | _, .app f _ => by simp only [spineIdx, spineConst]; exact spineIdx_eq f
  | _, .const _ _ => rfl
  | _, .var _ | _, .sort _ | _, .lam _ _ | _, .forallE _ _ | _, .letE _ _ _
  | _, .ind _ _ _ _ _ | _, .ctor _ _ _ _ _ _ _ | _, .recr _ _ _ _ _ _ _ _ _
  | _, .quot _ _ _ _ | _, .quotMk _ _ _ _ _ | _, .quotLift _ _ _ _ _ _ _ _ _
  | _, .quotInd _ _ _ _ _ _ _ => rfl

theorem spineIdx_instL {ℓ ℓ' : Nat} (σ : Param ℓ → Level ℓ') : ∀ {n : Nat} (e : Expr ζ ℓ n),
    spineIdx (e{σ}) = spineIdx e
  | _, .app f a => by
    rw [Expr.instL_app]
    simp only [spineIdx]
    exact spineIdx_instL σ f
  | _, .const _ _ => rfl
  | _, .var _ | _, .sort _ | _, .lam _ _ | _, .forallE _ _ | _, .letE _ _ _
  | _, .ind _ _ _ _ _ | _, .ctor _ _ _ _ _ _ _ | _, .recr _ _ _ _ _ _ _ _ _
  | _, .quot _ _ _ _ | _, .quotMk _ _ _ _ _ | _, .quotLift _ _ _ _ _ _ _ _ _
  | _, .quotInd _ _ _ _ _ _ _ => rfl

theorem VarHead.instL {ℓ ℓ' : Nat} (σ : Param ℓ → Level ℓ') :
    ∀ {n : Nat} {x : Expr ζ ℓ n}, VarHead x → VarHead (x{σ})
  | _, .var _, _ => trivial
  | _, .app f _, h => by
    rw [Expr.instL_app]
    exact VarHead.instL σ (x := f) h

/-- A spine headed by an opaque constant is a weak-head neutral. -/
theorem isNeX_of_spineIdx {E : Env ζ} {ℓ : Nat} :
    ∀ {n : Nat} {x : Expr ζ ℓ n} {i : Nat}, spineIdx x = some (.opaque, i) → IsNeX E x
  | _, .app f _, i, h => .app _ (isNeX_of_spineIdx (x := f) (i := i) h)
  | _, .const (kind := k) η ls, i, h => by
    simp only [spineIdx, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact .opaque η ls
  | _, .var _, _, h | _, .sort _, _, h | _, .lam _ _, _, h | _, .forallE _ _, _, h
  | _, .letE _ _ _, _, h | _, .ind _ _ _ _ _, _, h | _, .ctor _ _ _ _ _ _ _, _, h
  | _, .recr _ _ _ _ _ _ _ _ _, _, h | _, .quot _ _ _ _, _, h | _, .quotMk _ _ _ _ _, _, h
  | _, .quotLift _ _ _ _ _ _ _ _ _, _, h | _, .quotInd _ _ _ _ _ _ _, _, h => by
    simp [spineIdx] at h

/-- A free-variable spine or a spine headed by an opaque constant. -/
def NeutralSpine {ℓ n : Nat} (x : Expr ζ ℓ n) : Prop := VarHead x ∨ ∃ i, spineIdx x = some (.opaque, i)

theorem NeutralSpine.instL {ℓ ℓ' n : Nat} (σ : Param ℓ → Level ℓ') {x : Expr ζ ℓ n} (h : NeutralSpine x) :
    NeutralSpine (x{σ}) := by
  rcases h with h | ⟨i, h⟩
  · exact .inl (h.instL σ)
  · exact .inr ⟨i, by rw [spineIdx_instL]; exact h⟩

theorem NeutralSpine.isNeX {E : Env ζ} {ℓ n : Nat} {x : Expr ζ ℓ n} (h : NeutralSpine x) : IsNeX E x := by
  rcases h with h | ⟨i, h⟩
  · exact h.isNeX
  · exact isNeX_of_spineIdx h

section
variable {E : Env ζ} (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRecrValid E)
  (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
include hE hN hR hns

/-- **Neutral spines with different heads are not convertible at any level context**, at a type
that is not a proposition: instantiate every parameter at `1` and use `neutral_const_apart`. -/
theorem neutral_apart_inst {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {x y A : Expr ζ ℓ n}
    (hx : NeutralSpine x) (hy : NeutralSpine y) (hc : spineIdx x ≠ spineIdx y) (h : E[Γ] ⊢ x ≡ y : A)
    (hnp : ¬ E[Γ] ⊢ A : .prop) : False := by
  obtain ⟨l, hA⟩ := Defeq.regular h
  have hl : l ≠ .zero := by
    rintro rfl
    exact hnp hA
  have h' := h.instLevel (oneL ℓ)
  have hA' := hA.instLevel (oneL ℓ)
  refine neutral_const_apart hE hN hR hns (hΓ.instLevel (oneL ℓ)) (hx.instL _).isNeX
    (hy.instL _).isNeX ?_ hA' (instL_oneL_ne_zero hl) h'
  intro he
  apply hc
  rw [← spineIdx_instL (oneL ℓ) x, ← spineIdx_instL (oneL ℓ) y, spineIdx_eq, spineIdx_eq, he]

end

/-! ## Rigid constants at `ofNames ks` -/

section
variable {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env} (hE : EnvWF E) (hN : NFASigs ζ)
  (hR : IndRecrValid E)
  (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
  (hF : Faithful B env)
include hE hN hR hns hF

omit hE hR hns in
theorem neSpine_of_constSpine {lps : LvCtx} {d : Nat} {a : CExpr} {c : ConLeche.Name}
    (ha : ConstSpine c a) (hc : RigidC env c) {x : Expr ζ lps.ℓ d}
    (hx : TrX B lps d d a x) : IsNeX E x ∧ ∃ i, spineIdx x = some (.opaque, i) ∧
      ∃ h, B.const c = some h ∧ headCode h = .const .opaque i := by
  obtain ⟨h, hB⟩ := trX_constSpine_bound hx ha
  obtain ⟨i, hi⟩ := faithful_rigid_code hF hN hB hc
  obtain ⟨hne, nl, η, ls, hsx, hix⟩ := trX_constSpine (E := E) hB hi hx ha
  exact ⟨hne, i, by rw [spineIdx_eq, hsx, ← hix]; rfl, h, hB, hi⟩

/-- **`spines_apart_closed` at every level context `ofNames ks`.** -/
theorem spines_apart_param {ks : List ConLeche.Name} {d : Nat} {a b : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} (hΓ : E[Γ] ⊢ ok)
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d} (hab : SpinesApart env a b)
    (hx : TrX B (.ofNames ks) d d a x) (hy : TrX B (.ofNames ks) d d b y)
    (hxy : E[Γ] ⊢ x ≡ y : A) (hnp : ¬ E[Γ] ⊢ A : .prop) : False := by
  have key : ∀ {a b : CExpr} {x y : Expr ζ (LvCtx.ofNames ks).ℓ d} {c : ConLeche.Name},
      ConstSpine c a → RigidC env c →
      (FvarSpine b ∨ ∃ c', c' ≠ c ∧ ConstSpine c' b ∧ RigidC env c') →
      TrX B (.ofNames ks) d d a x → TrX B (.ofNames ks) d d b y →
      NeutralSpine x ∧ NeutralSpine y ∧ spineIdx x ≠ spineIdx y := by
    intro a b x y c ha hc hb hx hy
    obtain ⟨-, i, hix, h, hB, hi⟩ := neSpine_of_constSpine (E := E) hN hF ha hc hx
    rcases hb with hfb | ⟨c', hne, hb, hc'⟩
    · have hv := trX_varHead hy hfb
      have hn : spineIdx y = none := by rw [spineIdx_eq, hv.spineConst]; rfl
      exact ⟨.inr ⟨i, hix⟩, .inl hv, by rw [hix, hn]; exact Option.some_ne_none _⟩
    · obtain ⟨-, i', hiy, h', hB', hi'⟩ := neSpine_of_constSpine (E := E) hN hF hb hc' hy
      refine ⟨.inr ⟨i, hix⟩, .inr ⟨i', hiy⟩, ?_⟩
      rw [hix, hiy]
      intro he
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at he
      subst he
      exact hF.inj hB hB' (Ne.symm hne) (hi.trans hi'.symm)
  rcases hab with ⟨c, ha, hc, hb⟩ | ⟨c, hb, hc, ha⟩
  · obtain ⟨h1, h2, h3⟩ := key ha hc hb hx hy
    exact neutral_apart_inst hE hN hR hns hΓ h1 h2 h3 hxy hnp
  · obtain ⟨h1, h2, h3⟩ := key hb hc ha hy hx
    exact neutral_apart_inst hE hN hR hns hΓ h1 h2 h3 hxy.symm hnp

/-- **The constant-head step for rigid constants at every level context `ofNames ks`**, over
faithful bindings. -/
theorem constInj_param_rigid {ks : List ConLeche.Name} {d : Nat} {c c' : ConLeche.Name}
    {us us' : List ConLeche.Level} {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d} (hΓ : CtxOK E B (.ofNames ks) Γ tys)
    (hx : TrX B (.ofNames ks) d d (.const c us) x) (hy : TrX B (.ofNames ks) d d (.const c' us') y)
    (hcc : c ≠ c') (hc : RigidC env c) (hc' : RigidC env c') (hxy : E[Γ] ⊢ x ≡ y : A)
    (hnp : ¬ E[Γ] ⊢ A : .prop) : False :=
  spines_apart_param hE hN hR hns hF hΓ.wf
    (.inl ⟨c, show ConstSpine c (.const c us) from rfl, hc,
      .inr ⟨c', Ne.symm hcc, show ConstSpine c' (.const c' us') from rfl, hc'⟩⟩) hx hy hxy hnp

end

/-- **The open steps at a level context `ofNames ks` over faithful bindings, without the rigid
constant heads and the spines `SpinesApart` separates**: `NeqStepsP` with `constInj` restricted
to pairs with a non-rigid constant and `otherConvP` to spines not separated. -/
structure NeqStepsPP (E : Env ζ) (B : CBinds ζ) (ks : List ConLeche.Name) (env : ConLeche.Env) :
    Prop where
  neInj : ∀ {d : Nat} {w tw : CExpr} {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d}, CtxOK E B (LvCtx.ofNames ks) Γ tys → FvTys tys d w →
    TrX B (LvCtx.ofNames ks) d d w x →
    ConLeche.RulesG.Infer env .io d w tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    VarHead x → VarHead y → E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop →
      (∃ v, x = .var v ∧ y = .var v) ∨
      ∃ (f₁ a₁ f₂ a₂ T T' : Expr ζ (LvCtx.ofNames ks).ℓ d), x = .app f₁ a₁ ∧ y = .app f₂ a₂ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : T ∧ E[Γ] ⊢ a₁ ≡ a₂ : T'
  constInjInd : ∀ {d : Nat} {c c' : ConLeche.Name} {us us' : List ConLeche.Level} {tw : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d},
    CtxOK E B (.ofNames ks) Γ tys → TrX B (.ofNames ks) d d (.const c us) x →
    TrX B (.ofNames ks) d d (.const c' us') y → c ≠ c' →
    ConLeche.unfoldDefinition env (.const c us) = none →
    ConLeche.unfoldDefinition env (.const c' us') = none →
    ¬ (RigidC env c ∧ RigidC env c') →
    ConLeche.RulesG.Infer env .io d (.const c us) tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop → False
  constLvInj : ∀ {d : Nat} {c : ConLeche.Name} {us us' : List ConLeche.Level} {h : CHead ζ}
    {ls ls' : Fin h.nl → Level (LvCtx.ofNames ks).ℓ} {tw : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr} {A : Expr ζ (LvCtx.ofNames ks).ℓ d},
    CtxOK E B (.ofNames ks) Γ tys → B.const c = some h →
    TrLs (.ofNames ks) us h.nl = some ls → TrLs (.ofNames ks) us' h.nl = some ls' → ls ≠ ls' →
    ConLeche.unfoldDefinition env (.const c us) = none →
    ConLeche.RulesG.Infer env .io d (.const c us) tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    E[Γ] ⊢ (h.term ls).wkClosed ≡ (h.term ls').wkClosed : A → ¬ E[Γ] ⊢ A : .prop → False
  otherConvPP : ∀ {d : Nat} {a b wa wb : CExpr} {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d},
    ConLeche.whnf .verified false env d a = .ok wa →
    ConLeche.whnf .verified false env d b = .ok wb →
    BridgePair E B (LvCtx.ofNames ks) Γ tys wa wb x y A → E[Γ] ⊢ x ≡ y : A →
    ¬ E[Γ] ⊢ A : .prop → ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb) →
    ¬ (ConstHead wa ∧ ConstHead wb) → ¬ SpinesApart env wa wb →
    ¬ IsLam wa → ¬ IsLam wb → ConLeche.RulesG.DefEq env d wa wb

/-- `NeqStepsPP` is weaker than `NeqStepsP`, so run 2's witnesses of `NeqStepsP`'s fields are
witnesses of its fields. -/
theorem neqStepsPP_of_neqStepsP {E : Env ζ} {B : CBinds ζ} {ks : List ConLeche.Name}
    {env : ConLeche.Env} (hS : NeqStepsP E B ks env) : NeqStepsPP E B ks env where
  neInj := hS.neInj
  constInjInd hΓ hx hy hcc hu hu' _ hI hU hxy hnp := hS.constInj hΓ hx hy hcc hu hu' hI hU hxy hnp
  constLvInj := hS.constLvInj
  otherConvPP hwa hwb hp hxy hnp hsp hne hnc _ hna hnb :=
    hS.otherConvP hwa hwb hp hxy hnp hsp hne hnc hna hnb

section
variable {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env} (hE : EnvWF E) (hN : NFASigs ζ)
  (hR : IndRecrValid E)
  (hns : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) s c, ¬ (E.get η).block.IsStructure s c)
  (hF : Faithful B env)
include hE hN hR hns hF

/-- **`NeqStepsP` at `ofNames ks` from the narrower steps `NeqStepsPP`**, over faithful bindings
and an environment without structures, given the open recursor steps. -/
theorem neqStepsP_param {ks : List ConLeche.Name} (hS : NeqStepsPP E B ks env) :
    NeqStepsP E B ks env where
  neInj := hS.neInj
  constInj {d c c' us us' tw Γ tys x y A} hΓ hx hy hcc hu hu' hI hU hxy hnp := by
    by_cases hr : RigidC env c ∧ RigidC env c'
    · exact constInj_param_rigid hE hN hR hns hF hΓ hx hy hcc hr.1 hr.2 hxy hnp
    · exact hS.constInjInd hΓ hx hy hcc hu hu' hr hI hU hxy hnp
  constLvInj := hS.constLvInj
  otherConvP {d a b wa wb Γ tys x y A} hwa hwb hp hxy hnp hsp hne hnc hna hnb := by
    by_cases hab : SpinesApart env wa wb
    · exact (spines_apart_param hE hN hR hns hF hp.ctx.wf hab hp.tra hp.trb hxy hnp).elim
    · exact hS.otherConvPP hwa hwb hp hxy hnp hsp hne hnc hab hna hnb

/-- **The `false` direction at a level context `ofNames ks` over faithful bindings from
`NeqStepsPP`**: a `false` run with a refutation derivation without `imax` (`AlgNeqP`) refutes the
conversion at every type. -/
theorem isDefEqCore_false_sound_paramPP {ks : List ConLeche.Name}
    (hEC : EnvCorr E B (.ofNames ks) env) (hO : Open E B (.ofNames ks) env)
    (hS : NeqStepsPP E B ks env) {d : Nat} {a b : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d} (hp : BridgePair E B (.ofNames ks) Γ tys a b x y A)
    (hD : AlgNeqP env d a b) : ∀ A', ¬ E[Γ] ⊢ x ≡ y : A' :=
  isDefEqCore_false_sound_param hEC hO (neqStepsP_param hE hN hR hns hF hS) hp hD

end

end NaturalModel.Norm
