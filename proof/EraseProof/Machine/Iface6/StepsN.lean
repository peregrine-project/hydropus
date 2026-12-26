import EraseProof.Machine.Iface4.AxResN
import EraseProof.Machine.Iface4.CasesNP
import EraseProof.Machine.Iface4.LitN

/-!
# The induction that combines the steps of the traversal

The specification `ExprSpecN` of `visitExpr` quantifies over every context and every start state.
Not all steps can be proved from it: the application and constant steps ask that a fix-variable
head be applied at the definition's own levels, and the `Nat.casesOn` step asks a predicate of the
start state and fix variables (`NatR`). The induction hypothesis is therefore restricted to the
traversal's contexts and states:

* `FixUs tc lps e`: every fix-variable occurrence of `e` is at the levels `lps`;
* `ExprSpecNR R Q fuel e`: `ExprSpecN` for terms of a fragment `Q`, in contexts with `FixUs`,
  from start states with a predicate `R` of the state and the context's fix variables;
* `MutualSpecNR R fuel c`: `MutualSpecN` from start states with `R`, for constants of the closure
  that are no theorem and no recognized `casesOn`;
* `StepsNR`: the steps, one field per construct of `visitExpr`, from the induction hypothesis
  `StepIHNR` at the fuel below;
* `exprSpecNR_succ` (the dispatch, `exprSpecNR_appLike` by the head of an application),
  `stepIHNR_of_stepsNR` (the induction);
* `exprSpecNR_fail`, `exprSpecNR_mdata`, `exprSpecNR_fvar`, `exprSpecNR_lam`: the steps for the
  rejected terms, metadata, free variables and λs.

`erasePureD_travMR_of_exprSpecNR` (`Iface6/TravNR.lean`) derives the erasure of the whole program
from `ExprSpecNR` at `travFuel` on the main term.

Counterpart: MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), one case per term
constructor.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas TravFrame

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The fix-variable occurrences of a term are at the definition's own levels**: every occurrence
of a constant that `tc` binds as a fix variable is at the level parameters `lps`. -/
def FixUs (tc : TravCtx) (lps : List Name) (e : Lean.Expr) : Prop :=
  ∀ d us y, OccursAt d us e → (tc.fixvars.bind fun m => m[d]?) = some y → us = lps.map .param

/-- **`ExprSpecN` restricted to the traversal's contexts and states**: for a term of the fragment
`Q`, in a context with `FixUs`, from a start state with `StateOKMX` and the predicate `R` of the
state and the context's fix variables. -/
def ExprSpecNR (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop)
    (Q : Lean.Expr → Prop) (fuel : Nat) (e : Lean.Expr) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃tc : TravCtx⦄ ⦃t : Metalean.Expr ζ lps.length n⦄, Q e → FixUs tc lps e →
    TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
  ∀ ⦃st : ErasureState⦄ ⦃ps : PureState⦄ ⦃r : LBTerm⦄ ⦃st' : ErasureState⦄ ⦃ps' : PureState⦄,
    Steps.CtxOK E B lps Γ Δ cfg tc ps → StateOKMX E B (evalEnvOf view cfg decls) st →
    R st tc.fixvars →
    (visitExpr (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next

/-- **`MutualSpecN` restricted to the traversal's states**, for a constant of the closure that is
no theorem and no recognized `casesOn` and that emits a declaration. -/
def MutualSpecNR (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop)
    (fuel : Nat) (c : Name) : Prop :=
  ∀ ⦃st : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps : PureState⦄ ⦃st' : ErasureState⦄ ⦃ps' : PureState⦄,
    tc.config = cfg → (∀ v, findDecl decls c ≠ some (.thmInfo v)) → casesInfo? decls c = none →
    (∃ ci, findDecl decls c = some ci ∧
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)) →
    StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars → st.constants[c]? = none →
    (visitMutual (m := PureM) fuel c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
    StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ ∃ kn, st'.constants[c]? = some kn

/-- The induction hypothesis at the fuels up to `fuel`. -/
structure StepIHNR (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop)
    (Q : Lean.Expr → Prop) (fuel : Nat) : Prop where
  expr : ∀ m ≤ fuel, ∀ e, ExprSpecNR E B view cfg decls R Q m e
  mutDecl : ∀ m ≤ fuel, ∀ c, MutualSpecNR E B view cfg decls R m c

/-- **The steps of the induction at the corrected relations**, one per construct of `visitExpr`:
each from the induction hypothesis at the fuel below. The steps for the rejected terms, metadata,
free variables and λs are no fields, since they are proved in this file (`exprSpecNR_fail`,
`exprSpecNR_mdata`, `exprSpecNR_fvar`, `exprSpecNR_lam`, `exprSpecNR_lam_one`). -/
structure StepsNR (E : Metalean.Env ζ) (B : Binds ζ) (decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig)
    (R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop) (Q : Lean.Expr → Prop) :
    Prop where
  mdataQ : ∀ {d e}, Q (.mdata d e) → Q e
  lamQ : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
    Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y))
  letE : ∀ {fuel x T v b nd}, StepIHNR E B view cfg decls R Q fuel →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) (.letE x T v b nd)
  lit : ∀ {fuel l}, StepIHNR E B view cfg decls R Q fuel →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) (.lit l)
  proj : ∀ {fuel s i b}, StepIHNR E B view cfg decls R Q fuel →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) (.proj s i b)
  plain : ∀ {fuel : Nat} {e : Lean.Expr}, StepIHNR E B view cfg decls R Q fuel →
    (e.isApp || e.isConst) = true →
    (∀ c us, e.getAppFn = .const c us →
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e
  ctor : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat},
    StepIHNR E B view cfg decls R Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = some k →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e
  cases : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo},
    StepIHNR E B view cfg decls R Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = some ci →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e
  quot : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal},
    StepIHNR E B view cfg decls R Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.quotInfo qv) → (quotEvalArity qv.kind).isSome →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e
  recr : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal},
    StepIHNR E B view cfg decls R Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.recInfo rv) →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e
  mutDeclStep : ∀ {fuel c}, StepIHNR E B view cfg decls R Q fuel →
    MutualSpecNR E B view cfg decls R (fuel + 1) c

/-- `ExprSpecN` gives `ExprSpecNR` (the restriction). -/
theorem ExprSpecN.toR {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    {Q : Lean.Expr → Prop} {fuel : Nat} {e : Lean.Expr}
    (h : ExprSpecN E B view cfg decls fuel e) : ExprSpecNR E B view cfg decls R Q fuel e :=
  fun _ _ _ _ _ _ _ _ he ht _ _ _ _ _ hctx hok _ hrun => h he ht hctx hok hrun

/-- **The rejected terms at the restricted hypothesis**, from `exprSpecN_fail`. -/
theorem exprSpecNR_fail (hG : CoreEnvM E B P decls view cfg)
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop} {Q : Lean.Expr → Prop}
    {fuel : Nat} {e : Lean.Expr} (hk : (e.isBVar || e.isSort || e.isForall || e.isMVar) = true) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e :=
  ExprSpecN.toR (exprSpecN_fail hG hk)

/-- **The `mdata` step at the restricted hypothesis**: the body is in
the same context and state; its fix-variable occurrences are those of the term. -/
theorem exprSpecNR_mdata (hG : CoreEnvM E B P decls view cfg)
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop} {Q : Lean.Expr → Prop}
    (hQ : ∀ {d e}, Q (.mdata d e) → Q e) {k : Nat}
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q k e) {d : MData} {e : Lean.Expr} :
    ExprSpecNR E B view cfg decls R Q (k + 1) (.mdata d e) := by
  intro lps n Γ Δ tc t hq hfx he ht st ps r st' ps' hctx hok hR hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  obtain ⟨her, hdeps, hok', hx, hn⟩ := ih e (hQ hq) (fun d' us y ho hy => hfx d' us y ho hy)
    (trM_mdata_inv he) ht hctx hok hR hrun
  exact ⟨.mdata her, hdeps, hok', hx, hn⟩

/-- **The free-variable step at the restricted hypothesis**. Counterpart: MetaRocq's rules
`erases_tRel` and `erases_tVar` (`MR E/Extract.v`). -/
theorem exprSpecNR_fvar (hG : CoreEnvM E B P decls view cfg)
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop} {Q : Lean.Expr → Prop}
    {fuel : Nat} {x : FVarId} : ExprSpecNR E B view cfg decls R Q (fuel + 1) (.fvar x) := by
  intro lps n Γ Δ tc t _ _ he ht st ps r st' ps' hctx hok _ hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  cases hrun
  exact ⟨.fvar, .fvar, hok, LenvExt.refl, Nat.le_refl _⟩

/-- **The λ step at the restricted hypothesis**: the opened body is in the
context extended by the fresh local, whose fix variables are those of the context, so its
fix-variable occurrences (`occursAt_inst_fvar`) and the state predicate carry over.
Counterpart: the `tLambda` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem exprSpecNR_lam (hG : CoreEnvM E B P decls view cfg)
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop} {Q : Lean.Expr → Prop}
    (hQ : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
      Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y)))
    {k : Nat} (ih : ∀ e, ExprSpecNR E B view cfg decls R Q k e) {x : Name} {A b : Lean.Expr}
    {bi : BinderInfo} : ExprSpecNR E B view cfg decls R Q (k + 2) (.lam x A b bi) := by
  intro lps n Γ Δ tc t hq hfx he ht st ps r st' ps' hctx hok hR hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  rw [visitLambda] at hrun
  simp only [lambdaMonocular, withLocalDecl] at hrun
  rw [runPure_bind, fresh_run, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_withReader, runPure_bind] at hrun
  obtain ⟨⟨⟨r₀, st₁⟩, ps₁⟩, hbody, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hrun
  rw [mkLambda_run (l := ⟨pureFVar ps.next, x, A, none⟩) rfl rfl] at hrun
  cases hrun
  obtain ⟨A', b', rfl, hA, hb⟩ := trM_lam_inv he
  obtain ⟨T, hT⟩ := ht
  obtain ⟨tb', hA', hb', -⟩ := Metalean.Defeq.lam_inv hT
  have hxΔ := hctx.freshNext
  have hctx' := hctx.pushFVar (nm := x) hA hA' (tc.lctx.mkLocalDecl (pureFVar ps.next) x A bi)
  have hbody' := TrM.inst_fvar hxΔ hb
  obtain ⟨her, hdeps, hok', hx', hn'⟩ :=
    (fun h => ih _ (hQ hq) h hbody' ⟨_, hb'⟩ hctx' hok hR hbody)
      (fun d us y ho hy => hfx d us y ((occursAt_inst_fvar b 0).1 ho) hy)
  have hfv : FVarsIn (· ≠ pureFVar ps.next) b := by
    have h := (TrM.fvarsIn (TrM.lam (x := x) (bi := bi) hA hb)).2
    refine fvarsIn_mono (fun y hy hyx => ?_) h
    subst hyx
    simp [hxΔ] at hy
  have hcl : closedn 0 r₀ = true := by
    have := ErasesM.closed hbody' her.toM
    rwa [countP_none hctx'.nobv] at this
  exact ⟨.lam hA hA' (ErasesMR.abstract hG.prog hG.sub hxΔ hfv hcl her),
    .lambda (ErasesDepsMR.toBvar hdeps 0), hok', hx', Nat.le_trans (Nat.le_succ _) hn'⟩

/-- **The λ at fuel `1`**: the body would be visited at fuel `0`; a successful run is the oracle's
`□`. -/
theorem exprSpecNR_lam_one (hG : CoreEnvM E B P decls view cfg)
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop} {Q : Lean.Expr → Prop}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} :
    ExprSpecNR E B view cfg decls R Q 1 (.lam x A b bi) := by
  intro lps n Γ Δ tc t _ _ he ht st ps r st' ps' hctx hok _ hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  rw [visitLambda] at hrun
  cases hrun

/-- An application or a constant, by its head. -/
theorem exprSpecNR_appLike {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    {Q : Lean.Expr → Prop} (h : StepsNR E B decls view cfg R Q) {fuel : Nat}
    (ih : StepIHNR E B view cfg decls R Q fuel) {e : Lean.Expr} (hae : (e.isApp || e.isConst) = true) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  by_cases hc : ∃ c us, e.getAppFn = .const c us
  · obtain ⟨c, us, hc⟩ := hc
    cases hci : casesInfo? decls c with
    | some ci => exact h.cases ih hc hci
    | none =>
      cases hca : ctorArity? decls c with
      | some k => exact h.ctor ih hc hci hca
      | none =>
        by_cases hq : ∃ qv, findDecl decls c = some (.quotInfo qv) ∧ (quotEvalArity qv.kind).isSome
        · obtain ⟨qv, hqv, hs⟩ := hq
          exact h.quot ih hc hci hca hqv hs
        by_cases hr : ∃ rv, findDecl decls c = some (.recInfo rv)
        · obtain ⟨rv, hrv⟩ := hr
          exact h.recr ih hc hci hca hrv
        refine h.plain ih hae fun c' us' h' => ?_
        rw [hc] at h'
        cases h'
        refine ⟨hci, hca, fun qv hqv => ?_, fun rv hrv => hr ⟨rv, hrv⟩⟩
        cases hk : quotEvalArity qv.kind with
        | none => rfl
        | some _ => exact absurd ⟨qv, hqv, by rw [hk]; rfl⟩ hq
  · exact h.plain ih hae fun c us h' => absurd ⟨c, us, h'⟩ hc

/-- **`ExprSpecNR` at `fuel + 1`, case by case over `visitExpr`**. -/
theorem exprSpecNR_succ {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    {Q : Lean.Expr → Prop} (h : StepsNR E B decls view cfg R Q)
    (hG : CoreEnvM E B P decls view cfg) {fuel : Nat} (ih : StepIHNR E B view cfg decls R Q fuel) :
    ∀ e, ExprSpecNR E B view cfg decls R Q (fuel + 1) e
  | .bvar _ => exprSpecNR_fail hG rfl
  | .sort _ => exprSpecNR_fail hG rfl
  | .forallE .. => exprSpecNR_fail hG rfl
  | .mvar _ => exprSpecNR_fail hG rfl
  | .fvar _ => exprSpecNR_fvar hG
  | .mdata .. => exprSpecNR_mdata hG h.mdataQ (ih.expr fuel le_rfl)
  | .lam .. => match fuel, ih with
    | 0, _ => exprSpecNR_lam_one hG
    | k + 1, ih => exprSpecNR_lam hG h.lamQ (ih.expr k (by omega))
  | .letE .. => h.letE ih
  | .lit _ => h.lit ih
  | .proj .. => h.proj ih
  | .app .. => exprSpecNR_appLike h ih rfl
  | .const .. => exprSpecNR_appLike h ih rfl

/-- **The induction at the corrected relations under `R`**:
the steps give the specification at every fuel. -/
theorem stepIHNR_of_stepsNR {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    {Q : Lean.Expr → Prop} (h : StepsNR E B decls view cfg R Q)
    (hG : CoreEnvM E B P decls view cfg) : ∀ fuel, StepIHNR E B view cfg decls R Q fuel
  | 0 => by
    refine ⟨fun m hm e => ?_, fun m hm c => ?_⟩
    · obtain rfl := Nat.le_zero.1 hm
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun
      rw [visitExpr] at hrun; cases hrun
    · obtain rfl := Nat.le_zero.1 hm
      intro _ _ _ _ _ _ _ _ _ _ _ _ hrun
      rw [visitMutual] at hrun; cases hrun
  | fuel + 1 =>
    have ih := stepIHNR_of_stepsNR h hG fuel
    ⟨fun m hm e => (Nat.lt_or_eq_of_le hm).elim (fun hm => ih.expr m (by omega) e)
        (fun hm => hm ▸ exprSpecNR_succ h hG ih e),
      fun m hm c => (Nat.lt_or_eq_of_le hm).elim (fun hm => ih.mutDecl m (by omega) c)
        (fun hm => hm ▸ h.mutDeclStep ih)⟩

/-- **A witness of `StepsNR`**: the empty fragment over the empty closure (every field is
vacuous: no term is in the fragment, no constant in the closure). -/
theorem stepsNR_empty {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop} :
    StepsNR E B List.nil view cfg R (fun _ => False) where
  mdataQ h := h
  lamQ h := h
  letE _ := fun _ _ _ _ _ _ hq => hq.elim
  lit _ := fun _ _ _ _ _ _ hq => hq.elim
  proj _ := fun _ _ _ _ _ _ hq => hq.elim
  plain _ _ _ := fun _ _ _ _ _ _ hq => hq.elim
  ctor _ _ _ _ := fun _ _ _ _ _ _ hq => hq.elim
  cases _ _ _ := fun _ _ _ _ _ _ hq => hq.elim
  quot _ _ _ _ hf _ := by cases hf
  recr _ _ _ _ hf := by cases hf
  mutDeclStep _ := fun _ _ _ _ _ _ _ _ ⟨_, hci, _⟩ => by cases hci

end EraseProof.Machine.Iface6
