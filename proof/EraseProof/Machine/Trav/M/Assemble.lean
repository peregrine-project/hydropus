import EraseProof.Machine.Trav.M.App
import EraseProof.Machine.Trav.M.Lam

/-!
# The assembly of the `.machine` induction

The induction for the specification of the traversal of expressions, after the one of `Core/StepsB.lean`. `StepsM` holds the closure conditions of the fragment test `Q` and the steps of
the cases not proved in `Trav/M/` (the open steps): `letE` (the frame lemma), the spines with a
special head (constructors with `Nat.zero`/`Nat.succ`, recognized `casesOn` with `casesNat`,
quotient constants, recursors with `natRec`), `visitMutual`. The steps proved in `Trav/M/` are
used for the other cases: `□`, failing terms, `fvar`, `mdata`, `lam`, `lit`, `proj`, and the plain
application and constant (`visitExprM_app_step`, `visitExprM_const_step`).
`erasePureD_erasesM_of_stepsM'`: the conjuncts `ErasesM`, `ErasesDepsM`, `LenvClosed` of
`erasePureD_erasesM_statement'` from the open steps.

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`), by induction over `erase`
(`MR E/ErasureFunction.v:989`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

/-- **The open steps of the `.machine` induction**, with the closure conditions of the fragment
test `Q` (to the body of metadata, of a λ opened with a free variable, of a projection, to the
head and arguments of an application) and the premises of the large-literal case (`litSplit`,
used by the literal step). The open steps: `letE`, the spines with a special head (`ctor`, `cases`,
`quot`, `recr`), and `visitMutual` (`mutDeclStep`). -/
structure StepsM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) :
    Prop where
  machine : cfg.nat = .machine
  mdataQ : ∀ {d e}, Q (.mdata d e) → Q e
  lamQ : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
    Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y))
  projQ : ∀ {s i b}, Q (.proj s i b) → Q b
  appQ : ∀ f a, Q (.app f a) → Q f ∧ Q a
  litSplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
    {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
    TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
    (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
    (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
      ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T
  letE : ∀ {fuel x T v b nd}, StepIHM E B view cfg decls Q fuel →
    ExprSpecM E B view cfg decls Q (fuel + 1) (.letE x T v b nd)
  ctor : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat},
    StepIHM E B view cfg decls Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = some k →
    ExprSpecM E B view cfg decls Q (fuel + 1) e
  cases : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo},
    StepIHM E B view cfg decls Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = some ci →
    ExprSpecM E B view cfg decls Q (fuel + 1) e
  quot : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal},
    StepIHM E B view cfg decls Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.quotInfo qv) → (quotEvalArity qv.kind).isSome →
    ExprSpecM E B view cfg decls Q (fuel + 1) e
  recr : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal},
    StepIHM E B view cfg decls Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.recInfo rv) →
    ExprSpecM E B view cfg decls Q (fuel + 1) e
  mutDeclStep : ∀ {fuel c}, StepIHM E B view cfg decls Q fuel →
    MutualSpecM E B view cfg decls (fuel + 1) c

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- An application or a constant, by its head. -/
theorem exprSpecM_appLike (h : StepsM E B decls view cfg Q) {fuel : Nat}
    (ih : StepIHM E B view cfg decls Q fuel) {e : Lean.Expr}
    (hplain : (∀ c us, e.getAppFn = .const c us →
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      ExprSpecM E B view cfg decls Q (fuel + 1) e) :
    ExprSpecM E B view cfg decls Q (fuel + 1) e := by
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
        refine hplain fun c' us' h' => ?_
        rw [hc] at h'
        cases h'
        refine ⟨hci, hca, fun qv hqv => ?_, fun rv hrv => hr ⟨rv, hrv⟩⟩
        cases hk : quotEvalArity qv.kind with
        | none => rfl
        | some _ => exact absurd ⟨qv, hqv, by rw [hk]; rfl⟩ hq
  · exact hplain fun c us h' => absurd ⟨c, us, h'⟩ hc

/-- The specification of the traversal of expressions at `fuel + 1`, case by case over `visitExpr`. -/
theorem exprSpecM_succ (h : StepsM E B decls view cfg Q) (hG : CoreEnvM E B P decls view cfg)
    {fuel : Nat} (ih : StepIHM E B view cfg decls Q fuel) :
    ∀ e, ExprSpecM E B view cfg decls Q (fuel + 1) e
  | .bvar _ => visitExprM_fail_step hG rfl
  | .sort _ => visitExprM_fail_step hG rfl
  | .forallE .. => visitExprM_fail_step hG rfl
  | .mvar _ => visitExprM_fail_step hG rfl
  | .fvar _ => visitExprM_fvar_step hG
  | .mdata .. => visitExprM_mdata_step hG h.mdataQ ih
  | .lam .. => visitExprM_lam_step hG h.lamQ ih
  | .letE .. => h.letE ih
  | .lit _ => visitExprM_lit_step hG h.machine h.litSplit ih
  | .proj .. => visitExprM_proj_step hG h.projQ ih
  | .app .. => exprSpecM_appLike h ih fun hp => visitExprM_app_step hG h.appQ ih hp
  | .const c us => exprSpecM_appLike h ih fun hp => visitExprM_const_step hG h.appQ ih (hp c us rfl)

/-- **The induction at `.machine`**: from the open steps, the induction hypothesis holds at every
fuel. -/
theorem stepIHM_of_stepsM (h : StepsM E B decls view cfg Q) (hG : CoreEnvM E B P decls view cfg) :
    ∀ fuel, StepIHM E B view cfg decls Q fuel
  | 0 => by
    refine ⟨fun m hm e => ?_, fun m hm c => ?_⟩
    · obtain rfl := Nat.le_zero.1 hm
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun
      rw [visitExpr] at hrun; cases hrun
    · obtain rfl := Nat.le_zero.1 hm
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun
      rw [visitMutual] at hrun; cases hrun
  | fuel + 1 =>
    have ih := stepIHM_of_stepsM h hG fuel
    ⟨fun m hm e => (Nat.lt_or_eq_of_le hm).elim (fun hm => ih.expr m (by omega) e)
        (fun hm => hm ▸ exprSpecM_succ h hG ih e),
      fun m hm c => (Nat.lt_or_eq_of_le hm).elim (fun hm => ih.mutDecl m (by omega) c)
        (fun hm => hm ▸ h.mutDeclStep ih)⟩

/-- **`erasePureD` at `.machine` from the open steps**: the conjuncts `ErasesM`, `ErasesDepsM`,
`LenvClosed` of `erasePureD_erasesM_statement'` for a term that passes the fragment test `Q`,
given the open steps (`StepsM`), the invariant after `declareNatMachineDeps` (`hdecl`, the
`.machine` counterpart of `declare_ok`), the closure's names as a scope and the term's constants
in the closure. -/
theorem erasePureD_erasesM_of_stepsM (h : StepsM E B decls view cfg Q)
    (hG : CoreEnvM E B P decls view cfg) {lps : List Name} {e : Lean.Expr} {p : Program}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hdecl : ∀ u s ps', (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg }
      ⟨decls, view⟩ {} = .ok ((u, s), ps') → StateOKM E B (evalEnvOf view cfg decls) s)
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv := by
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg
      { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  obtain ⟨her, hdeps, hgr⟩ := (stepIHM_of_stepsM h hG travFuel).expr travFuel (Nat.le_refl _) e
    hctx hsc (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    hQ (hdecl _ _ _ hd) he hty hvis
  exact ⟨_, _, rfl, her, hdeps, hgr.inv.closed⟩

/-- **`erasePureD` at `.machine` from the open steps, with the declarations' invariant proved**:
`erasePureD_erasesM_of_stepsM` with its premise `hdecl` discharged by the invariant of
`declareNatMachineDeps`, for a closure
with distinct kernames and block names, fields kept, in the fragment (`PhaseIDecl`), declaring the
four operations as λ□ axioms (`AxDeclOKM`). -/
theorem erasePureD_erasesM_of_stepsM' {P decls : List ConstantInfo} {view : EnvView}
    {cfg : ErasureConfig} {Q : Lean.Expr → Prop} (h : StepsM E B decls view cfg Q)
    (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls) (hbn : BlockNamesInj decls)
    (hirr : ∀ iv, (∃ ci ∈ decls, ci = .inductInfo iv) → cfg.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) {lps : List Name} {e : Lean.Expr}
    {p : Program} {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv :=
  erasePureD_erasesM_of_stepsM h hG
    (fun _ _ _ hd => (declare_okM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hinj rfl hirr hph hbn hax StateOKM.empty ⟨_, _, hd⟩).1)
    hsc hcE hQ he hty hrun

end

/-! ## The induction under a state invariant

`StepsMI`: `StepsM` with the steps stated for the start states satisfying a kept invariant `I`
(`KeepI`), and the induction `stepIHMI_of_stepsMI`; `erasePureD_erasesM_of_stepsMI` takes the
invariant of the state after `declareNatMachineDeps` (`hdecl`). With `I := NatDepsReg` the steps
may use that the operations of `natMachineDeps` are registered. -/

/-- The open steps of the `.machine` induction under the state invariant `I`. -/
structure StepsMI {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (I : ErasureState → Prop)
    (X : Name → Prop) (Q : Lean.Expr → Prop) : Prop where
  machine : cfg.nat = .machine
  keep : KeepI E B (evalEnvOf view cfg decls) I
  mdataQ : ∀ {d e}, Q (.mdata d e) → Q e
  lamQ : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
    Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y))
  projQ : ∀ {s i b}, Q (.proj s i b) → Q b
  appQ : ∀ f a, Q (.app f a) → Q f ∧ Q a
  litSplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
    {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
    TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
    (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
    (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
      ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T
  letE : ∀ {fuel x T v b nd}, StepIHMI E B view cfg decls I X Q fuel →
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) (.letE x T v b nd)
  ctor : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat},
    StepIHMI E B view cfg decls I X Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = some k →
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) e
  cases : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo},
    StepIHMI E B view cfg decls I X Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = some ci →
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) e
  quot : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal},
    StepIHMI E B view cfg decls I X Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.quotInfo qv) → (quotEvalArity qv.kind).isSome →
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) e
  recr : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal},
    StepIHMI E B view cfg decls I X Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.recInfo rv) →
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) e
  mutDeclStep : ∀ {fuel c}, StepIHMI E B view cfg decls I X Q fuel →
    MutualSpecMI E B view cfg decls I X (fuel + 1) c

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

/-- An application or a constant, by its head, under `I` (`exprSpecM_appLike`). -/
theorem exprSpecMI_appLike (h : StepsMI E B decls view cfg I X Q) {fuel : Nat}
    (ih : StepIHMI E B view cfg decls I X Q fuel) {e : Lean.Expr}
    (hplain : (∀ c us, e.getAppFn = .const c us →
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      ExprSpecMI E B view cfg decls I X Q (fuel + 1) e) :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) e := by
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
        refine hplain fun c' us' h' => ?_
        rw [hc] at h'
        cases h'
        refine ⟨hci, hca, fun qv hqv => ?_, fun rv hrv => hr ⟨rv, hrv⟩⟩
        cases hk : quotEvalArity qv.kind with
        | none => rfl
        | some _ => exact absurd ⟨qv, hqv, by rw [hk]; rfl⟩ hq
  · exact hplain fun c us h' => absurd ⟨c, us, h'⟩ hc

/-- The specification of the traversal of expressions with a state invariant at `fuel + 1`, case by
case over `visitExpr` (`exprSpecM_succ`). -/
theorem exprSpecMI_succ (h : StepsMI E B decls view cfg I X Q) (hG : CoreEnvM E B P decls view cfg)
    {fuel : Nat} (ih : StepIHMI E B view cfg decls I X Q fuel) :
    ∀ e, ExprSpecMI E B view cfg decls I X Q (fuel + 1) e
  | .bvar _ => visitExprM_fail_stepI hG rfl
  | .sort _ => visitExprM_fail_stepI hG rfl
  | .forallE .. => visitExprM_fail_stepI hG rfl
  | .mvar _ => visitExprM_fail_stepI hG rfl
  | .fvar _ => visitExprM_fvar_stepI hG
  | .mdata .. => visitExprM_mdata_stepI hG h.mdataQ ih
  | .lam .. => visitExprM_lam_stepI hG h.lamQ ih
  | .letE .. => h.letE ih
  | .lit _ => visitExprM_lit_stepI hG h.machine h.litSplit ih
  | .proj .. => visitExprM_proj_stepI hG h.projQ h.keep ih
  | .app .. => exprSpecMI_appLike h ih fun hp => visitExprM_app_stepI hG h.appQ h.keep ih hp
  | .const c us => exprSpecMI_appLike h ih fun hp =>
      visitExprM_const_stepI hG h.appQ h.keep ih (hp c us rfl)

/-- **The induction at `.machine` under `I`** (`stepIHM_of_stepsM`). -/
theorem stepIHMI_of_stepsMI (h : StepsMI E B decls view cfg I X Q)
    (hG : CoreEnvM E B P decls view cfg) : ∀ fuel, StepIHMI E B view cfg decls I X Q fuel
  | 0 => by
    refine ⟨fun m hm e => ?_, fun m hm c => ?_⟩
    · obtain rfl := Nat.le_zero.1 hm
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun
      rw [visitExpr] at hrun; cases hrun
    · obtain rfl := Nat.le_zero.1 hm
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun
      rw [visitMutual] at hrun; cases hrun
  | fuel + 1 =>
    have ih := stepIHMI_of_stepsMI h hG fuel
    ⟨fun m hm e => (Nat.lt_or_eq_of_le hm).elim (fun hm => ih.expr m (by omega) e)
        (fun hm => hm ▸ exprSpecMI_succ h hG ih e),
      fun m hm c => (Nat.lt_or_eq_of_le hm).elim (fun hm => ih.mutDecl m (by omega) c)
        (fun hm => hm ▸ h.mutDeclStep ih)⟩

/-- **`erasePureD` at `.machine` from the open steps under `I`** (`erasePureD_erasesM_of_stepsM`),
given that the state after `declareNatMachineDeps` satisfies the invariant (`hdecl`). -/
theorem erasePureD_erasesM_of_stepsMI (h : StepsMI E B decls view cfg I X Q)
    (hG : CoreEnvM E B P decls view cfg) {lps : List Name} {e : Lean.Expr} {p : Program}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hdecl : ∀ u s ps', (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg }
      ⟨decls, view⟩ {} = .ok ((u, s), ps') → StateOKM E B (evalEnvOf view cfg decls) s ∧ I s)
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv := by
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg
      { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  obtain ⟨hok₁, hI₁⟩ := hdecl _ _ _ hd
  obtain ⟨her, hdeps, hgr⟩ := (stepIHMI_of_stepsMI h hG travFuel).expr travFuel (Nat.le_refl _) e
    hctx (ScopeOK.toX hsc) (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    hQ hok₁ hI₁ (fun _ _ h => by cases h) he hty hvis
  exact ⟨_, _, rfl, her, hdeps, hgr.inv.closed⟩

end

/-- **Non-vacuity of `StepsM`** (its fields are satisfiable together): on the empty closure with
the empty fragment at `nat := .machine` every field holds (no term passes the test, no constant is
declared). A witness on a nonempty fragment needs the open steps. -/
theorem stepsM_empty {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} (hm : cfg.nat = .machine) :
    StepsM E B List.nil view cfg (fun _ => False) where
  machine := hm
  mdataQ h := h
  lamQ h := h
  projQ h := h
  appQ _ _ h := h.elim
  litSplit _ _ _ _ hq := hq.elim
  letE _ := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => hq.elim
  ctor _ _ _ _ := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => hq.elim
  cases _ _ _ := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => hq.elim
  quot _ _ _ _ _ _ := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => hq.elim
  recr _ _ _ _ _ := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => hq.elim
  mutDeclStep _ := fun _ _ _ _ _ _ _ _ _ _ _ ⟨_, h, _⟩ => by cases h

end EraseProof.Machine.Trav.M
