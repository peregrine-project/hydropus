import EraseProof.Machine.Trav.Plain
import EraseProof.Machine.Trav.Steps

/-!
# The environment facts of the traversal at `.machine`

`CoreEnvM E B P decls view cfg`: the conditions on a program `P`, its Metalean environment `E` with
bindings `B`, and the closure `decls` of declarations that the traversal reads. The proofs that the
traversal's result is an erasure (`ErasesM`) take these conditions as a hypothesis.

Counterpart: the hypotheses of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

/-- **The traversal's state invariant at `.machine`**: `StateOK` with the `.machine` erasure of
the registered declarations (`ErasesDeclM`) and their dependencies (`ErasesDepsM`). -/
structure StateOKM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (st : ErasureState) : Prop where
  registered : ∀ c kn, st.constants[c]? = some kn → kn = toKername c ∧
    ∃ ci cb, findDecl σ.decls c = some ci ∧ KnNotBlock σ c ∧
      lookupConst st.gdecls kn = some cb ∧
      ErasesDeclM E B σ ci cb ∧ ∀ b, cb.cst_body = some b → ErasesDepsM E B σ st.gdecls b
  inductives : ∀ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r →
    IndIdOf σ T = some r.1 ∧ ErasesInd E B σ st.gdecls T ∧
      ∃ iv, findDecl σ.decls T = some (.inductInfo iv) ∧ KeepMasks σ iv r.2
  entries : ∀ d ∈ st.gdecls, (∃ c : Name, st.constants[c]? = some d.1) ∨
    ∃ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r ∧
      r.1.mutualBlockName = d.1
  whole : ∀ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r →
    ∀ iv, findDecl σ.decls T = some (.inductInfo iv) → ∀ n ∈ iv.all, ∃ r', st.inductives[n]? = some r'
  closed : LenvClosed st.gdecls

theorem StateOKM.empty {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} :
    StateOKM E B σ {} where
  registered c kn h := by simp at h
  inductives T r h := by simp at h
  entries _ h := nomatch h
  whole T r h := by simp at h
  closed _ _ _ h := nomatch h

/-- What a run guarantees at `.machine` (`Grows` with `StateOKM`). -/
structure GrowsM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (S : Name → Prop) (st st' : ErasureState) (ps ps' : PureState) : Prop where
  inv : StateOKM E B σ st'
  ext : LenvExt st.gdecls st'.gdecls
  next : ps.next ≤ ps'.next
  scope : ∀ c kn, st.constants[c]? = none → st'.constants[c]? = some kn → S c

theorem GrowsM.refl {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {S : Name → Prop} {st : ErasureState} {ps : PureState} (hok : StateOKM E B σ st) :
    GrowsM E B σ S st st ps ps :=
  ⟨hok, Steps.LenvExt.refl, Nat.le_refl _, fun _ _ h h' => by rw [h] at h'; cases h'⟩

/-- **The environment facts of the `.machine` steps.** The program translates to a well-formed
Metalean environment. The closure `decls` is a sub-environment of the program, closed under
dependencies up to the values that are not read, those of the declarations that the configuration axiomatizes and of the definitions with a
compiled body (`DepClosedA` at `valueUnread`, what `collectDepsMachine_spec` gives). Its block names are distinct, its declarations are in the
fragment `PhaseIDecl`, and the configuration removes no constructor argument if the closure contains
an inductive type. The last two fields are conditions on the arities and the indices of its inductive
types. -/
structure CoreEnvM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) : Prop where
  prog : ProgEnv P ζ E B
  wf : EnvWF E
  sub : SubEnv decls P
  deps : DepClosedA decls (valueUnread view cfg)
  bn : BlockNamesInj decls
  phase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  irr : ∀ iv, (∃ ci ∈ decls, ci = .inductInfo iv) → cfg.remove_irrel_constr_args = false
  arity : ArityTypes decls
  idx : NoIndexFields decls

/-- A scope of the `.machine` traversal: `Steps.ScopeOK` without the condition of route 6 (`Steps.Route6Ok`), since the fragment
`Q` of the term says which recursors the `.machine` traversal erases. -/
def ScopeOK (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (S : Name → Prop) : Prop :=
  ∀ c, S c → ∃ ci, findDecl decls c = some ci ∧
    ∀ v, (TravFrame.declView view cfg ci).value? (allowOpaque := true) = some v →
      IsThm ci = false → casesInfo? decls c = none → ∀ d, nameOccurs d v = true → S d

/-- **The correctness of `visitExpr fuel e` at `.machine`**: `ExprSpec` with `ErasesM`,
`ErasesDepsM`, `StateOKM`, `GrowsM`, and the fragment test `Q` of the term in place of
`MachineFree`, `NatPlain`, `RecShaped`. -/
def ExprSpecM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView)
    (cfg : ErasureConfig) (decls : List ConstantInfo) (Q : Lean.Expr → Prop) (fuel : Nat)
    (e : Lean.Expr) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃S : Name → Prop⦄ ⦃t : Metalean.Expr ζ lps.length n⦄ ⦃st : ErasureState⦄ ⦃tc : TravCtx⦄
    ⦃ps : PureState⦄ ⦃r : LBTerm⦄ ⦃st' : ErasureState⦄ ⦃ps' : PureState⦄,
    CtxOK E B lps Γ Δ cfg tc ps → ScopeOK view cfg decls S →
    (∀ d us, OccursAt d us e → InScope tc lps S d us) → Q e →
    StateOKM E B (evalEnvOf view cfg decls) st → TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
    (visitExpr (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps'

/-- **The correctness of `visitMutual fuel c` at `.machine`** (`MutualSpec` with `GrowsM`). -/
def MutualSpecM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView)
    (cfg : ErasureConfig) (decls : List ConstantInfo) (fuel : Nat) (c : Name) : Prop :=
  ∀ ⦃S : Name → Prop⦄ ⦃st : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps : PureState⦄
    ⦃st' : ErasureState⦄ ⦃ps' : PureState⦄,
    ScopeOK view cfg decls S → S c → tc.config = cfg →
    (∀ v, findDecl decls c ≠ some (.thmInfo v)) → casesInfo? decls c = none →
    (∃ ci, findDecl decls c = some ci ∧
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)) →
    StateOKM E B (evalEnvOf view cfg decls) st → st.constants[c]? = none →
    (visitMutual (m := PureM) fuel c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
    GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ ∃ kn, st'.constants[c]? = some kn

/-- The induction hypothesis at `.machine` (`StepIH`). -/
structure StepIHM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView)
    (cfg : ErasureConfig) (decls : List ConstantInfo) (Q : Lean.Expr → Prop) (fuel : Nat) :
    Prop where
  expr : ∀ m ≤ fuel, ∀ e, ExprSpecM E B view cfg decls Q m e
  mutDecl : ∀ m ≤ fuel, ∀ c, MutualSpecM E B view cfg decls m c

/-! ## The specifications under a state invariant (T7)

`ExprSpecMI`, `MutualSpecMI`, `StepIHMI`: `ExprSpecM`, `MutualSpecM`, `StepIHM` with a premise
`I st` on the start state, for a state predicate `I` that the runs keep (`KeepI`: it reads only the
registered constants, and every run keeps it). At `I := fun _ => True` they are the unrestricted
specifications (`ExprSpecMI.toM`, `StepIHM.toI`); the registration invariant of T7
(`NatDepsReg`, `M/NatReg.lean`) is the instance the `Nat.succ` and `casesNat` steps use.
Counterpart: the global-environment invariant `wf_glob` carried through `erase` (MetaRocq
`ErasureFunction.v`); none in CertiRocq. -/

/-- A state predicate kept by the runs of the traversal: it depends only on the registered
constants (`congr`) and every run keeps it (`grows`). -/
structure KeepI {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (I : ErasureState → Prop) : Prop where
  congr : ∀ {st st' : ErasureState}, st'.constants = st.constants → I st → I st'
  grows : ∀ {S : Name → Prop} {st st' : ErasureState} {ps ps' : PureState},
    StateOKM E B σ st → GrowsM E B σ S st st' ps ps' → I st → I st'

theorem keepI_true {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} :
    KeepI E B σ (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩

/-- The fix variables of the traversal context name no constant of `X` (T7: with `X` the operations
of `natMachineDeps`, registered before the traversal, which `visitMutual` therefore never opens as a
fixpoint). -/
def FixFree (X : Name → Prop) (tc : TravCtx) : Prop :=
  ∀ c y, (tc.fixvars.bind fun m => m[c]?) = some y → ¬ X c

theorem fixFree_false (tc : TravCtx) : FixFree (fun _ => False) tc := fun _ _ _ h => h

/-- `ScopeOK` with the names of `X` exempt from the closure condition (T7: the operations of
`natMachineDeps`, registered before the traversal, whose values the traversal never reads). A scope
extended by `X` keeps it (`ScopeOKX.union`), so the `casesNat` branch erases `Nat.beq n 0` and
`Nat.sub n 1` in the caller's scope extended by the operations. -/
def ScopeOKX (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (X S : Name → Prop) :
    Prop :=
  ∀ c, S c → ∃ ci, findDecl decls c = some ci ∧ (¬ X c →
    ∀ v, (TravFrame.declView view cfg ci).value? (allowOpaque := true) = some v →
      IsThm ci = false → casesInfo? decls c = none → ∀ d, nameOccurs d v = true → S d)

section
variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {X S : Name → Prop}

theorem ScopeOK.toX (h : ScopeOK view cfg decls S) : ScopeOKX view cfg decls X S := fun c hc => by
  obtain ⟨ci, hci, hv⟩ := h c hc
  exact ⟨ci, hci, fun _ => hv⟩

theorem ScopeOKX.toOK (h : ScopeOKX view cfg decls (fun _ => False) S) : ScopeOK view cfg decls S :=
  fun c hc => by
    obtain ⟨ci, hci, hv⟩ := h c hc
    exact ⟨ci, hci, hv id⟩

/-- The closure condition of a scope name outside `X`. -/
theorem ScopeOKX.get (h : ScopeOKX view cfg decls X S) {c : Name} (hc : S c) (hx : ¬ X c) :
    ∃ ci, findDecl decls c = some ci ∧
      ∀ v, (TravFrame.declView view cfg ci).value? (allowOpaque := true) = some v →
        IsThm ci = false → casesInfo? decls c = none → ∀ d, nameOccurs d v = true → S d := by
  obtain ⟨ci, hci, hv⟩ := h c hc
  exact ⟨ci, hci, hv hx⟩

/-- A scope extended by declared names of `X` keeps `ScopeOKX`. -/
theorem ScopeOKX.union (h : ScopeOKX view cfg decls X S)
    (hXd : ∀ c, X c → ∃ ci, findDecl decls c = some ci) :
    ScopeOKX view cfg decls X (fun d => S d ∨ X d) := by
  intro c hc
  rcases hc with hc | hc
  · obtain ⟨ci, hci, hv⟩ := h c hc
    exact ⟨ci, hci, fun hx v h1 h2 h3 d hd => .inl (hv hx v h1 h2 h3 d hd)⟩
  · obtain ⟨ci, hci⟩ := hXd c hc
    exact ⟨ci, hci, fun hx => absurd hc hx⟩

end

/-- A run in a scope extended by registered names grows within the scope. -/
theorem GrowsM.unX {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {S X : Name → Prop} {st st' : ErasureState} {ps ps' : PureState}
    (h : GrowsM E B σ (fun d => S d ∨ X d) st st' ps ps')
    (hX : ∀ c, X c → st.constants[c]? ≠ none) : GrowsM E B σ S st st' ps ps' :=
  ⟨h.inv, h.ext, h.next, fun c kn h1 h2 => (h.scope c kn h1 h2).resolve_right fun hx => hX c hx h1⟩

/-- `ExprSpecM` for the start states satisfying `I`, in contexts whose fix variables avoid `X`,
with the closure condition of the scope asked only of the names outside `X` (`ScopeOKX`). -/
def ExprSpecMI {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView)
    (cfg : ErasureConfig) (decls : List ConstantInfo) (I : ErasureState → Prop)
    (X : Name → Prop) (Q : Lean.Expr → Prop) (fuel : Nat) (e : Lean.Expr) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃S : Name → Prop⦄ ⦃t : Metalean.Expr ζ lps.length n⦄ ⦃st : ErasureState⦄ ⦃tc : TravCtx⦄
    ⦃ps : PureState⦄ ⦃r : LBTerm⦄ ⦃st' : ErasureState⦄ ⦃ps' : PureState⦄,
    CtxOK E B lps Γ Δ cfg tc ps → ScopeOKX view cfg decls X S →
    (∀ d us, OccursAt d us e → InScope tc lps S d us) → Q e →
    StateOKM E B (evalEnvOf view cfg decls) st → I st → FixFree X tc → TrM E B lps Γ Δ e t →
    (∃ T, E[Γ] ⊢ t : T) →
    (visitExpr (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps'

/-- `MutualSpecM` for the start states satisfying `I`. -/
def MutualSpecMI {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView)
    (cfg : ErasureConfig) (decls : List ConstantInfo) (I : ErasureState → Prop) (X : Name → Prop)
    (fuel : Nat) (c : Name) : Prop :=
  ∀ ⦃S : Name → Prop⦄ ⦃st : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps : PureState⦄
    ⦃st' : ErasureState⦄ ⦃ps' : PureState⦄,
    ScopeOKX view cfg decls X S → S c → tc.config = cfg →
    (∀ v, findDecl decls c ≠ some (.thmInfo v)) → casesInfo? decls c = none →
    (∃ ci, findDecl decls c = some ci ∧
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)) →
    StateOKM E B (evalEnvOf view cfg decls) st → I st → st.constants[c]? = none →
    (visitMutual (m := PureM) fuel c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
    GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ ∃ kn, st'.constants[c]? = some kn

/-- The induction hypothesis at `.machine` under the state invariant `I`. -/
structure StepIHMI {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView)
    (cfg : ErasureConfig) (decls : List ConstantInfo) (I : ErasureState → Prop)
    (X : Name → Prop) (Q : Lean.Expr → Prop) (fuel : Nat) : Prop where
  expr : ∀ m ≤ fuel, ∀ e, ExprSpecMI E B view cfg decls I X Q m e
  mutDecl : ∀ m ≤ fuel, ∀ c, MutualSpecMI E B view cfg decls I X m c

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
  {cfg : ErasureConfig} {decls : List ConstantInfo} {Q : Lean.Expr → Prop}

theorem ExprSpecMI.toM {fuel : Nat} {e : Lean.Expr}
    (h : ExprSpecMI E B view cfg decls (fun _ => True) (fun _ => False) Q fuel e) :
    ExprSpecM E B view cfg decls Q fuel e :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hctx hsc hocc hq hok he ht hrun =>
    h hctx (ScopeOK.toX hsc) hocc hq hok trivial (fixFree_false _) he ht hrun

theorem ExprSpecM.toI {I : ErasureState → Prop} {fuel : Nat} {e : Lean.Expr}
    (h : ExprSpecM E B view cfg decls Q fuel e) :
    ExprSpecMI E B view cfg decls I (fun _ => False) Q fuel e :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hctx hsc hocc hq hok _ _ he ht hrun =>
    h hctx (ScopeOKX.toOK hsc) hocc hq hok he ht hrun

theorem MutualSpecMI.toM {fuel : Nat} {c : Name}
    (h : MutualSpecMI E B view cfg decls (fun _ => True) (fun _ => False) fuel c) :
    MutualSpecM E B view cfg decls fuel c :=
  fun _ _ _ _ _ _ hsc hS hcfg hnt hcs hem hok hnew hrun =>
    h (ScopeOK.toX hsc) hS hcfg hnt hcs hem hok trivial hnew hrun

theorem MutualSpecM.toI {I : ErasureState → Prop} {fuel : Nat} {c : Name}
    (h : MutualSpecM E B view cfg decls fuel c) :
    MutualSpecMI E B view cfg decls I (fun _ => False) fuel c :=
  fun _ _ _ _ _ _ hsc hS hcfg hnt hcs hem hok _ hnew hrun =>
    h (ScopeOKX.toOK hsc) hS hcfg hnt hcs hem hok hnew hrun

theorem StepIHM.toI {I : ErasureState → Prop} {fuel : Nat}
    (h : StepIHM E B view cfg decls Q fuel) : StepIHMI E B view cfg decls I (fun _ => False) Q fuel :=
  ⟨fun m hm e => (h.expr m hm e).toI, fun m hm c => (h.mutDecl m hm c).toI⟩

theorem StepIHMI.toM {fuel : Nat}
    (h : StepIHMI E B view cfg decls (fun _ => True) (fun _ => False) Q fuel) :
    StepIHM E B view cfg decls Q fuel :=
  ⟨fun m hm e => (h.expr m hm e).toM, fun m hm c => (h.mutDecl m hm c).toM⟩

end

/-! ## The steps proved here -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

/-- The `box` step at `.machine` (`visitExpr_box`): the oracle's `true` is sound, `□` erases the
term (`ErasesM.box`). -/
theorem visitExprM_box {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {ps : PureState}
    {st : ErasureState} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length n}
    (hG : CoreEnvM E B P decls view cfg) (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (he : TrM E B lps Γ Δ e t)
    (ht : ∃ T, E[Γ] ⊢ t : T)
    (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok true) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e .box ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st.gdecls .box ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st ps ps :=
  ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
    .box, .refl hok⟩

/-- The `fvar` step at `.machine` (`visitExpr_fvar_step`). -/
theorem visitExprM_fvar_stepI (hG : CoreEnvM E B P decls view cfg) {fuel : Nat} {x : FVarId} :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) (.fvar x) := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx _ _ _ hok _ _ he ht hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact visitExprM_box hG hctx hok he ht hor
  cases hrun
  exact ⟨.fvar, .fvar, .refl hok⟩

/-- The steps on the terms `visitExpr` rejects after the oracle (`visitExpr_fail_step`). -/
theorem visitExprM_fail_stepI (hG : CoreEnvM E B P decls view cfg) {fuel : Nat} {e : Lean.Expr}
    (hk : (e.isBVar || e.isSort || e.isForall || e.isMVar) = true) :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) e := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx _ _ _ hok _ _ he ht hrun
  cases e <;> simp [Lean.Expr.isBVar, Lean.Expr.isSort, Lean.Expr.isForall, Lean.Expr.isMVar] at hk <;>
  · rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact visitExprM_box hG hctx hok he ht hor
    · cases hrun

/-- The `mdata` step at `.machine` (`visitExpr_mdata_step`), for a fragment test `Q` that passes
to the body of metadata. -/
theorem visitExprM_mdata_stepI (hG : CoreEnvM E B P decls view cfg)
    (hQ : ∀ {d e}, Q (.mdata d e) → Q e) {fuel : Nat}
    (ih : StepIHMI E B view cfg decls I X Q fuel) {d : MData} {e : Lean.Expr} :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) (.mdata d e) := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx hsc hocc hq hok hI hfX he ht hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact visitExprM_box hG hctx hok he ht hor
  have ⟨her, hdeps, hgr⟩ := ih.expr fuel (Nat.le_refl _) e hctx hsc
    (fun c us hc => hocc c us hc) (hQ hq) hok hI hfX (trM_mdata_inv he) ht hrun
  exact ⟨.mdata her, hdeps, hgr⟩

/-- **The literal step at `.machine`** (`StepsM.lit`): a string literal has no translation; a
`Nat` literal at most `machineMaxLiteral` is its `primInt` (`step_litSmall`); a larger one is the
erasure of its limb split (`ErasesM.litBig`) when the limb split passes the fragment test, its
constants are in scope and it has a typed translation (`hsplit`, the premises of the induction
hypothesis on it). -/
theorem visitExprM_lit_stepI (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    {fuel : Nat} (ih : StepIHMI E B view cfg decls I X Q fuel) {l : Literal} :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) (.lit l) := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx hsc hocc hq hok hI hfX he ht hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact visitExprM_box hG hctx hok he ht hor
  obtain ⟨k, rfl⟩ : ∃ k, l = .natVal k := by
    cases l with
    | natVal k => exact ⟨k, rfl⟩
    | strVal s =>
      exfalso
      generalize hx : Lean.Expr.lit (.strVal s) = x at he
      cases he with
      | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
      | _ => cases hx
  have hm' : tc.config.nat = .machine := by rw [hctx.config]; exact hm
  cases fuel with
  | zero => rw [visitLiteral] at hrun; cases hrun
  | succ f =>
  by_cases hk : k ≤ machineMaxLiteral
  · obtain ⟨rfl, rfl, rfl⟩ := visitLiteral_small_run hm' hk hrun
    exact ⟨.litSmall hk, .prim, .refl hok⟩
  · have hk' : machineMaxLiteral < k := by omega
    have hb := visitLiteral_big_run hm' hk' hrun
    obtain ⟨hocc', hq', t', he', ht'⟩ := hsplit hk' he ht hocc hq
    obtain ⟨her, hdeps, hgr⟩ := ih.expr f (Nat.le_succ _) _ hctx hsc hocc' hq' hok hI hfX he' ht' hb
    exact ⟨.litBig hk' her, hdeps, ⟨hgr.inv, hgr.ext, hgr.next, hgr.scope⟩⟩

/-! ### The steps at `I := fun _ => True` -/

theorem visitExprM_fvar_step (hG : CoreEnvM E B P decls view cfg) {fuel : Nat} {x : FVarId} :
    ExprSpecM E B view cfg decls Q (fuel + 1) (.fvar x) :=
  (visitExprM_fvar_stepI (I := fun _ => True) (X := fun _ => False) hG).toM

theorem visitExprM_fail_step (hG : CoreEnvM E B P decls view cfg) {fuel : Nat} {e : Lean.Expr}
    (hk : (e.isBVar || e.isSort || e.isForall || e.isMVar) = true) :
    ExprSpecM E B view cfg decls Q (fuel + 1) e :=
  (visitExprM_fail_stepI (I := fun _ => True) (X := fun _ => False) hG hk).toM

theorem visitExprM_mdata_step (hG : CoreEnvM E B P decls view cfg)
    (hQ : ∀ {d e}, Q (.mdata d e) → Q e) {fuel : Nat}
    (ih : StepIHM E B view cfg decls Q fuel) {d : MData} {e : Lean.Expr} :
    ExprSpecM E B view cfg decls Q (fuel + 1) (.mdata d e) :=
  (visitExprM_mdata_stepI hG hQ ih.toI).toM

theorem visitExprM_lit_step (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    {fuel : Nat} (ih : StepIHM E B view cfg decls Q fuel) {l : Literal} :
    ExprSpecM E B view cfg decls Q (fuel + 1) (.lit l) :=
  (visitExprM_lit_stepI hG hm hsplit ih.toI).toM

end

end EraseProof.Machine.Trav.M
