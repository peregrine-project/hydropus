import EraseProof.Core.StepsRecMutG
import EraseProof.Core.StepsRecApp

/-!
# The fragment test with induction hypotheses at any field position, staged

The eraser's fragment test admits a recursor of a block without indices only when its induction
hypotheses are about the last fields (`Erasure.recShapeInFragment`): for the other position the
static step needs the minors typed in the traversal's context (by strengthening of typing, or by
a check of the minors at each recursor spine). This file states the widened test as new declarations, not
read by `Erasure.declExclusion`:

* `recShapeGenInFragment`: a block without indices, one universe parameter more than each
  inductive, induction hypotheses without arguments at any field position.
* `RecInFragmentC`: `RecInFragment`, or a recursor of `recShapeGenInFragment` outside
  `recStaysConstant`; `recInFragment_factsC` gives the premises of the recursor step for mutual
  blocks with induction hypotheses at any field position.
* `visitApp_recC`: the recursor step of the traversal at a recursor of `RecInFragmentC`, given the
  hook `MinorCheck.TravMinorsChecked` (the minors checked at every recursor spine the traversal
  reaches): the fragment's recursor step for `RecInFragment`, the step for induction hypotheses
  at any field position otherwise.
* `travMinorsChecked_of_noRec`: the hook holds of a closure without recursors (its premises are
  satisfiable).

The in-place widening (`declExclusion` and `RecInFragment` with the fourth case) needs the hook
discharged inside the fragment's recursor step, whose premises do not carry it. Counterpart: none
(MetaRocq's erasure has no fragment test and PCUIC no recursors).
-/

open Lean Erasure EraseProof EraseProof.Steps
open EraseProof.TravFrame
open Metalean (Defeq TypeEq EnvWF)

namespace EraseProof.StepsG

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The fourth case of the fragment test, staged**: the recursor `r` of a block of inductive
types without indices (one type or a mutual block), with one universe parameter more than each
inductive, whose minors' induction hypotheses take no arguments, at any field position. -/
def recShapeGenInFragment (r : RecursorVal) (ivs : List InductiveVal)
    (cvs : List ConstructorVal) : Bool :=
  ivs.length == r.all.length && r.numIndices == 0 &&
    ivs.all (fun iv => iv.numIndices == 0 && r.levelParams.length != iv.levelParams.length) &&
      match recShape r.numParams r.numMotives r.type (cvs.map (·.numFields)) with
      | some (_, minors) => minors.all fun mi => mi.ihs.all fun h => h.binders.isEmpty
      | none => false

/-- **The recursors of the widened test**: `RecInFragment`, or `T.rec` of a member `T` of a block
of `decls` in `recShapeGenInFragment`'s shape, outside the cases of `Erasure.recStaysConstant`. -/
def RecInFragmentC (cfg : ErasureConfig) (decls : List ConstantInfo) (r : RecursorVal) : Prop :=
  RecInFragment cfg decls r ∨
    ∃ T ivs cvs, r.name = mkRecName T ∧ T ∈ r.all ∧
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r = some (ivs, cvs) ∧
      recShapeGenInFragment r ivs cvs = true ∧ recStaysConstant cfg.nat r ivs cvs = false

/-- **The premises of the recursor step for mutual blocks from the case of
`recShapeGenInFragment`.** -/
theorem recInFragment_factsC {rv : RecursorVal}
    (h : ∃ T ivs cvs, rv.name = mkRecName T ∧ T ∈ rv.all ∧
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) ∧
      recShapeGenInFragment rv ivs cvs = true ∧ recStaysConstant cfg.nat rv ivs cvs = false) :
    ∃ T iv ivs cvs, rv.name = mkRecName T ∧ T ∈ rv.all ∧
      (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
      (∀ iv' ∈ ivs, iv'.numIndices = 0) ∧ findDecl decls T = some (.inductInfo iv) ∧
      rv.numIndices = 0 ∧
      (∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
        some (motives, minors) → ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) ∧
      recStaysConstant cfg.nat rv ivs cvs = false ∧
      rv.levelParams.length ≠ iv.levelParams.length := by
  obtain ⟨T, ivs, cvs, hn, hT, hblk, hsh, hsc⟩ := h
  unfold recShapeGenInFragment at hsh
  have hblk' : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) := hblk
  have hb2 := hblk
  unfold EvalEnv.recBlock? at hb2
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hb2
  obtain ⟨ivs', hivs, cvs', -, rfl, rfl⟩ := hb2
  obtain ⟨iv, hiv, hivT⟩ := CollectSpec.mapM_mem_img hivs T hT
  have hivT' := MutFrag.indOf?_some hivT
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hsh
  obtain ⟨⟨⟨-, hni⟩, hivs0⟩, hm⟩ := hsh
  refine ⟨T, iv, ivs', cvs', hn, hT, hblk', fun iv' h => (hivs0 iv' h).1, hivT', hni, ?_, hsc,
    (hivs0 iv hiv).2⟩
  intro motives minors hrs' mi hmi h hh
  rw [hrs'] at hm
  have := List.all_eq_true.1 (List.all_eq_true.1 hm mi hmi) h hh
  simpa using this

/-- A property of applications holding of the head and of every argument holds of the spine. -/
theorem foldl_predC {Q : Lean.Expr → Prop} (hQ : ∀ f a, Q f → Q a → Q (.app f a)) :
    ∀ {f : Lean.Expr} {as : List Lean.Expr}, Q f → (∀ a ∈ as, Q a) → Q (as.foldl .app f)
  | _, List.nil, hf, _ => hf
  | f, b :: as, hf, has =>
    foldl_predC hQ (f := .app f b) (as := as) (hQ _ _ hf (has b (List.mem_cons_self ..)))
      (fun a ha => has a (List.mem_cons_of_mem _ ha))

/-- **The recursor step of the traversal under the widened test, given the hook**: at a spine
whose head is a recursor of `RecInFragmentC` and whose arguments name recursors only in the
fragment's shape, a successful
`visitApp` run erases the spine, with erased dependencies and grown state, when the minors of every
recursor spine that the traversal reaches are checked (`MinorCheck.TravMinorsChecked`):
the fragment's recursor step in the first case, the step for induction hypotheses at any field
position in the second. -/
theorem visitApp_recC (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Lean.Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e)
    (hnp : NatPlain cfg e)
    (hrfC : RecInFragmentC cfg decls rv) (hrfA : ∀ a ∈ spineArgs e, RecShaped cfg decls a)
    (hook : MinorCheck.TravMinorsChecked E B decls)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  rcases hrfC with hin | hgen
  · have hrf : RecShaped cfg decls e := by
      rw [← mkAppN_spine e, mkAppN_toArray, hfn]
      refine foldl_predC (Q := RecShaped cfg decls) (fun _ _ hf ha => ⟨hf, ha⟩) ?_ hrfA
      intro rv' hrv'
      rw [hrv] at hrv'
      cases hrv'
      exact .inl hin
    exact visitApp_recOld hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrf hin hok he ht hrun
  · obtain ⟨T, iv, ivs, cvs, hRn, hT, hblk, hni, hivT, hrni, hbnd, hnsc, hlp⟩ :=
      recInFragment_factsC (view := view) hgen
    exact visitApp_rec_mutC hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hRn hT hblk hni hivT hrni
      hbnd hnsc hlp hrfA hok he ht (hook hG.wf hctx.wf hfn hrv he ht) hrun

/-- **The hook holds of a closure without recursors** (vacuously): `TravMinorsChecked` is
satisfiable. -/
theorem travMinorsChecked_of_noRec (h : ∀ c rv, findDecl decls c ≠ some (.recInfo rv)) :
    MinorCheck.TravMinorsChecked E B decls := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hrv
  exact absurd hrv (h _ _)

end EraseProof.StepsG
