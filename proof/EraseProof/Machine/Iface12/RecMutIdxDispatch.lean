import EraseProof.Machine.Iface12.RecMutIdxNR
import EraseProof.Machine.Iface10.RecStep

/-!
# The dispatch to the recursor step

`RecMutS` (`Iface10/RecStep.lean`) admits the recursors of mutual blocks without
indices whose induction hypotheses are about the last fields, and `exprSpecNR_recM` dispatches
`visitExpr` at such a head to `visitRecNR_spec_mutG`, the arguments typed by
`rec_args_typed_mutM` (which asks no condition on indices).

* `exprSpecNR_recG`: the dispatch, with the typing of the arguments as a premise.
* `RecMutSI`: the recursors whose induction hypotheses are about the last fields; the arguments
  are typed by `rec_args_typed_mutM`. `exprSpecNR_recMI`: `exprSpecNR_recG` at `RecMutSI`.

`Iface12/HookT.lean` applies `exprSpecNR_recG` at the recursors whose arguments are typed by a
premise (`HookT`).

Counterpart: none in MetaRocq.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface12

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame EraseProof.Machine.Iface10

/-- **A recursor of a block with or without indices in the simple shape**: `c = T.rec` for a
member `T ≠ Nat` of its block, with a recursor shape whose induction hypotheses take no arguments
and are about the last fields, which eliminates into every sort and which `visitRec` does not keep
as a constant (the premises of `visitRecNR_spec_mutIdx` and of `rec_args_typed_mutM`).
Counterpart: none in MetaRocq. -/
def RecMutSI (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Prop :=
  ∃ (T : Name) (ivs : List InductiveVal) (cvs : List ConstructorVal) (motives : List (List Name))
    (minors : List RecMinor) (iv : InductiveVal), T ∈ rv.all ∧ c = mkRecName T ∧ T ≠ ``Nat ∧
    (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
    findDecl decls T = some (.inductInfo iv) ∧
    recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) ∧
    (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) ∧
    recStaysConstant cfg.nat rv ivs cvs = false ∧ rv.levelParams.length ≠ iv.levelParams.length

/-- `RecMutS` gives `RecMutSI`. Counterpart: none. -/
theorem RecMutS.toI {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {c : Name}
    {rv : RecursorVal} (h : RecMutS view cfg decls c rv) : RecMutSI view cfg decls c rv := by
  obtain ⟨T, ivs, cvs, motives, minors, iv, hT, hcT, hTN, hblk, -, hivT, -, hsh, hihs, hnsc, hlp⟩ := h
  exact ⟨T, ivs, cvs, motives, minors, iv, hT, hcT, hTN, hblk, hivT, hsh, hihs, hnsc, hlp⟩

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The recursor step at a recursor in the simple shape** (`exprSpecNR_recG` at `RecMutSI`): the
arguments are translated and typed by `rec_args_typed_mutM`. Counterpart:
none. -/
theorem exprSpecNR_recMI (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = none)
    (hrv : findDecl decls c = some (.recInfo rv)) (hS : RecMutSI view cfg decls c rv) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  obtain ⟨T, ivs, cvs, motives, minors, iv, hT, hcT, hTN, hblk, hivT, hsh, hihs, hnsc, hlp⟩ := hS
  have hihs' : ∀ motives' minors', recShape rv.numParams rv.numMotives rv.type
      (cvs.map (·.numFields)) = some (motives', minors') → ∀ mi ∈ minors',
        mi.ihs.map (fun h => (h.field, h.binders)) =
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []) := by
    intro m' mi' h
    rw [hsh] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact hihs
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  have hor2 : (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok true ∧ r = .box ∧ st' = st ∧
      ps' = ps) ∨ (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false ∧
      (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) := by
    cases e with
    | app f a => rw [visitExpr] at hrun; exact oracle_run hrun
    | const c' us' => rw [visitExpr] at hrun; exact oracle_run hrun
    | _ => simp [Lean.Expr.getAppFn] at hfn
  rcases hor2 with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hfn]; exact mkAppN_spine e
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ Steps.spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hqA⟩ := hQ (Q := Q) hQapp hq
  obtain ⟨-, hfA⟩ := hQ (Q := FixUs tc lps) (fun _ _ h => FixUs.app h) hfu
  obtain ⟨U, hU⟩ := ht
  have htyped := rec_args_typed_mutM hG hrv hT hcT hblk hsh hihs hctx.wf hfn he hU
  have hargs : ∀ a ∈ Steps.spineArgs e, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hqA a ha, htyped a ha⟩
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ f1 =>
  rw [visitApp] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  cases f1 with
  | zero => rw [visitConstApp] at hrun; cases hrun
  | succ f2 =>
  rw [visitConstApp, withApp_eq] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  rename_i c' us' hc'
  rw [hfn] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) c) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((casesInfo? decls c, st), ps) = _; rw [hci], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) c) :
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((ctorArity? decls c, st), ps) = _; rw [hca], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) c) :
      EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.recInfo rv), st), ps) by
    show Except.ok ((findConst decls c, st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hrv], ok_bind'] at hrun
  dsimp only at hrun
  have hbnd : ∀ motives' minors', recShape rv.numParams rv.numMotives rv.type
      (cvs.map (·.numFields)) = some (motives', minors') → ∀ mi ∈ minors', ∀ h ∈ mi.ihs,
        h.binders = [] := by
    intro m' mi' hs mi hmi h hh
    have hm : (h.field, h.binders) ∈ mi.ihs.map (fun h => (h.field, h.binders)) :=
      List.mem_map.2 ⟨h, hh, rfl⟩
    rw [hihs' m' mi' hs mi hmi] at hm
    obtain ⟨f, -, hf⟩ := List.mem_map.1 hm
    exact (Prod.mk.inj hf).2.symm
  exact visitRecNR_spec_mutIdx hG hRk hQfv (fun m hm x => ih.expr m (by omega) x) hrv hT hcT hTN
    hblk hivT hbnd hnsc hlp hfn he ⟨U, hU⟩ hctx hargs hfA hok hR hrun

end

end EraseProof.Machine.Iface12
