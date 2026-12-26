import EraseProof.Machine.Iface10.RecMutNR
import EraseProof.Machine.Iface6.NatRecR
import EraseProof.Machine.Iface14.NatRecEta

/-!
# The recursors in the simple shape

A recursor in the simple shape (`RecSimple`) is a recursor `T.rec`, `T ≠ Nat`, of a single inductive
with or without indices (`RecSimple1`) or of a block without indices (`RecMutS`), whose induction
hypotheses take no arguments and are about the last fields, which eliminates into every sort and
which the traversal does not keep as a constant. Examples are `Bool.rec`, `Prod.rec`, `Option.rec`,
`List.rec`, and the recursors of indexed families such as `Eq.rec` or a length-indexed vector's.

* `RecSimple`: the condition, as a proposition;
* `exprSpecNR_recS`: the step at a spine whose head is a recursor with `RecSimple`
  (`visitRecNR_spec_idxS` after the oracle, `visitApp` and `visitConstApp`);
* `HRecQR`: `hrecQ` restated (`Nat.rec` with its conditions, or `RecSimple`);
  `hRecQR_of_hrecQ`: the old premise gives the new one;
* `stepsNR_recr_natRecS`: the field `recr` of `StepsNR` under `HRecQR`.

Counterpart: none in MetaRocq (PCUIC has no recursors).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface10

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame

/-- **A recursor of a single inductive in the simple shape**: `c = T.rec` of a single inductive
`T ≠ Nat` (with or without indices), with a recursor shape whose induction hypotheses take no
arguments and are about the last fields, which eliminates into every sort and which `visitRec` does
not keep as a constant. Counterpart: none in MetaRocq. -/
def RecSimple1 (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Prop :=
  ∃ (T : Name) (iv : InductiveVal) (cvs : List ConstructorVal) (motives : List (List Name))
    (minors : List RecMinor), rv.all = [T] ∧ c = mkRecName T ∧ T ≠ ``Nat ∧
    (evalEnvOf view cfg decls).recBlock? rv = some ([iv], cvs) ∧
    recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) ∧
    (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) ∧
    recStaysConstant cfg.nat rv ([iv]) cvs = false ∧ rv.levelParams.length ≠ iv.levelParams.length


/-- **A recursor of a block in the simple shape**: `c = T.rec` for a member `T ≠ Nat` of a block of
inductives without indices, with a recursor shape whose induction hypotheses take no arguments and
are about the last fields, which eliminates into every sort and which `visitRec` does not keep as
a constant. Counterpart: none in MetaRocq. -/
def RecMutS (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Prop :=
  ∃ (T : Name) (ivs : List InductiveVal) (cvs : List ConstructorVal) (motives : List (List Name))
    (minors : List RecMinor) (iv : InductiveVal), T ∈ rv.all ∧ c = mkRecName T ∧ T ≠ ``Nat ∧
    (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧ (∀ iv' ∈ ivs, iv'.numIndices = 0) ∧
    findDecl decls T = some (.inductInfo iv) ∧ rv.numIndices = 0 ∧
    recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) ∧
    (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) ∧
    recStaysConstant cfg.nat rv ivs cvs = false ∧ rv.levelParams.length ≠ iv.levelParams.length

/-- **A recursor in the simple shape**: of a single inductive (`RecSimple1`, with or without
indices) or of a block of inductives without indices (`RecMutS`). Counterpart: none. -/
def RecSimple (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Prop :=
  RecSimple1 view cfg decls c rv ∨ RecMutS view cfg decls c rv

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The recursor step at a recursor of a single inductive in the simple shape**: a spine (or a constant) whose head
`c` is a recursor with `RecSimple1` erases, from the restricted hypothesis at the fuel below: the
oracle's `true` gives `□`, otherwise `visitApp` reaches `visitRec` (`visitRecNR_spec_idxS`), the
arguments being translated and typed (`rec_args_typedM`). Counterpart:
`Steps.visitRec_spec`. -/
theorem exprSpecNR_recS1 (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = none)
    (hrv : findDecl decls c = some (.recInfo rv)) (hS : RecSimple1 view cfg decls c rv) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  obtain ⟨T, iv, cvs, motives, minors, hall, hcT, hTN, hblk, hsh, hihs, hnsc, hlp⟩ := hS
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
  have htyped := rec_args_typedM hG hrv hall hcT hblk hsh hihs hctx.wf hfn he hU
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
  exact visitRecNR_spec_idxS hG hRk hQfv (fun m hm x => ih.expr m (by omega) x) hrv
    (by rw [hall]; exact List.mem_singleton_self T) hcT hblk hall hTN rfl
    (RecWhred.recBlock?_single hall hblk).1 hbnd hnsc hlp hfn he ⟨U, hU⟩ hctx hargs hfA hok hR hrun

/-- **The recursor step at a recursor of a block in the simple shape**: a spine (or a constant) whose head
`c` is a recursor with `RecMutS` erases, from the restricted hypothesis at the fuel below: the
oracle's `true` gives `□`, otherwise `visitApp` reaches `visitRec` (`visitRecNR_spec_mutG`), the
arguments being translated and typed (`rec_args_typed_mutM`). Counterpart:
`StepsG.visitRec_spec_mutG`. -/
theorem exprSpecNR_recM (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = none)
    (hrv : findDecl decls c = some (.recInfo rv)) (hS : RecMutS view cfg decls c rv) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  obtain ⟨T, ivs, cvs, motives, minors, iv, hT, hcT, hTN, hblk, hni, hivT, hrni, hsh, hihs, hnsc, hlp⟩ := hS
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
  exact visitRecNR_spec_mutG hG hRk hQfv (fun m hm x => ih.expr m (by omega) x) hrv hT hcT hTN
    hblk hni hivT hrni hbnd hnsc hlp hfn he ⟨U, hU⟩ hctx hargs hfA hok hR hrun

/-- **The recursor step at a recursor in the simple shape** (`RecSimple`): `exprSpecNR_recS1` or
`exprSpecNR_recM`. Counterpart: `Steps.visitRec_spec`, `StepsG.visitRec_spec_mutG`. -/
theorem exprSpecNR_recS (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = none)
    (hrv : findDecl decls c = some (.recInfo rv)) (hS : RecSimple view cfg decls c rv) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  rcases hS with hS | hS
  · exact exprSpecNR_recS1 hG hRk hQfv hQapp ih hfn hci hca hrv hS
  · exact exprSpecNR_recM hG hRk hQfv hQapp ih hfn hci hca hrv hS

/-- **`hrecQ`, restated**: a recursor head of the fragment on which the oracle answers
`false` is `Nat.rec` with an erasable motive, at a spine of any length, or a recursor in the simple
shape (`RecSimple`). Where the spine does not hold the motive, `visitRec` binds it by η-expansion
(A40, option (a)), and the recursor's type must start with the motive's binder
(`Iface14.NatRecMotiveTy`, decidable per program; vacuous at a saturated spine). In the weaker form this
alternative asked a saturated spine and a closed motive (`motiveErasableB`; now `Iface14.motOKB`, A47). Counterpart: none (the fragment condition of the chain). -/
def HRecQR (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo)
    (Q : Lean.Expr → Prop) : Prop :=
  ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
    findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
    (c = ``Nat.rec ∧
      (∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → Iface14.motOKB decls m = true) ∧
      ((Steps.spineArgs e).length ≤ rv.numParams → Iface14.NatRecMotiveTy rv)) ∨
    RecSimple view cfg decls c rv

/-- `hrecQ` gives `HRecQR` (its first alternative): a saturated spine holds the motive, so
the condition on the recursor's type is vacuous. Counterpart: none. -/
theorem hRecQR_of_hrecQ
    (hrecQ : ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      c = ``Nat.rec ∧
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ (Steps.spineArgs e).length ∧
      ∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → motiveErasableB decls m = true) :
    HRecQR view cfg decls Q :=
  fun e c us rv ls hq hfn hrv hor =>
    have h := hrecQ e c us rv ls hq hfn hrv hor
    .inl ⟨h.1, fun m hm => Iface14.motOKB_of_closed (h.2.2 m hm), fun hl => absurd h.2.1 (by omega)⟩

/-- **The field `recr` of `StepsNR` at `Nat.rec` and at the recursors in the simple shape**
(`stepsNR_recr_natRec` with `hrecQ` replaced by `HRecQR`): at a `Nat.rec` head the
`.machine` step (`Iface14.exprSpecNR_natRecG`), at a `RecSimple` head the core's recursor step at the
restricted hypothesis (`exprSpecNR_recS`). The typing premise `htypR` is asked at `Nat.rec` heads
only. Counterpart: none at `Nat.rec`; `Steps.visitRec_spec` otherwise. -/
theorem stepsNR_recr_natRecS (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRrec : ∀ st fv, R st fv → (fv.bind fun m => m[``Nat.rec]?) = none)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hcl : ClosedDecls decls) (hm : cfg.nat = .machine)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true)
    (hrecQ : HRecQR view cfg decls Q)
    (htypR : ∀ e us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const ``Nat.rec us →
      findDecl decls ``Nat.rec = some (.recInfo rv) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
        {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      E[Γ] ⊢ ok → TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs e, ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = none)
    (hrv : findDecl decls c = some (.recInfo rv)) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  have hrun0 := hrun
  have hor2 : (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok true ∧ r = .box ∧ st' = st ∧
      ps' = ps) ∨ (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false ∧
      (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) := by
    cases e with
    | app f a => rw [visitExpr] at hrun; exact oracle_run hrun
    | const c' us' => rw [visitExpr] at hrun; exact oracle_run hrun
    | _ => simp [Lean.Expr.getAppFn] at hfn
  rcases hor2 with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, -⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  rcases hrecQ e c us rv tc.locals hq hfn hrv hor with ⟨rfl, hmot, hty⟩ | hS
  · obtain ⟨hr, hall, ivs, cvs, hblk, hstay⟩ := hNR rv hrv
    exact Iface14.exprSpecNR_natRecG hG hRk hRrec hinj hax hcl hm hQfv hQapp ih hrv hnb hci hr hall
      hblk hstay hfn hmot hty (htypR _ us rv tc.locals hq hfn hrv hor) hq hfu he ht hctx hok hR hrun0
  · exact exprSpecNR_recS hG hRk hQfv hQapp ih hfn hci hca hrv hS hq hfu he ht hctx hok hR hrun0

end

end EraseProof.Machine.Iface10
