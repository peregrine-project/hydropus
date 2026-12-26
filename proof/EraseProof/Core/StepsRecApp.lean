import EraseProof.Core.StepsRecIdxS

/-!
# The recursor step of the traversal

`visitApp` at a spine headed by a recursor of the fragment: the block case (`visitApp_rec_trail`,
through the specification of `visitRec` for mutual blocks) or the case of one inductive with
indices whose minors' induction hypotheses take no arguments and are about the last fields. The
two cases are those of `RecInFragment`.
-/

open Lean Erasure

namespace EraseProof

namespace Steps

open TravFrame
open Metalean (Defeq TypeEq EnvWF)

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- `visitApp fuel e` at the pure backend on a spine whose head is a recursor of the fragment's
shape (the recursor shape of the spine, at its head), through `visitConstApp` to the specification of
`visitRec` for mutual blocks.
Reference: `visitConstApp` (`LeanToLambdaBox/Erasure.lean:957`). -/
theorem visitApp_rec_trail (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e) (hnp : NatPlain cfg e)
    (hrf : RecShaped cfg decls e)
    (hfacts : ∃ T iv ivs cvs, rv.name = mkRecName T ∧ T ∈ rv.all ∧
        (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        (∀ iv' ∈ ivs, iv'.numIndices = 0) ∧ findDecl decls T = some (.inductInfo iv) ∧
        rv.numIndices = 0 ∧
        (∃ mm, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some mm) ∧
        (∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
          some (motives, minors) → ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
            (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) ∧
        recStaysConstant cfg.nat rv ivs cvs = false ∧
        rv.levelParams.length ≠ iv.levelParams.length)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  have hQ : ∀ {Q : Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hoccA⟩ := hQ (Q := fun x => ∀ d ls, OccursAt d ls x → InScope tc lps S d ls)
    (fun f a h => ⟨fun d ls hd => h d ls (.inl hd), fun d ls hd => h d ls (.inr hd)⟩) hocc
  obtain ⟨-, hmfA⟩ := hQ (Q := MachineFree cfg) (fun _ _ h => h) hmf
  obtain ⟨-, hnpA⟩ := hQ (Q := NatPlain cfg) (fun _ _ h => h) hnp
  obtain ⟨hrfF, hrfA⟩ := hQ (Q := RecShaped cfg decls) (fun _ _ h => h) hrf
  rw [hfn] at hrfF
  obtain ⟨T, iv, ivs, cvs, hRn, hT, hblk, hni, hivT, hrni, ⟨⟨motives, minors⟩, hsh⟩, hihs, hnsc,
    hlp⟩ := hfacts
  have hcT : c = mkRecName T := (findDecl_eq_some hrv).2.symm.trans hRn
  obtain ⟨U, hU⟩ := ht
  have htyped := rec_args_typed_mut hG hrv hT hcT hblk hsh (hihs _ _ hsh) hctx.wf hfn he hU
  have hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ MachineFree cfg a ∧
      NatPlain cfg a ∧ RecShaped cfg decls a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hoccA a ha, hmfA a ha, hnpA a ha, hrfA a ha, htyped a ha⟩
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
  exact visitRec_spec_mut hG ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩
    hrv hT hcT hblk hni hivT hrni hihs hnsc hlp hfn he ⟨U, hU⟩ hctx hsc hargs hok hrun

/-- `visitApp fuel e` at the pure backend on a spine whose head is a recursor in the old shapes
(`RecInFragment` at the head, the recursor shape of the spine): `visitApp_rec_trail` in the block case,
the step for one inductive with indices (induction hypotheses without arguments about the last
fields) in the other. -/
theorem visitApp_recOld (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e) (hnp : NatPlain cfg e)
    (hrf : RecShaped cfg decls e) (hold : RecInFragment cfg decls rv)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  have hQ : ∀ {Q : Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨hrfF, hrfA⟩ := hQ (Q := RecShaped cfg decls) (fun _ _ h => h) hrf
  rw [hfn] at hrfF
  rcases recInFragment_facts (view := view) hold with hold |
    ⟨-, T, iv, cvs, hRn, hall, hblk, hivT, hihs, hnsc, hlp, ⟨motives, minors⟩, hsh⟩
  · exact visitApp_rec_trail hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrf hold hok he ht hrun
  · exact StepsIdx.visitApp_rec_idxS hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hRn hall hblk hivT
      hsh hihs hnsc hlp hrfA hok he ht hrun

/-- **The recursor step at a head of route 6's shape** (`RecRoute6`), as a statement: the
traversal's step, proved downstream of the route-6 chain (`route6Step` in `Route6/Card6D.lean`). -/
def Route6Step : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {fuel : Nat} {e : Expr} {c : Name} {us : List Level}
    {rv : RecursorVal}, CoreEnv E B P decls view cfg → StepIH E B view cfg decls fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.recInfo rv) → RecRoute6 cfg decls rv →
    ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
      {ps ps' : PureState} {r : LBTerm},
      CtxOK E B lps Γ Δ cfg tc ps → ScopeOK view cfg decls S →
      (∀ d ls, OccursAt d ls e → InScope tc lps S d ls) → MachineFree cfg e → NatPlain cfg e →
      (∀ a ∈ spineArgs e, RecShaped cfg decls a) →
      StateOK E B (evalEnvOf view cfg decls) st →
      TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
      Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
        ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
        Grows E B (evalEnvOf view cfg decls) S st st' ps ps'

/-- `visitApp fuel e` at the pure backend on a spine whose head is a recursor of the fragment
(the recursor shape of the spine, at its head): `visitApp_recOld` at the old shapes, the step
`Route6Step` at route 6's shape. -/
theorem visitApp_rec (h6 : Route6Step) (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e) (hnp : NatPlain cfg e)
    (hrf : RecShaped cfg decls e) (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  have hQ : ∀ {Q : Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨hrfF, hrfA⟩ := hQ (Q := RecShaped cfg decls) (fun _ _ h => h) hrf
  rw [hfn] at hrfF
  rcases hrfF rv hrv with hold | h6r
  · exact visitApp_recOld hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrf hold hok he ht hrun
  · exact h6 hG ih hfn hci hca hrv h6r hctx hsc hocc hmf hnp hrfA hok he ht hrun

/-- The recursor step from the step at route 6's shape (`Route6Step`, discharged in
`Route6/Card6D.lean`): an application or a constant whose head is a recursor, which
the closure reads only in the fragment's shape, through `visitApp_rec`; when the
oracle erases the spine, the `□` rule of the erasure relation applies. -/
theorem stepsB_recOf (h6 : Route6Step) {fuel : Nat} {e : Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hG : CoreEnv E B P decls view cfg) (ih : StepIH E B view cfg decls fuel)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv)) :
    ExprSpec E B view cfg decls (fuel + 1) e := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx hsc hocc hmf hnp hrf hok he ht hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact visitExpr_box hG hctx hok he ht hor
    exact visitApp_rec h6 hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrf hok he ht hrun
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact visitExpr_box hG hctx hok he ht hor
    exact visitApp_rec h6 hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrf hok he ht hrun
  | _ => simp [Expr.getAppFn] at hfn

end

end Steps

end EraseProof
