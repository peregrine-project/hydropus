import EraseProof.Core.StepsRecGenC

/-!
# Typed minor premises of a recursor spine

`MinorsTyped E Γ B Δ rv e` is a property of a spine `e` of the recursor `rv`: every translation of
an argument of `e` at the position of a minor premise is typed in the context `Γ`. This file only
defines it. It does not follow directly from the typing of the spine. Metalean's recursor node may
hold a minor premise wrapped in a λ-telescope (`Metalean.Frontend.wrapCase`), and the typing of the
node then types the wrapper, not the minor premise (see `Core/Route6/Card3M.lean`). Counterpart:
none (PCUIC keeps constructor arguments in declaration order, so MetaRocq's erasure proof has no
wrapper).
-/

open Lean Erasure EraseProof
open Metalean (Defeq TypeEq EnvWF Head)

namespace EraseProof.MinorCheck

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The minors of a recursor spine are typed**: every translation of a Lean argument at a
minor's position (after the parameters and motives, before the indices) is typed in `Γ`. -/
def MinorsTyped (E : Metalean.Env ζ) {lps : List Name} {n : Nat}
    (Γ : Metalean.Ctx ζ lps.length 0 n) (B : Binds ζ) (Δ : MLCtx ζ lps.length n)
    (rv : RecursorVal) (e : Lean.Expr) : Prop :=
  ∀ j a, (Steps.spineArgs e)[j]? = some a → rv.numParams + rv.numMotives ≤ j →
    j < rv.numParams + rv.numMotives + rv.numMinors →
    ∀ a', TrM E B lps Γ Δ a a' → ∃ T, E[Γ] ⊢ a' : T

/-- The check implies the typing (`minorTypedB_sound`). -/
theorem minorsTyped_of_checked {hE : EnvWF E} {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {hΓ : E[Γ] ⊢ ok} {Δ : MLCtx ζ lps.length n}
    {rv : RecursorVal} {e : Lean.Expr} (h : MinorsChecked hE hΓ B Δ rv e) :
    MinorsTyped E Γ B Δ rv e :=
  fun j a ha h1 h2 a' ha' => minorTypedB_sound (h j a ha h1 h2 a' ha')

/-- **The static step of a recursor spine with induction hypotheses at any field position, from
the typing of its minors** (`rec_args_typedC` with `MinorsTyped` in place of the check). -/
theorem rec_args_typedT (hG : Steps.CoreEnv E B P decls view cfg) {c : Name}
    {us : List Level} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
    {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t U : Metalean.Expr ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    (hfn : e.getAppFn = .const c us) (he : TrM E B lps Γ Δ e t) (ht : E[Γ] ⊢ t : U)
    (hchk : MinorsTyped E Γ B Δ rv e) :
    ∀ a ∈ Steps.spineArgs e, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, -⟩ := hIB.recr s
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hfn]; exact Steps.mkAppN_spine e
  have he' := he
  rw [← hsp] at he'
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hBc rfl he'
  have htyped : ∀ a' ∈ as', ∃ A, E[Γ] ⊢ a' : A := by
    cases hsat with
    | recrEta => exact (InstPre.appList_inv ht).2
    | recrSat mo A rest mins hRL hls hmo hw =>
      obtain ⟨⟨F, hF⟩, hrest⟩ := InstPre.appList_inv ht
      obtain ⟨-, hps, hms, -, his, hmaj⟩ := Metalean.Defeq.recr_typed hG.wf hF
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
        obtain ⟨b, rfl⟩ := Metalean.IndSig.RecrBinder.resolve_surjective i
        cases b with
        | param p => exact ⟨_, hps p⟩
        | motive t => exact ⟨_, hms t⟩
        | case t c =>
          have hjl : ((Metalean.IndSig.RecrBinder.case (s := s) t c).resolve).val <
              (List.ofFn A).length := by rw [List.length_ofFn]; exact Fin.isLt _
          have hj : (List.ofFn A ++ rest)[((Metalean.IndSig.RecrBinder.case (s := s) t c).resolve).val]? =
              some (A (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve) := by
            rw [List.getElem?_append_left hjl, List.getElem?_ofFn]
            simp only [Fin.is_lt, ↓reduceDIte]
          obtain ⟨a₀, ha₀⟩ : ∃ a₀, (Steps.spineArgs e)[((Metalean.IndSig.RecrBinder.case
              (s := s) t c).resolve).val]? = some a₀ :=
            ⟨_, List.getElem?_eq_getElem (by rw [hlen]; simp at hjl ⊢; omega)⟩
          have hval : ((Metalean.IndSig.RecrBinder.case (s := s) t c).resolve).val =
              ι.nparams + ι.nsorts + (Fin.encodeSigma ι.nctors ⟨t, c⟩).val := by
            simp [Metalean.IndSig.motivesEnd]
          have hlt := (Fin.encodeSigma ι.nctors ⟨t, c⟩).isLt
          have hmin : (Rs s).numMinors = Fin.sum ι.nctors := by
            rw [hRmin, CasesWhred.fin_sum_eq]
          exact hchk _ a₀ ha₀ (by rw [hval, hRnp, hRnm]; omega)
            (by rw [hval, hRnp, hRnm, hmin]; omega) _ (hargs _ a₀ _ ha₀ hj)
        | index i => exact ⟨_, his i⟩
        | major => exact ⟨_, hmaj⟩
      · exact hrest a ha
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
  exact ⟨a', hargs i a a' hi ha', htyped a' (List.mem_of_getElem? ha')⟩

/-- **The corrected hook of route 5**: every recursor spine that is translated and typed in a
context of the program has its minors' translations typed there. -/
def TravMinorsTyped (E : Metalean.Env ζ) (B : Binds ζ) (decls : List ConstantInfo) : Prop :=
  ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    (_hΓ : E[Γ] ⊢ ok) {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {t : Metalean.Expr ζ lps.length n} {c : Name} {us : List Level} {rv : RecursorVal},
    e.getAppFn = .const c us → findDecl decls c = some (.recInfo rv) →
    TrM E B lps Γ Δ e t → (∃ U, E[Γ] ⊢ t : U) → MinorsTyped E Γ B Δ rv e

/-- The hook with the check implies the corrected hook. -/
theorem travMinorsTyped_of_checked (hE : EnvWF E) (h : TravMinorsChecked E B decls) :
    TravMinorsTyped E B decls := by
  intro _ _ _ hΓ _ _ _ _ _ _ hfn hrv he ht
  exact minorsTyped_of_checked (h hE hΓ hfn hrv he ht)

end EraseProof.MinorCheck

open EraseProof.Steps EraseProof.RecFix EraseProof.MutFrag
open EraseProof.TravFrame

namespace EraseProof.StepsG

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The recursor step at a block whose induction hypotheses precede a field, from the typing of
the minors** (`visitApp_rec_mutC` with `MinorCheck.MinorsTyped` in place of the check). -/
theorem visitApp_rec_mutT (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e) (hnp : NatPlain cfg e)
    {T : Name} {iv : InductiveVal} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hRn : rv.name = mkRecName T) (hT : T ∈ rv.all)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hni : ∀ iv' ∈ ivs, iv'.numIndices = 0)
    (hivT : findDecl decls T = some (.inductInfo iv)) (hrni : rv.numIndices = 0)
    (hbnd : ∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors) → ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hnsc : recStaysConstant cfg.nat rv ivs cvs = false)
    (hlp : rv.levelParams.length ≠ iv.levelParams.length)
    (hrfA : ∀ a ∈ spineArgs e, RecShaped cfg decls a) (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hchk : MinorCheck.MinorsTyped E Γ B Δ rv e)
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
  have hcT : c = mkRecName T := (findDecl_eq_some hrv).2.symm.trans hRn
  obtain ⟨U, hU⟩ := ht
  have htyped := MinorCheck.rec_args_typedT hG hrv hT hcT hblk hctx.wf hfn he hU hchk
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
  exact visitRec_spec_mutG hG ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩
    hrv hT hcT hblk hni hivT hrni hbnd hnsc hlp hfn he ⟨U, hU⟩ hctx hsc hargs hok hrun

/-- **The recursor step of the traversal under the widened test, given the corrected hook**
(`visitApp_recC` with `MinorCheck.TravMinorsTyped`). -/
theorem visitApp_recT (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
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
    (hook : MinorCheck.TravMinorsTyped E B decls)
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
    exact visitApp_rec_mutT hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hRn hT hblk hni hivT hrni
      hbnd hnsc hlp hrfA hok he ht (hook hctx.wf hfn hrv he ht) hrun

/-- **The corrected hook holds of a closure without recursors** (vacuously): it is
satisfiable. -/
theorem travMinorsTyped_of_noRec (h : ∀ c rv, findDecl decls c ≠ some (.recInfo rv)) :
    MinorCheck.TravMinorsTyped E B decls := by
  intro _ _ _ _ _ _ _ _ _ _ _ hrv
  exact absurd hrv (h _ _)

end EraseProof.StepsG
