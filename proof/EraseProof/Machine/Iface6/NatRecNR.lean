import EraseProof.Machine.Iface6.CasesSatNR
import EraseProof.Machine.Iface4.NatRecX
import EraseProof.Machine.Iface14.MotOpen

/-!
# The `Nat.rec` step

Under `nat := .machine` a saturated spine with head `Nat.rec` erases to the λ□ constant `Nat.rec`
applied to the erasures of its arguments, with `□` for the motive. The induction hypothesis is
`ExprSpecNR` (`Iface6/StepsN.lean`).

* `visitAppArgs_loopNRB`: the argument loop, with the result `□` at the position of the motive.
* `visitRec_natRec_stepNRX`: a run of `visitRec` at such a spine.
* `exprSpecNR_natRecF`: `visitExpr` at such a spine, at every fuel.

Counterpart: none (the machine encoding of `Nat.rec`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The argument loop with `□` at a position, at the restricted hypothesis**.
Counterpart: none. -/
theorem visitAppArgs_loopNRB
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {j : Nat} :
    ∀ (args : List Lean.Expr) (i : Nat) {tf r : LBTerm} {st st' : ErasureState}
      {ps ps' : PureState},
    (∀ a ∈ args, ExprSpecNR E B view cfg decls R Q j a) →
    (∀ a ∈ args, Q a ∧ FixUs tc lps a) →
    (∀ m, args[i]? = some m → MotiveBoxN E B view cfg decls tc j m) →
    (∀ a ∈ args, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
    Steps.CtxOK E B lps Γ Δ cfg tc ps →
    StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
    ErasesDepsMR E B (evalEnvOf view cfg decls) st.gdecls tf →
    (args.foldlM (fun e arg => do return LBTerm.app e (← visitExpr (m := PureM) j arg)) tf).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ∃ args', List.Forall₂ (ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ) args args' ∧
      r = mkApps tf args' ∧ ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ (∀ m, args'[i]? = some m → m = .box) := by
  intro args
  induction args with
  | nil =>
    intro i tf r st st' ps ps' _ _ _ _ _ hok _ hdf hrun
    cases hrun
    exact ⟨[], .nil, rfl, hdf, hok, fun m hm => by simp at hm⟩
  | cons a l ihl =>
    intro i tf r st st' ps ps' hargs hqa hmot htyp hctx hok hR hdf hrun
    rw [List.foldlM_cons, TravFrame.runPure_bind] at hrun
    obtain ⟨⟨⟨x, st₁⟩, ps₁⟩, hx, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [TravFrame.runPure_bind] at hx
    obtain ⟨⟨⟨ta, st₂⟩, ps₂⟩, ha, hx⟩ := OracleWhnf.ok_of_bind hx
    cases hx
    obtain ⟨a', hta, A, hA⟩ := htyp a (.head _)
    obtain ⟨hera, hdepsa, hok₂, hx₂, hn₂⟩ := hargs a (.head _) (hqa a (.head _)).1 (hqa a (.head _)).2 hta ⟨A, hA⟩ hctx hok hR ha
    have hdf₂ : ErasesDepsMR E B (evalEnvOf view cfg decls) st₂.gdecls (.app tf ta) :=
      .app (ErasesDepsMR.ext hx₂ hdf) hdepsa
    cases i with
    | zero =>
      have hbox := hmot a rfl hok ha
      obtain ⟨args', hF, rfl, hdeps, hok', -, -⟩ :=
        visitAppArgs_loopNR hRk l (fun b hb => hargs b (.tail _ hb)) (fun b hb => hqa b (.tail _ hb))
          (fun b hb => htyp b (.tail _ hb)) (hctx.mono hn₂) hok₂ (hRk _ _ _ hok hok₂ hx₂ hR) hdf₂ hrun
      exact ⟨ta :: args', .cons hera hF, rfl, hdeps, hok', fun m hm => by
        simp at hm; rw [← hm, hbox]⟩
    | succ i =>
      obtain ⟨args', hF, rfl, hdeps, hok', hb⟩ := ihl i (fun b hb => hargs b (.tail _ hb))
        (fun b hb => hqa b (.tail _ hb))
        (fun m hm => hmot m (by simpa using hm)) (fun b hb => htyp b (.tail _ hb)) (hctx.mono hn₂)
        hok₂ (hRk _ _ _ hok hok₂ hx₂ hR) hdf₂ hrun
      exact ⟨ta :: args', .cons hera hF, rfl, hdeps, hok', fun m hm => hb m (by simpa using hm)⟩

/-- **The recursor step at `Nat.rec` at the restricted hypothesis**: the
arguments are visited from the state after `ensureNatRecMachine`, whose predicate `hRk` keeps.
Counterpart: none. -/
theorem visitRec_natRec_stepNRX
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    {P : List ConstantInfo} {j : Nat} {rv : RecursorVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal} {us : List Level} {as : List Lean.Expr}
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv decls P) (hinj : KernameInj decls)
    (hirr : ∀ iv, (∃ ci ∈ decls, ci = .inductInfo iv) → cfg.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci)
    (hbn : BlockNamesInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hrc : findDecl decls ``Nat.rec = some (.recInfo rv))
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hcfg : tc.config = cfg) (hm : cfg.nat = .machine) (hr : rv.name = ``Nat.rec)
    (hall : rv.all = [``Nat])
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hstay : recStaysConstant cfg.nat rv ivs cvs = true)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.rec]?) = none)
    (hsat : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ as.length)
    (hargs : ∀ a ∈ as, ExprSpecNR E B view cfg decls R Q j a)
    (hqa : ∀ a ∈ as, Q a ∧ FixUs tc lps a)
    (hmot : ∀ m, as[rv.numParams]? = some m → MotiveBoxN E B view cfg decls tc j m)
    (htyp : ∀ a ∈ as, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hctx : Steps.CtxOK E B lps Γ Δ cfg tc ps)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (hrun : (visitRec (m := PureM) (j + 2) rv (mkAppN (.const ``Nat.rec us) as.toArray)).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const ``Nat.rec us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hfn := Pipeline.Spec.getAppFn_mkAppN_const' ``Nat.rec us as
  obtain ⟨st₂, ok₂, hx₂, hd₂, hva⟩ := visitRec_natRec_runNX (fuel := j + 1) henv hE hsub hinj hirr
    hph hbn hax hrc hnb hcfg hm hr hblk hstay hfn hfx hok hrun
  have hA : ((mkAppN (.const ``Nat.rec us) as.toArray).withApp fun _ as => as) = as.toArray := by
    grind [withApp_toList, steps_spineArgs_eq, Pipeline.Spec.spineArgs_mkAppN]
  rw [stayArgs_sat (by rw [steps_spineArgs_eq, Pipeline.Spec.spineArgs_mkAppN]; exact hsat), hA,
    visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hva
  obtain ⟨args', hF, rfl, hdeps, hok', hbox⟩ :=
    visitAppArgs_loopNRB hRk as rv.numParams hargs hqa hmot htyp hctx ok₂
      (hRk _ _ _ hok ok₂ hx₂ hR) hd₂ hva
  obtain ⟨args'', hF', heq, -, -, hx', hn'⟩ :=
    visitAppArgs_loopNR hRk as hargs hqa htyp hctx ok₂ (hRk _ _ _ hok ok₂ hx₂ hR) hd₂ hva
  exact ⟨ErasesMR.natRec (show findDecl (evalEnvOf view cfg decls).decls ``Nat.rec = _ from hrc)
    hall hsat hF.length_eq (forall₂_getElem? hF) hbox, hdeps, hok', LenvExt.trans hx₂ hx', hn'⟩

/-- **The `Nat.rec` step at the restricted hypothesis** (`argSpecN_natRec`, stated as
`ExprSpecNR`): the context's fix variables exclude `Nat.rec` by the state predicate (`hRrec`), the
arguments' typed translations come from the spine's (`htyp`). Counterpart: none. -/
theorem exprSpecNR_natRec {P : List ConstantInfo} (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRrec : ∀ st fv, R st fv → (fv.bind fun m => m[``Nat.rec]?) = none)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hcl : ClosedDecls decls) (hm : cfg.nat = .machine) {Q : Lean.Expr → Prop}
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {j : Nat}
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q (j + 1) e) {rv : RecursorVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hrc : findDecl decls ``Nat.rec = some (.recInfo rv))
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hcs : casesInfo? decls ``Nat.rec = none) (hr : rv.name = ``Nat.rec)
    (hall : rv.all = [``Nat])
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hstay : recStaysConstant cfg.nat rv ivs cvs = true) {f a : Lean.Expr} {us : List Level}
    (hfn : (Lean.Expr.app f a).getAppFn = .const ``Nat.rec us)
    (hsat : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤
      (Steps.spineArgs (.app f a)).length)
    (hmot : ∀ m, (Steps.spineArgs (.app f a))[rv.numParams]? = some m →
      EraseProof.Machine.Iface14.motOKB decls m = true)
    (htyp : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      E[Γ] ⊢ ok → TrM E B lps Γ Δ (.app f a) t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs (.app f a), ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A) :
    ExprSpecNR E B view cfg decls R Q (j + 6) (.app f a) := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  have hfx := hRrec _ _ hR
  have htyp' := htyp hctx.wf he ht
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  have hsp : mkAppN (.const ``Nat.rec us) (Steps.spineArgs (.app f a)).toArray = .app f a := by
    rw [← hfn]; exact mkAppN_spine _
  have hQ : Q (Lean.Expr.app f a).getAppFn ∧ ∀ x ∈ Steps.spineArgs (.app f a), Q x :=
    foldl_pred hQapp (by rw [← mkAppN_toArray, mkAppN_spine]; exact hq)
  have hFU : FixUs tc lps (Lean.Expr.app f a).getAppFn ∧
      ∀ x ∈ Steps.spineArgs (.app f a), FixUs tc lps x :=
    foldl_pred (Q := FixUs tc lps) (fun _ _ h => FixUs.app h)
      (by rw [← mkAppN_toArray, mkAppN_spine]; exact hfu)
  have hca : ctorArity? decls ``Nat.rec = none := by
    unfold ctorArity?
    rw [show findConst decls ``Nat.rec = findDecl decls ``Nat.rec from rfl, hrc]
  rw [visitApp] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne _ us)
  rw [visitConstApp, withApp_eq] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne _ us)
  rename_i c' us' hc'
  rw [hfn] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((casesInfo? decls ``Nat.rec, st), ps) = _; rw [hcs], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((ctorArity? decls ``Nat.rec, st), ps) = _; rw [hca], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.recInfo rv), st), ps) by
    show Except.ok ((findConst decls ``Nat.rec, st), ps) = _
    rw [show findConst decls ``Nat.rec = findDecl decls ``Nat.rec from rfl, hrc], ok_bind'] at hrun
  dsimp only at hrun
  rw [← hsp] at hrun
  have h := visitRec_natRec_stepNRX hRk (j := j + 1) (us := us) (as := Steps.spineArgs (.app f a))
    hG.prog hG.wf hG.sub hinj hG.irr hG.phase hG.bn hax hrc hnb hctx.config hm hr hall hblk hstay
    hfx hsat (fun x _ => ih x) (fun x hx => ⟨hQ.2 x hx, hFU.2 x hx⟩)
    (fun m hm' => EraseProof.Machine.Iface14.motiveBoxN_of_OK hcl (hmot m hm')) htyp' hctx hok hR hrun
  rw [hsp] at h
  exact h


/-- **The `Nat.rec` step at every fuel**, from the induction hypothesis `StepIHNR`: below the fuel
that reaches `visitRec_natRec_stepNRX` the run fails (`visitApp 0`, `visitConstApp 0`,
`visitRec 0`, and `visitRec 1` whose arguments would be visited at fuel `0`). Counterpart:
none. -/
theorem exprSpecNR_natRecF {P : List ConstantInfo} (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRrec : ∀ st fv, R st fv → (fv.bind fun m => m[``Nat.rec]?) = none)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hcl : ClosedDecls decls) (hm : cfg.nat = .machine) {Q : Lean.Expr → Prop}
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (ih : StepIHNR E B view cfg decls R Q fuel) {rv : RecursorVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hrc : findDecl decls ``Nat.rec = some (.recInfo rv))
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hcs : casesInfo? decls ``Nat.rec = none) (hr : rv.name = ``Nat.rec)
    (hall : rv.all = [``Nat])
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hstay : recStaysConstant cfg.nat rv ivs cvs = true) {f a : Lean.Expr} {us : List Level}
    (hfn : (Lean.Expr.app f a).getAppFn = .const ``Nat.rec us)
    (hsat : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤
      (Steps.spineArgs (.app f a)).length)
    (hmot : ∀ m, (Steps.spineArgs (.app f a))[rv.numParams]? = some m →
      EraseProof.Machine.Iface14.motOKB decls m = true)
    (htyp : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      E[Γ] ⊢ ok → TrM E B lps Γ Δ (.app f a) t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs (.app f a), ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) (.app f a) := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  have hfx := hRrec _ _ hR
  have htyp' := htyp hctx.wf he ht
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  have hsp : mkAppN (.const ``Nat.rec us) (Steps.spineArgs (.app f a)).toArray = .app f a := by
    rw [← hfn]; exact mkAppN_spine _
  have hQ : Q (Lean.Expr.app f a).getAppFn ∧ ∀ x ∈ Steps.spineArgs (.app f a), Q x :=
    foldl_pred hQapp (by rw [← mkAppN_toArray, mkAppN_spine]; exact hq)
  have hFU : FixUs tc lps (Lean.Expr.app f a).getAppFn ∧
      ∀ x ∈ Steps.spineArgs (.app f a), FixUs tc lps x :=
    foldl_pred (Q := FixUs tc lps) (fun _ _ h => FixUs.app h)
      (by rw [← mkAppN_toArray, mkAppN_spine]; exact hfu)
  have hca : ctorArity? decls ``Nat.rec = none := by
    unfold ctorArity?
    rw [show findConst decls ``Nat.rec = findDecl decls ``Nat.rec from rfl, hrc]
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ k =>
  rw [visitApp] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne _ us)
  cases k with
  | zero => rw [visitConstApp] at hrun; cases hrun
  | succ k' =>
  rw [visitConstApp, withApp_eq] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne _ us)
  rename_i c' us' hc'
  rw [hfn] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((casesInfo? decls ``Nat.rec, st), ps) = _; rw [hcs], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((ctorArity? decls ``Nat.rec, st), ps) = _; rw [hca], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.recInfo rv), st), ps) by
    show Except.ok ((findConst decls ``Nat.rec, st), ps) = _
    rw [show findConst decls ``Nat.rec = findDecl decls ``Nat.rec from rfl, hrc], ok_bind'] at hrun
  dsimp only at hrun
  rw [← hsp] at hrun
  cases k' with
  | zero => rw [visitRec] at hrun; cases hrun
  | succ k'' =>
  cases k'' with
  | zero =>
    obtain ⟨_, _, _, _, hva⟩ := visitRec_natRec_runNX (fuel := 0) hG.prog hG.wf hG.sub hinj hG.irr
      hG.phase hG.bn hax hrc hnb hctx.config hm hr hblk hstay
      (Pipeline.Spec.getAppFn_mkAppN_const' ``Nat.rec us _) hfx hok hrun
    rw [stayArgs_sat (by rw [hsp]; exact hsat), visitAppArgs] at hva
    cases hva
  | succ j' =>
  have h := visitRec_natRec_stepNRX hRk (j := j') (us := us) (as := Steps.spineArgs (.app f a))
    hG.prog hG.wf hG.sub hinj hG.irr hG.phase hG.bn hax hrc hnb hctx.config hm hr hall hblk hstay
    hfx hsat (fun x _ => ih.expr j' (by omega) x) (fun x hx => ⟨hQ.2 x hx, hFU.2 x hx⟩)
    (fun m hm' => by
      cases j' with
      | zero => intro _ _ _ _ _ _ h; rw [visitExpr] at h; cases h
      | succ j'' => exact EraseProof.Machine.Iface14.motiveBoxN_of_OK hcl (hmot m hm')) htyp' hctx hok hR hrun
  rw [hsp] at h
  exact h

end

end EraseProof.Machine.Iface6
