import EraseProof.Machine.Iface6.StepsNR3
import EraseProof.Machine.Iface4.AppN

/-!
# The application steps

The induction on the fuel uses the specification `ExprSpecNR` of `visitExpr` and `MutualSpecNR` of
`visitMutual` (`Iface6/StepsN.lean`). They are asked of terms in a fragment `Q`, with a condition
`FixUs` on the occurrences of fix variables and a predicate `R` on the state. `FixUs` passes from a
spine to its head and arguments, and the hypothesis `hRk` says that runs keep `R`.

* `visitAppArgs_loopNR`: the argument loop.
* `visitConst_specNR`: the constant step from `MutualSpecNR`, for a constant that is no theorem and
  no recognized `casesOn` and emits a declaration.
* `visitApp_specNR_head`, `visitApp_specNR_const`: the two branches of `visitApp`.
* `exprSpecNR_plain`: `visitExpr` on an application or a constant, for a fragment whose constant
  heads satisfy the premises of `visitConst_specNR`, `SpecialHead` and the kername condition
  (`hhead`).

Counterpart: the `tApp` and `tConst` cases of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`), rules `erases_tApp`, `erases_tConst` (`MR E/Extract.v:101,104`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- `FixUs` passes to the head and the argument of an application. -/
theorem FixUs.app {tc : TravCtx} {lps : List Name} {f a : Lean.Expr}
    (h : FixUs tc lps (.app f a)) : FixUs tc lps f ∧ FixUs tc lps a :=
  ⟨fun d us y ho hy => h d us y (.inl ho) hy, fun d us y ho hy => h d us y (.inr ho) hy⟩

/-- `FixUs` of a constant: a fix variable named by it is at the context's levels. -/
theorem FixUs.const {tc : TravCtx} {lps : List Name} {c : Name} {us : List Level}
    (h : FixUs tc lps (.const c us)) :
    ∀ y, (tc.fixvars.bind fun m => m[c]?) = some y → us = lps.map .param :=
  fun y hy => h c us y ⟨rfl, rfl⟩ hy

/-- **The argument loop of `visitAppArgs` at the restricted hypothesis**: the state predicate of
each intermediate state follows from `hRk`.
Counterpart: the `tApp` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), iterated. -/
theorem visitAppArgs_loopNR
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {j : Nat} :
    ∀ (args : List Lean.Expr) {tf r : LBTerm} {st st' : ErasureState} {ps ps' : PureState},
    (∀ a ∈ args, ExprSpecNR E B view cfg decls R Q j a) →
    (∀ a ∈ args, Q a ∧ FixUs tc lps a) →
    (∀ a ∈ args, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
    Steps.CtxOK E B lps Γ Δ cfg tc ps →
    StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
    ErasesDepsMR E B (evalEnvOf view cfg decls) st.gdecls tf →
    (args.foldlM (fun e arg => do return LBTerm.app e (← visitExpr (m := PureM) j arg)) tf).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ∃ args', List.Forall₂ (ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ) args args' ∧
      r = mkApps tf args' ∧ ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  intro args
  induction args with
  | nil =>
    intro tf r st st' ps ps' _ _ _ _ hok _ hdf hrun
    cases hrun
    exact ⟨[], .nil, rfl, hdf, hok, LenvExt.refl, Nat.le_refl _⟩
  | cons a l ihl =>
    intro tf r st st' ps ps' hargs hqa htyp hctx hok hR hdf hrun
    rw [List.foldlM_cons, TravFrame.runPure_bind] at hrun
    obtain ⟨⟨⟨x, st₁⟩, ps₁⟩, hx, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [TravFrame.runPure_bind] at hx
    obtain ⟨⟨⟨ta, st₂⟩, ps₂⟩, ha, hx⟩ := OracleWhnf.ok_of_bind hx
    cases hx
    obtain ⟨a', hta, A, hA⟩ := htyp a (.head _)
    obtain ⟨hqa₀, hfa₀⟩ := hqa a (.head _)
    obtain ⟨hera, hdepsa, hok₂, hx₂, hn₂⟩ :=
      hargs a (.head _) hqa₀ hfa₀ hta ⟨A, hA⟩ hctx hok hR ha
    obtain ⟨args', hF, rfl, hdeps, hok', hx', hn'⟩ :=
      ihl (fun b hb => hargs b (.tail _ hb)) (fun b hb => hqa b (.tail _ hb))
        (fun b hb => htyp b (.tail _ hb)) (hctx.mono hn₂) hok₂ (hRk _ _ _ hok hok₂ hx₂ hR)
        (.app (ErasesDepsMR.ext hx₂ hdf) hdepsa) hrun
    exact ⟨ta :: args', .cons hera hF, rfl, hdeps, hok', LenvExt.trans hx₂ hx',
      Nat.le_trans hn₂ hn'⟩

/-- **The constant step at the restricted hypothesis**: from
`MutualSpecNR` at the fuels up to `j`, for a constant that is no theorem, no recognized `casesOn`
and has a declaration that emits one (`MutualSpecNR`'s premises), a successful run of
`visitConst j` on a constant that is no fix variable returns its λ□ constant.
Counterpart: the `tConst` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tConst` (`MR E/Extract.v:104`). -/
theorem visitConst_specNR {j : Nat} {c : Name} {us : List Level}
    (ihM : ∀ m ≤ j, MutualSpecNR E B view cfg decls R m c)
    (hkn : c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec)
    (hthm : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcs : casesInfo? decls c = none)
    (hemit : ∃ ci, findDecl decls c = some ci ∧
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (hcfg : tc.config = cfg) (hfx : (tc.fixvars.bind fun m => m[c]?) = none)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (hrun : (visitConst (m := PureM) j (.const c us)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    r = .const (toKername c) ∧ ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  cases j with
  | zero => rw [visitConst] at hrun; cases hrun
  | succ i =>
  rw [visitConst] at hrun
  rw [runPure_read_bind] at hrun
  rw [hfx] at hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨kn, st₁⟩, ps₁⟩, hk, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  cases i with
  | zero => rw [get_constant_kername] at hk; cases hk
  | succ h =>
  obtain ⟨hcase, huniq⟩ := get_constant_kername_ok hk
  rcases hcase with ⟨hreg, rfl, rfl⟩ | ⟨hnew, hmut⟩
  · obtain ⟨rfl, hdeps⟩ := StateOKMX.kername hok hreg hkn
    exact ⟨rfl, hdeps, hok, LenvExt.refl, Nat.le_refl _⟩
  · obtain ⟨hok', hx, hn, kn', hkn'⟩ := ihM h (by omega) hcfg hthm hcs hemit hok hR hnew hmut
    cases huniq kn' hkn'
    obtain ⟨rfl, hdeps⟩ := StateOKMX.kername hok' hkn' hkn
    exact ⟨rfl, hdeps, hok', hx, hn⟩

/-- **The application step with a head that is no constant, at the restricted hypothesis**.
Counterpart: the `tApp` case of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`), rule `erases_tApp` (`MR E/Extract.v:101`). -/
theorem visitApp_specNR_head
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {k : Nat}
    (ih : ∀ m ≤ k, ∀ e, ExprSpecNR E B view cfg decls R Q m e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr}
    (hnc : ∀ c us, e.getAppFn ≠ .const c us) (hq : Q e) (hfu : FixUs tc lps e)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hR : R st tc.fixvars)
    (hrun : (visitApp (m := PureM) (k + 1) e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hA : (e.withApp fun _ as => as) = (Steps.spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN e.getAppFn (Steps.spineArgs e).toArray = e := mkAppN_spine e
  have hQ : (Q e.getAppFn ∧ FixUs tc lps e.getAppFn) ∧
      ∀ a ∈ Steps.spineArgs e, Q a ∧ FixUs tc lps a :=
    foldl_pred (Q := fun x => Q x ∧ FixUs tc lps x)
      (fun f a h => ⟨⟨(hQapp f a h.1).1, (FixUs.app h.2).1⟩, ⟨(hQapp f a h.1).2, (FixUs.app h.2).2⟩⟩)
      (by rw [← mkAppN_toArray, hsp]; exact ⟨hq, hfu⟩)
  obtain ⟨⟨hqF, hfF⟩, hqA⟩ := hQ
  rw [visitApp] at hrun
  split at hrun
  · rename_i c us hc
    exact absurd hc (hnc c us)
  rw [withApp_eq, runPure_bind] at hrun
  obtain ⟨⟨⟨tf, st₁⟩, ps₁⟩, hf, hrun⟩ := OracleWhnf.ok_of_bind hrun
  have hnsh : ¬ SpecialHead B e.getAppFn := fun ⟨c, us, b, hc, _, _⟩ =>
    hnc c us (by rwa [getAppFn_getAppFn] at hc)
  obtain ⟨⟨f', htf, F, hF⟩, htrA⟩ := spine_typed hnsh (by rw [hsp]; exact he) ht
  obtain ⟨herf, hdf, hok₁, hx₁, hn₁⟩ :=
    ih k (Nat.le_refl _) _ hqF hfF htf ⟨F, hF⟩ hctx hok hR hf
  cases k with
  | zero => rw [visitAppArgs] at hrun; cases hrun
  | succ i =>
  rw [hA, visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun
  obtain ⟨args', hF', rfl, hdeps, hok', hx', hn'⟩ :=
    visitAppArgs_loopNR hRk (Steps.spineArgs e) (fun a _ => ih i (by omega) a) hqA htrA
      (hctx.mono hn₁) hok₁ (hRk _ _ _ hok hok₁ hx₁ hR) hdf hrun
  have hns : ¬ SpecialSpine (evalEnvOf view cfg decls) e.getAppFn := by
    rintro ⟨c, us, hc, -⟩
    exact hnc c us (by rwa [getAppFn_getAppFn] at hc)
  have her := ErasesMR.foldl_app hF' hns herf
  rw [← mkAppN_toArray, hsp] at her
  exact ⟨her, hdeps, hok', LenvExt.trans hx₁ hx', Nat.le_trans hn₁ hn'⟩

/-- **The application step with a constant head, at the restricted hypothesis**: the
head by `visitConst_specNR` (premises `hthm`, `hemit` of
`MutualSpecNR`), a fix-variable head at the definition's own levels from `FixUs`, the arguments by
`visitAppArgs_loopNR`. Counterpart: the `tApp` and `tConst` cases of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`), rules `erases_tApp`, `erases_tConst` (`MR E/Extract.v:101,104`). -/
theorem visitApp_specNR_const
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {k : Nat}
    (ih : ∀ m ≤ k, ∀ e, ExprSpecNR E B view cfg decls R Q m e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr} {c : Name} {us : List Level}
    (hc : e.getAppFn = .const c us)
    (ihM : ∀ m ≤ k, MutualSpecNR E B view cfg decls R m c)
    (hkn : c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec)
    (hplain : casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv))
    (hthm : ∀ v, findDecl decls c ≠ some (.thmInfo v))
    (hemit : ∃ ci, findDecl decls c = some ci ∧
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    (hnsh : ¬ SpecialHead B e.getAppFn)
    (hq : Q e) (hfu : FixUs tc lps e) (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hR : R st tc.fixvars)
    (hrun : (visitApp (m := PureM) (k + 1) e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hA : (e.withApp fun _ as => as) = (Steps.spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN e.getAppFn (Steps.spineArgs e).toArray = e := mkAppN_spine e
  have hQ : (Q e.getAppFn ∧ FixUs tc lps e.getAppFn) ∧
      ∀ a ∈ Steps.spineArgs e, Q a ∧ FixUs tc lps a :=
    foldl_pred (Q := fun x => Q x ∧ FixUs tc lps x)
      (fun f a h => ⟨⟨(hQapp f a h.1).1, (FixUs.app h.2).1⟩, ⟨(hQapp f a h.1).2, (FixUs.app h.2).2⟩⟩)
      (by rw [← mkAppN_toArray, hsp]; exact ⟨hq, hfu⟩)
  obtain ⟨⟨-, hfF⟩, hqA⟩ := hQ
  have hfixus : ∀ y, (tc.fixvars.bind fun m => m[c]?) = some y → us = lps.map .param :=
    FixUs.const (hc ▸ hfF)
  obtain ⟨hcs, hca, hcq, hcr⟩ := hplain
  have hncs : (evalEnvOf view cfg decls).casesOn? c = none := by
    simp [EvalEnv.casesOn?, evalEnvOf, hcs]
  have hnctor : ∀ cv, findDecl decls c ≠ some (.ctorInfo cv) := fun cv hcv => by
    have : ctorArity? decls c = some (cv.numParams + cv.numFields) := by
      unfold ctorArity?
      rw [show findConst decls c = findDecl decls c from rfl, hcv]
    rw [hca] at this; cases this
  have hat : (evalEnvOf view cfg decls).isAtom c = false := by
    cases ha : (evalEnvOf view cfg decls).isAtom c with
    | false => rfl
    | true =>
      cases Pure.isErasable_atom (σ := evalEnvOf view cfg decls) rfl
        (AtomSpine.of_getAppFn ha hc) hor
  have hspec : specialArity (evalEnvOf view cfg decls) c = none := by
    cases hci : findDecl decls c with
    | none =>
      unfold specialArity
      rw [show (evalEnvOf view cfg decls).decls = decls from rfl, hci, hncs]
      rfl
    | some ci =>
      cases ci with
      | ctorInfo cv => exact absurd hci (hnctor cv)
      | quotInfo qv => simp [specialArity, evalEnvOf, hci, hcq qv hci]
      | recInfo rv => exact absurd hci (hcr rv)
      | _ =>
        unfold specialArity
        rw [show (evalEnvOf view cfg decls).decls = decls from rfl, hci, hncs]
        rfl
  have htrA := (spine_typed hnsh (by rw [hsp]; exact he) ht).2
  have hns : ¬ SpecialSpine (evalEnvOf view cfg decls) e.getAppFn := by
    rintro ⟨c', us', hc', hsp'⟩
    rw [hc] at hc'
    cases hc'
    rcases hsp' with ⟨cv, hcv⟩ | hcs' | ⟨qv, hqv, hsq⟩ | ⟨rv, hrv⟩
    · exact hnctor cv hcv
    · rw [hncs] at hcs'; cases hcs'
    · rw [hcq qv hqv] at hsq; cases hsq
    · exact hcr rv hrv
  rw [visitApp] at hrun
  split at hrun
  · rename_i c₀ us₀ hc₀
    rw [hc] at hc₀
    cases hc₀
    cases k with
    | zero => rw [visitConstApp] at hrun; cases hrun
    | succ j =>
    rw [visitConstApp, withApp_eq] at hrun
    split at hrun
    · rename_i c' us' hc'
      rw [hc] at hc'
      cases hc'
      rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) c) :
          EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
        show Except.ok ((casesInfo? decls c, st), ps) = _; rw [hcs], ok_bind'] at hrun
      dsimp only at hrun
      rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) c) :
          EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
        show Except.ok ((ctorArity? decls c, st), ps) = _; rw [hca], ok_bind'] at hrun
      dsimp only at hrun
      rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) c) :
          EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
            .ok ((findConst decls c, st), ps) from rfl, ok_bind'] at hrun
      dsimp only at hrun
      split at hrun
      · rename_i q _ _ _ heq
        cases hcq _ heq
      · rename_i q _ _ _ heq
        cases hcq _ heq
      · rename_i rv heq
        exact absurd heq (hcr rv)
      rw [runPure_bind] at hrun
      obtain ⟨⟨⟨tf, st₁⟩, ps₁⟩, hf, hrun⟩ := OracleWhnf.ok_of_bind hrun
      rw [hc] at hf
      cases j with
      | zero => rw [visitConst] at hf; cases hf
      | succ i =>
      rw [hA, visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun
      rcases hfx : tc.fixvars.bind (fun m => m[c]?) with _ | y
      · obtain ⟨rfl, hdf, hok₁, hx₁, hn₁⟩ := visitConst_specNR (fun m hm => ihM m (by omega))
          hkn hthm hcs hemit hctx.config hfx hok hR hf
        obtain ⟨args', hF', rfl, hdeps, hok', hx', hn'⟩ :=
          visitAppArgs_loopNR hRk (Steps.spineArgs e) (fun a _ => ih i (by omega) a) hqA
            htrA (hctx.mono hn₁) hok₁ (hRk _ _ _ hok hok₁ hx₁ hR) hdf hrun
        have her := ErasesMR.foldl_app hF' hns
          (by rw [hc]; exact .const (us := us) hat hspec fun rv hrv => hcr rv hrv)
        rw [← mkAppN_toArray, hsp] at her
        exact ⟨her, hdeps, hok', LenvExt.trans hx₁ hx', Nat.le_trans hn₁ hn'⟩
      · rw [visitConst_fix_run hfx] at hf
        cases hf
        obtain ⟨-, t₀, ht₀, hF⟩ := hctx.fixvars c y hfx
        have hus := hfixus y hfx
        subst hus
        obtain ⟨args', hF', rfl, hdeps, hok', hx', hn'⟩ :=
          visitAppArgs_loopNR hRk (Steps.spineArgs e) (fun a _ => ih i (by omega) a) hqA
            htrA hctx hok hR .fvar hrun
        have her := ErasesMR.foldl_app hF' hns (by rw [hc]; exact .fixVar hat ht₀ hF)
        rw [← mkAppN_toArray, hsp] at her
        exact ⟨her, hdeps, hok', hx', hn'⟩
    · rename_i hne
      exact absurd hc (hne c us)
  · rename_i hnc
    exact absurd hc (hnc c us)

/-- **`visitApp` at the restricted hypothesis**: either branch of `visitApp`, by the head
(`visitApp_specNR_const` for a constant head with the fragment's premises `hhead`,
`visitApp_specNR_head` otherwise). Counterpart: the `tApp` and `tConst` cases of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem visitApp_specNR
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧ ¬ SpecialHead B (.const c us) ∧
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    {fuel : Nat} (ih : StepIHNR E B view cfg decls R Q fuel)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr}
    (hpl : ∀ c us, e.getAppFn = .const c us →
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv))
    (hq : Q e) (hfu : FixUs tc lps e)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hR : R st tc.fixvars)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ k =>
  by_cases hcx : ∃ c us, e.getAppFn = .const c us
  · obtain ⟨c, us, hc⟩ := hcx
    obtain ⟨hcs, hca, hcq, hcr⟩ := hpl c us hc
    obtain ⟨hkn, hnsh, hthm, hemit⟩ := hhead e c us tc.locals hq hc hcs hca hcq hcr hor
    exact visitApp_specNR_const hRk hQapp (k := k) (fun m hm => ih.expr m (by omega)) hc
      (fun m hm => ih.mutDecl m (by omega) c) hkn (hpl c us hc) hthm hemit (by rw [hc]; exact hnsh)
      hq hfu he ht hor hctx hok hR hrun
  · exact visitApp_specNR_head hRk hQapp (k := k) (fun m hm => ih.expr m (by omega))
      (fun c us h => hcx ⟨c, us, h⟩) hq hfu he ht hctx hok hR hrun

/-- **The plain application step at the restricted hypothesis**: an application or a
constant whose head is no constructor, recognized `casesOn`, quotient constant with an arity or
recursor; the oracle's `true` gives `□`, otherwise `visitApp_specNR`. Counterpart: the `tApp` and
`tConst` cases of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), rules `erases_tApp`,
`erases_tConst` (`MR E/Extract.v:101,104`). -/
theorem exprSpecNR_plain (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧ ¬ SpecialHead B (.const c us) ∧
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    {fuel : Nat} {e : Lean.Expr} (ih : StepIHNR E B view cfg decls R Q fuel)
    (hae : (e.isApp || e.isConst) = true)
    (hpl : ∀ c us, e.getAppFn = .const c us →
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv)) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  cases e <;> simp only [Lean.Expr.isApp, Lean.Expr.isConst, Bool.or_false, Bool.false_or,
    Bool.or_self, Bool.false_eq_true] at hae <;>
  · rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitApp_specNR hRk hQapp hhead ih hpl hq hfu he ht hor hctx hok hR hrun

end

end EraseProof.Machine.Iface6
