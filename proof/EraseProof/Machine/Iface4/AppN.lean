import EraseProof.Machine.Iface4.ConstN
import EraseProof.Machine.Iface4.LamN

/-!
# The erasure of an application spine

`ErasesMR.foldl_app`: let `f` be a term that is no special spine (`SpecialSpine`) and erases to `tf`,
and let `a₁, …, aₙ` erase to `a₁', …, aₙ'`. Then `f a₁ … aₙ` erases to `tf a₁' … aₙ'`. The proof
applies the rule `ErasesMR.app` once per argument.

Counterpart: MetaRocq's rule `erases_tApp` (`MR E/Extract.v:101`), iterated.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}

/-- **The erasure of a spine**: a head that is no special spine, erased to `tf`,
applied to pointwise erasures of the arguments, erases to `mkApps tf args'`.
Counterpart: MetaRocq's rule `erases_tApp` (`MR E/Extract.v:101`), iterated. -/
theorem ErasesMR.foldl_app {args : List Lean.Expr} {args' : List LBTerm}
    (h : List.Forall₂ (ErasesMR E B lps σ Γ Δ) args args') :
    ∀ {f : Lean.Expr} {tf : LBTerm}, ¬ SpecialSpine σ f → ErasesMR E B lps σ Γ Δ f tf →
      ErasesMR E B lps σ Γ Δ (args.foldl .app f) (mkApps tf args') := by
  induction h with
  | nil => intro f tf _ hf; exact hf
  | cons ha _ ih =>
    intro f tf hns hf
    refine ih (f := .app f _) ?_ (.app hns hf ha)
    rintro ⟨c, us, hc, hsp⟩
    exact hns ⟨c, us, hc, hsp⟩

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- The argument loop of `visitAppArgs` under `ArgSpecN` with the counter (`visitAppArgs_loopN`
and `ps.next ≤ ps'.next`). -/
theorem visitAppArgs_loopNN {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {j : Nat} :
    ∀ (args : List Lean.Expr) {tf r : LBTerm} {st st' : ErasureState} {ps ps' : PureState},
    (∀ a ∈ args, ArgSpecN E B view cfg decls lps Γ Δ tc j a) →
    (∀ a ∈ args, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
    Steps.CtxOK E B lps Γ Δ cfg tc ps →
    StateOKMX E B (evalEnvOf view cfg decls) st →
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
    intro tf r st st' ps ps' _ _ _ hok hdf hrun
    cases hrun
    exact ⟨[], .nil, rfl, hdf, hok, LenvExt.refl, Nat.le_refl _⟩
  | cons a l ihl =>
    intro tf r st st' ps ps' hargs htyp hctx hok hdf hrun
    rw [List.foldlM_cons, TravFrame.runPure_bind] at hrun
    obtain ⟨⟨⟨x, st₁⟩, ps₁⟩, hx, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [TravFrame.runPure_bind] at hx
    obtain ⟨⟨⟨ta, st₂⟩, ps₂⟩, ha, hx⟩ := OracleWhnf.ok_of_bind hx
    cases hx
    obtain ⟨a', hta, A, hA⟩ := htyp a (.head _)
    obtain ⟨hera, hdepsa, hok₂, hx₂, hn₂⟩ := hargs a (.head _) hta ⟨A, hA⟩ hctx hok ha
    obtain ⟨args', hF, rfl, hdeps, hok', hx', hn'⟩ :=
      ihl (fun b hb => hargs b (.tail _ hb)) (fun b hb => htyp b (.tail _ hb)) (hctx.mono hn₂) hok₂
        (.app (ErasesDepsMR.ext hx₂ hdf) hdepsa) hrun
    exact ⟨ta :: args', .cons hera hF, rfl, hdeps, hok', LenvExt.trans hx₂ hx',
      Nat.le_trans hn₂ hn'⟩

/-- **The application step with a head that is no constant, over `StateOKMX`** (the second branch
of `visitAppM_specI` at the corrected relation): for a fragment `Q` that passes to
the head and the arguments of an application, from the specification at the fuels up to `k` of
the terms of `Q`, a successful run of `visitApp (k + 1)` on a typed spine of `Q` whose head is no
constant erases it, with dependencies erased by `ErasesDepsMR`, keeps `StateOKMX`, extends the
λ□ environment and does not decrease the counter.
Counterpart: the `tApp` case of `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tApp` (`MR E/Extract.v:101`). -/
theorem visitApp_specN_head {Q : Lean.Expr → Prop}
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {k : Nat}
    (ih : ∀ m ≤ k, ∀ e, Q e → ExprSpecN E B view cfg decls m e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr}
    (hnc : ∀ c us, e.getAppFn ≠ .const c us) (hq : Q e)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hrun : (visitApp (m := PureM) (k + 1) e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hA : (e.withApp fun _ as => as) = (Steps.spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN e.getAppFn (Steps.spineArgs e).toArray = e := mkAppN_spine e
  have hQ : Q e.getAppFn ∧ ∀ a ∈ Steps.spineArgs e, Q a :=
    foldl_pred hQapp (by rw [← mkAppN_toArray, hsp]; exact hq)
  obtain ⟨hqF, hqA⟩ := hQ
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
    ih k (Nat.le_refl _) _ hqF htf ⟨F, hF⟩ hctx hok hf
  cases k with
  | zero => rw [visitAppArgs] at hrun; cases hrun
  | succ i =>
  rw [hA, visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun
  obtain ⟨args', hF', rfl, hdeps, hok', hx', hn'⟩ :=
    visitAppArgs_loopNN (Steps.spineArgs e)
      (fun a ha => ih i (by omega) a (hqA a ha) (lps := lps) (Γ := Γ) (Δ := Δ) (tc := tc)) htrA (hctx.mono hn₁) hok₁ hdf hrun
  have hns : ¬ SpecialSpine (evalEnvOf view cfg decls) e.getAppFn := by
    rintro ⟨c, us, hc, -⟩
    exact hnc c us (by rwa [getAppFn_getAppFn] at hc)
  have her := ErasesMR.foldl_app hF' hns herf
  rw [← mkAppN_toArray, hsp] at her
  exact ⟨her, hdeps, hok', LenvExt.trans hx₁ hx', Nat.le_trans hn₁ hn'⟩


/-- **The application step with a constant head, over `StateOKMX`** (the first branch of
`visitAppM_specI` at the corrected relation, without the scope): on a spine the
oracle does not erase whose head is a constant that is neither a constructor, a recognized
`casesOn`, a quotient constant with an arity nor a recursor (`hplain`), and no special head of
the binds (`hnsh`), from the specification at the fuels up to `k` of the terms of `Q` and
`MutualSpecN` at the fuels up to `k`, a successful run of `visitApp (k + 1)` erases the spine head
first (`visitConst_specN`), then the arguments; a fix variable is applied at the definition's own
levels (`hfixus`, the scope clause).
Counterpart: the `tApp` and `tConst` cases of `erases_erase` (`MR E/ErasureFunction.v:1228`),
rules `erases_tApp`, `erases_tConst` (`MR E/Extract.v:101,104`). -/
theorem visitApp_specN_const {Q : Lean.Expr → Prop}
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {k : Nat}
    (ih : ∀ m ≤ k, ∀ e, Q e → ExprSpecN E B view cfg decls m e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr} {c : Name} {us : List Level}
    (hc : e.getAppFn = .const c us)
    (ihM : ∀ m ≤ k, MutualSpecN E B view cfg decls m c)
    (hkn : c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec)
    (hplain : casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv))
    (hnsh : ¬ SpecialHead B e.getAppFn)
    (hfixus : ∀ y, (tc.fixvars.bind fun m => m[c]?) = some y → us = lps.map .param)
    (hq : Q e) (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hrun : (visitApp (m := PureM) (k + 1) e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hA : (e.withApp fun _ as => as) = (Steps.spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN e.getAppFn (Steps.spineArgs e).toArray = e := mkAppN_spine e
  have hQ : Q e.getAppFn ∧ ∀ a ∈ Steps.spineArgs e, Q a :=
    foldl_pred hQapp (by rw [← mkAppN_toArray, hsp]; exact hq)
  obtain ⟨-, hqA⟩ := hQ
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
      · obtain ⟨rfl, hdf, hok₁, hx₁, hn₁⟩ := visitConst_specN (fun m hm => ihM m (by omega))
          hkn hctx.config hfx hok hf
        obtain ⟨args', hF', rfl, hdeps, hok', hx', hn'⟩ :=
          visitAppArgs_loopNN (Steps.spineArgs e)
            (fun a ha => ih i (by omega) a (hqA a ha) (lps := lps) (Γ := Γ) (Δ := Δ) (tc := tc))
            htrA (hctx.mono hn₁) hok₁ hdf hrun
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
          visitAppArgs_loopNN (Steps.spineArgs e)
            (fun a ha => ih i (by omega) a (hqA a ha) (lps := lps) (Γ := Γ) (Δ := Δ) (tc := tc))
            htrA hctx hok .fvar hrun
        have her := ErasesMR.foldl_app hF' hns (by rw [hc]; exact .fixVar hat ht₀ hF)
        rw [← mkAppN_toArray, hsp] at her
        exact ⟨her, hdeps, hok', hx', hn'⟩
    · rename_i hne
      exact absurd hc (hne c us)
  · rename_i hnc
    exact absurd hc (hnc c us)


/-- **The `app` step over `StateOKMX`** (`visitExprM_app_stepI` at the corrected
relation, without the scope): for a fragment `Q` that passes to the head and the arguments of an
application, from the specification at the fuels up to `fuel` of the terms of `Q` and
`MutualSpecN` at the fuels up to `fuel`, the specification at `fuel + 1` of an application of `Q`
in a context where a fix-variable head is applied at the definition's own levels (`hfixus`); the
oracle's `true` gives `□`, otherwise `visitApp_specN_head` or `visitApp_specN_const`.
Counterpart: the `tApp` case of `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tApp` (`MR E/Extract.v:101`). -/
theorem argSpecN_app {P : List ConstantInfo} (hG : CoreEnvM E B P decls view cfg)
    {Q : Lean.Expr → Prop} (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (ih : ∀ m ≤ fuel, ∀ e, Q e → ExprSpecN E B view cfg decls m e)
    (ihM : ∀ m ≤ fuel, ∀ c, MutualSpecN E B view cfg decls m c) {f a : Lean.Expr}
    (hq : Q (.app f a))
    (hplain : ∀ c us, (Lean.Expr.app f a).getAppFn = .const c us →
      (c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧ ¬ SpecialHead B (.const c us) ∧
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {tc : TravCtx}
    (hfixus : ∀ c us y, (Lean.Expr.app f a).getAppFn = .const c us →
      (tc.fixvars.bind fun m => m[c]?) = some y → us = lps.map .param) :
    ArgSpecN E B view cfg decls lps Γ Δ tc (fuel + 1) (.app f a) := by
  intro t he ht st ps r st' ps' hctx hok hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ k =>
  rcases hc : (Lean.Expr.app f a).getAppFn with _ | _ | _ | _ | ⟨c, us⟩ | _ | _ | _ | _ | _ | _ | _ <;>
    first
    | (obtain ⟨hkn, hnsh, hpl⟩ := hplain c us hc
       exact visitApp_specN_const hQapp (k := k) (fun m hm => ih m (by omega)) hc
        (fun m hm => ihM m (by omega) c) hkn hpl
        (by rw [hc]; exact hnsh) (fun y hy => hfixus c us y hc hy) hq he ht hor hctx hok hrun)
    | exact visitApp_specN_head hQapp (k := k) (fun m hm => ih m (by omega)) (fun c us h => by rw [hc] at h; cases h) hq he ht hctx
        hok hrun

/-- **The `const` step over `StateOKMX`** (`visitExprM_const_stepI` at the corrected
relation, without the scope): a constant that is neither a constructor, a recognized `casesOn`,
a quotient constant with an arity nor a recursor, erased as an application to no argument.
Counterpart: the `tConst` case of `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tConst` (`MR E/Extract.v:104`). -/
theorem argSpecN_const {P : List ConstantInfo} (hG : CoreEnvM E B P decls view cfg)
    {Q : Lean.Expr → Prop} (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (ih : ∀ m ≤ fuel, ∀ e, Q e → ExprSpecN E B view cfg decls m e) {c : Name} {us : List Level}
    (ihM : ∀ m ≤ fuel, MutualSpecN E B view cfg decls m c) (hq : Q (.const c us))
    (hkn : c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec)
    (hnsh : ¬ SpecialHead B (.const c us))
    (hplain : casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
      ∀ rv, findDecl decls c ≠ some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {tc : TravCtx}
    (hfixus : ∀ y, (tc.fixvars.bind fun m => m[c]?) = some y → us = lps.map .param) :
    ArgSpecN E B view cfg decls lps Γ Δ tc (fuel + 1) (.const c us) := by
  intro t he ht st ps r st' ps' hctx hok hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ k =>
  exact visitApp_specN_const hQapp (k := k) (fun m hm => ih m (by omega)) rfl
    (fun m hm => ihM m (by omega)) hkn hplain hnsh hfixus hq he ht hor hctx hok hrun

end

end EraseProof.Machine.Iface4
