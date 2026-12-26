import EraseProof.Machine.Trav.M.Proj

/-!
# The application and constant steps of the `.machine` induction

The steps for the specification of the traversal of expressions, after those of `Core/Steps.lean`: a spine whose head is neither a
constructor, a recognized `casesOn`, a quotient constant with an arity nor a recursor, erased
head first (`visitConst` on a constant head, through `visitMutual`'s specification, which is the
induction hypothesis), then the arguments (`ErasesM.app`). The fragment test `Q`
passes to the head and the arguments of an application (`hQapp`).

Counterpart: the `tApp` and `tConst` cases of `erases_erase` (`MR E/ErasureFunction.v:1228`), rules
`erases_tApp`, `erases_tConst` (`MR E/Extract.v:101,104`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

/-- A registered constant's kername is its own, and its `tConst` has erased dependencies. -/
theorem StateOKM.kername {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {st : ErasureState} {c : Name} {kn : Kername} (hok : StateOKM E B σ st)
    (h : st.constants[c]? = some kn) :
    kn = toKername c ∧ ErasesDepsM E B σ st.gdecls (.const kn) := by
  obtain ⟨rfl, _, _, hf, -, hl, hd, hb⟩ := hok.registered c kn h
  exact ⟨rfl, .const hf hl hd hb⟩

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

/-- `visitAppArgs (j + 1) tf args`, from `visitExpr` at `j` (`ih`): applying an erasure of the head
to the erasures of the arguments, one at a time, erases the spine, when the head is neither a
constructor nor a recognized `casesOn` constant. Reference: the `tApp` case of `erases_erase`
(`MR E/ErasureFunction.v:1228`), rule `erases_tApp` (`MR E/Extract.v:101`). -/
theorem visitAppArgsM_specI {j : Nat} (hK : KeepI E B (evalEnvOf view cfg decls) I)
    (ih : ∀ e, ExprSpecMI E B view cfg decls I X Q j e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    {r tf : LBTerm} {f₀ : Lean.Expr} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hargs : ∀ a ∈ args, (∀ d us, OccursAt d us a → InScope tc lps S d us) ∧ Q a ∧
      ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hns : ∀ c us, f₀.getAppFn = .const c us → (∀ cv, findDecl decls c ≠ some (.ctorInfo cv)) ∧
      (evalEnvOf view cfg decls).casesOn? c = none ∧
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
      ∀ rv, findDecl decls c ≠ some (.recInfo rv))
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (hf : ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ f₀ tf)
    (hdf : ErasesDepsM E B (evalEnvOf view cfg decls) st.gdecls tf)
    (hrun : (visitAppArgs (m := PureM) (j + 1) tf args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN f₀ args.toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  rw [visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun
  induction args generalizing f₀ tf st ps hI with
  | nil =>
    cases hrun
    exact ⟨hf, hdf, .refl hok⟩
  | cons a l ihl =>
    rw [List.foldlM_cons, runPure_bind] at hrun
    obtain ⟨⟨⟨x, st₁⟩, ps₁⟩, hx, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [runPure_bind] at hx
    obtain ⟨⟨⟨ta, st₂⟩, ps₂⟩, ha, hx⟩ := OracleWhnf.ok_of_bind hx
    cases hx
    obtain ⟨hoa, hqa, a', hta, A, hA⟩ := hargs a (.head _)
    have ⟨hera, hdepsa, hgra⟩ := ih a hctx hsc hoa hqa hok hI hfX hta ⟨A, hA⟩ ha
    have hnsp : ¬ SpecialSpine (evalEnvOf view cfg decls) f₀ := by
      rintro ⟨c, us, hc, hsp⟩
      obtain ⟨hct, hcs, hq, hrc⟩ := hns c us hc
      rcases hsp with ⟨cv, hcv⟩ | hcs' | ⟨qv, hqv, hsq⟩ | ⟨rv, hrv⟩
      · exact hct cv hcv
      · rw [hcs] at hcs'; cases hcs'
      · rw [hq qv hqv] at hsq; cases hsq
      · exact hrc rv hrv
    have ⟨her, hdeps, hgr⟩ := ihl (f₀ := .app f₀ a) (tf := .app tf ta) (hctx.mono hgra.next)
      (fun b hb => hargs b (.tail _ hb)) (fun c us h => hns c us h) hgra.inv
      (hK.grows hok hgra hI)
      (.app hnsp hf hera) (.app (ErasesDepsM.ext hgra.ext hdf) hdepsa) hrun
    refine ⟨?_, hdeps, hgra.trans hgr⟩
    rw [mkAppN_toArray] at her ⊢
    exact her

/-- `visitConst` at the pure backend, given the specification of `visitMutual` at the fuels up to `j`, on a constant of
the scope that is neither a theorem nor a recognized `casesOn` constant: a successful run returns
the `tConst` of its kername, whose λ□ dependencies are erased, and it `Grows` within the scope,
when the constant is no fix variable. Reference: the `tConst` case of `erases_erase`
(`MR E/ErasureFunction.v:1228`), and `erase_global_erases_deps`
(`MR E/ErasureFunctionProperties.v:172`). -/
theorem visitConstM_specI {j : Nat} (ihM : ∀ m ≤ j, ∀ c, MutualSpecMI E B view cfg decls I X m c)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {c : Name} {us : List Level}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S) (hS : S c)
    (hfx : (tc.fixvars.bind fun m => m[c]?) = none)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcs : casesInfo? decls c = none)
    (hem : ∃ ci, findDecl decls c = some ci ∧
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st)
    (hrun : (visitConst (m := PureM) j (.const c us)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    r = .const (toKername c) ∧ ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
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
  · obtain ⟨rfl, hdeps⟩ := StateOKM.kername hok hreg
    exact ⟨rfl, hdeps, .refl hok⟩
  · obtain ⟨hgr, kn', hkn'⟩ :=
      ihM h (by omega) c hsc hS hctx.config hnt hcs hem hok hI hnew hmut
    cases huniq kn' hkn'
    obtain ⟨rfl, hdeps⟩ := StateOKM.kername hgr.inv hkn'
    exact ⟨rfl, hdeps, hgr⟩

/-- `visitApp (k + 1)` at the pure backend, on a spine the oracle does not erase whose head is
neither a constructor nor a recognized `casesOn` constant (`hplain`), from `visitExpr` and
`visitMutual` at the fuels up to `k` (`ih`): a spine headed by a constant is erased head first by
`visitConst` (the head is no atom, else the oracle would have answered `true`,
`Pure.isErasable_atom`, and no theorem, `isErasable_thm`), another spine by erasing its head with
`visitExpr`; then the arguments. Reference: the `tApp` and `tConst` cases of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem visitAppM_specI (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {k : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hocc : ∀ d us, OccursAt d us e → InScope tc lps S d us) (hq : Q e)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
    (hplain : ∀ c us, e.getAppFn = .const c us →
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv))
    (hrun : (visitApp (m := PureM) (k + 1) e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  have hA : (e.withApp fun _ as => as) = (spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN e.getAppFn (spineArgs e).toArray = e := mkAppN_spine e
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, hsp]; exact h)
  obtain ⟨hoccF, hoccA⟩ := hQ (Q := fun x => ∀ d us, OccursAt d us x → InScope tc lps S d us)
    (fun f a h => ⟨fun d us hd => h d us (.inl hd), fun d us hd => h d us (.inr hd)⟩) hocc
  obtain ⟨hqF, hqA⟩ := hQ (Q := Q) hQapp hq
  rw [visitApp] at hrun
  split at hrun
  · rename_i c us hc
    obtain ⟨hcs, hca, hcq, hcr⟩ := hplain c us hc
    have hin : InScope tc lps S c us := hoccF c us (by rw [hc]; exact ⟨rfl, rfl⟩)
    have hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v) := fun v hv => by
      rw [isErasable_thm hc hv] at hor; cases hor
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
    -- the run of `visitConstApp` up to `visitConst` on the head and `visitAppArgs`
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
      rw [hA] at hrun
      rcases hfx : tc.fixvars.bind (fun m => m[c]?) with _ | y
      · -- a constant of the scope
        have hS : S c := hin.1 hfx
        obtain ⟨ci, hci, -⟩ := hsc c hS
        have hspec : specialArity (evalEnvOf view cfg decls) c = none := by
          cases ci with
          | ctorInfo cv => exact absurd hci (hnctor cv)
          | quotInfo qv => simp [specialArity, evalEnvOf, hci, hcq qv hci]
          | recInfo rv => exact absurd hci (hcr rv)
          | _ => simp [specialArity, evalEnvOf, hci, EvalEnv.casesOn?, hcs]
        have hciP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci
        have hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind := by
          cases ci with
          | inductInfo iv =>
            have har := hG.arity iv ⟨_, (findDecl_eq_some hci).1, rfl⟩
            have hiv : (arityShape (ConstantInfo.inductInfo iv).type).isSome = true := har
            have : (evalEnvOf view cfg decls).isAtom c = true := by
              simp [EvalEnv.isAtom, evalEnvOf, hci, EvalEnv.unfold?, OwnRules, EvalEnv.casesOn?,
                hcs, hiv]
            rw [hat] at this; cases this
          | ctorInfo cv => exact absurd hci (hnctor cv)
          | recInfo rv => exact absurd hci (hcr rv)
          | quotInfo qv =>
            -- `Quot` spines are types, which the oracle erases; `Quot.mk` and `Quot.lift` are special
            refine .inr ⟨qv, rfl, ?_⟩
            rcases ProgEnv.quot_shape hG.prog hciP with
              ⟨-, hk, u, hu⟩ | ⟨-, hk, -⟩ | ⟨-, hk, -⟩ | ⟨-, hk⟩
            · cases OracleAtom.isErasable_arity (ci := .quotInfo qv)
                (OracleAtom.ConstSpine.of_getAppFn hc) (show findConst decls c = _ from hci) rfl hu hor
            · have := hcq qv hci; rw [hk] at this; cases this
            · have := hcq qv hci; rw [hk] at this; cases this
            · exact hk
          | _ => exact .inl rfl
        have htrA : ∀ a ∈ spineArgs e, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
          rcases hem with hem | ⟨qv, rfl, -⟩
          · have hnsh : ¬ SpecialHead B e.getAppFn := by
              rintro ⟨c', us', b, hc', hb, hs⟩
              rw [hc] at hc'
              cases hc'
              rcases SrcDefeq.special_kind hG.prog hb hs hciP with
                ⟨iv, rfl⟩ | ⟨cv, rfl⟩ | ⟨rv, rfl⟩ | ⟨qv, rfl⟩ <;> cases hem
            exact (spine_typed hnsh (by rw [hsp]; exact he) ht).2
          · obtain ⟨η, hB⟩ := hG.prog.lookup_quot hciP
            have hsp' := hsp
            rw [hc] at hsp'
            exact TrM.quot_args_typed hB (by rw [hsp']; exact he) ht
        obtain ⟨rfl, hdf, hgf⟩ := visitConstM_specI (fun m hm c => ih.mutDecl m (by omega) c)
          hctx hsc hS hfx hnt hcs ⟨ci, hci, hem⟩ hok hI hf
        have ⟨her, hdeps, hgr⟩ := visitAppArgsM_specI hK (fun e => ih.expr i (by omega) e)
          (hctx.mono hgf.next) hsc
          (fun a ha => ⟨hoccA a ha, hqA a ha, htrA a ha⟩)
          (fun c'' us'' h => by
            cases h
            exact ⟨hnctor, hncs, hcq, fun rv hrv => hcr rv hrv⟩) hgf.inv (hK.grows hok hgf hI) hfX
          (.const (us := us) hat hspec fun rv hrv => hcr rv hrv) hdf hrun
        rw [hc] at hsp
        rw [hsp] at her
        exact ⟨her, hdeps, hgf.trans hgr⟩
      · -- the constant of a fix variable: the variable, at the definition's own levels
        rw [visitConst_fix_run hfx] at hf
        cases hf
        obtain ⟨hns, t₀, ht₀, hF⟩ := hctx.fixvars c y hfx
        have hus : us = lps.map .param := hin.2 (by rw [hfx]; rfl)
        subst hus
        have hnsh : ¬ SpecialHead B e.getAppFn := by
          rintro ⟨c', us', b, hc', hb, hs⟩
          rw [hc] at hc'
          cases hc'
          rw [hns b hb] at hs; cases hs
        have htrA := (spine_typed hnsh (by rw [hsp]; exact he) ht).2
        have ⟨her, hdeps, hgr⟩ := visitAppArgsM_specI hK (fun e => ih.expr i (by omega) e)
          hctx hsc (fun a ha => ⟨hoccA a ha, hqA a ha, htrA a ha⟩)
          (fun c'' us'' h => by
            cases h
            exact ⟨hnctor, hncs, hcq, fun rv hrv => hcr rv hrv⟩) hok hI hfX
          (.fixVar hat ht₀ hF) .fvar hrun
        rw [hc] at hsp
        rw [hsp] at her
        exact ⟨her, hdeps, hgr⟩
    · rename_i hne
      exact absurd hc (hne c us)
  · rename_i hnc
    rw [withApp_eq, runPure_bind] at hrun
    obtain ⟨⟨⟨tf, st₁⟩, ps₁⟩, hf, hrun⟩ := OracleWhnf.ok_of_bind hrun
    have hnsh : ¬ SpecialHead B e.getAppFn := fun ⟨c, us, b, hc, _, _⟩ =>
      hnc c us (by rwa [getAppFn_getAppFn] at hc)
    obtain ⟨⟨f', htf, F, hF⟩, htrA⟩ := spine_typed hnsh (by rw [hsp]; exact he) ht
    have ⟨herf, hdf, hgf⟩ := ih.expr k (Nat.le_refl _) _ hctx hsc hoccF hqF hok hI hfX htf ⟨F, hF⟩ hf
    cases k with
    | zero => rw [visitAppArgs] at hrun; cases hrun
    | succ i =>
    rw [hA] at hrun
    have ⟨her, hdeps, hgr⟩ := visitAppArgsM_specI hK (fun e => ih.expr i (by omega) e)
      (hctx.mono hgf.next) hsc (fun a ha => ⟨hoccA a ha, hqA a ha, htrA a ha⟩)
      (fun c us h => absurd (by rwa [getAppFn_getAppFn] at h) (hnc c us)) hgf.inv (hK.grows hok hgf hI) hfX herf hdf hrun
    rw [hsp] at her
    exact ⟨her, hdeps, hgf.trans hgr⟩

/-- The `app` step, through `visitAppM_specI`, on a spine whose head is neither a constructor nor a
recognized `casesOn` constant. Reference: the `tApp` case of `erases_erase`
(`MR E/ErasureFunction.v:1228`), rule `erases_tApp` (`MR E/Extract.v:101`). -/
theorem visitExprM_app_stepI (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q fuel) {f a : Lean.Expr}
    (hplain : ∀ c us, (Lean.Expr.app f a).getAppFn = .const c us →
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv)) :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) (.app f a) := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx hsc hocc hq hok hI hfX he ht hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
  · exact visitExprM_box hG hctx hok he ht hor
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ k =>
  exact visitAppM_specI hG hQapp hK ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩
    hctx hsc hocc hq hok hI hfX he ht hor hplain hrun

/-- The `const` step: a constant that is neither a constructor nor a recognized `casesOn` constant
is erased as an application to no argument (`visitAppM_specI`). Reference: the `tConst` case of
`erases_erase` (`MR E/ErasureFunction.v:1228`), rule `erases_tConst` (`MR E/Extract.v:104`). -/
theorem visitExprM_const_stepI (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q fuel) {c : Name} {us : List Level}
    (hplain : casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
      ∀ rv, findDecl decls c ≠ some (.recInfo rv)) :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) (.const c us) := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx hsc hocc hq hok hI hfX he ht hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
  · exact visitExprM_box hG hctx hok he ht hor
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ k =>
  exact visitAppM_specI hG hQapp hK ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩
    hctx hsc hocc hq hok hI hfX he ht hor (fun c' us' h => by cases h; exact hplain) hrun

/-! ### At `I := fun _ => True` -/

theorem visitAppArgsM_spec {j : Nat} (ih : ∀ e, ExprSpecM E B view cfg decls Q j e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    {r tf : LBTerm} {f₀ : Lean.Expr} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hargs : ∀ a ∈ args, (∀ d us, OccursAt d us a → InScope tc lps S d us) ∧ Q a ∧
      ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hns : ∀ c us, f₀.getAppFn = .const c us → (∀ cv, findDecl decls c ≠ some (.ctorInfo cv)) ∧
      (evalEnvOf view cfg decls).casesOn? c = none ∧
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
      ∀ rv, findDecl decls c ≠ some (.recInfo rv))
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hf : ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ f₀ tf)
    (hdf : ErasesDepsM E B (evalEnvOf view cfg decls) st.gdecls tf)
    (hrun : (visitAppArgs (m := PureM) (j + 1) tf args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN f₀ args.toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitAppArgsM_specI (I := fun _ => True) (X := fun _ => False) keepI_true (fun e => (ih e).toI) hctx (ScopeOK.toX hsc) hargs hns
    hok trivial (fixFree_false _) hf hdf hrun

theorem visitConstM_spec {j : Nat} (ihM : ∀ m ≤ j, ∀ c, MutualSpecM E B view cfg decls m c)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {c : Name} {us : List Level}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S) (hS : S c)
    (hfx : (tc.fixvars.bind fun m => m[c]?) = none)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcs : casesInfo? decls c = none)
    (hem : ∃ ci, findDecl decls c = some ci ∧
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hrun : (visitConst (m := PureM) j (.const c us)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    r = .const (toKername c) ∧ ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitConstM_specI (I := fun _ => True) (fun m hm c => (ihM m hm c).toI) (Γ := Γ) (Δ := Δ)
    hctx (ScopeOK.toX hsc) hS hfx hnt hcs hem hok trivial hrun

theorem visitAppM_spec (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {k : Nat}
    (ih : StepIHM E B view cfg decls Q k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d us, OccursAt d us e → InScope tc lps S d us) (hq : Q e)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
    (hplain : ∀ c us, e.getAppFn = .const c us →
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv))
    (hrun : (visitApp (m := PureM) (k + 1) e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitAppM_specI (I := fun _ => True) (X := fun _ => False) hG hQapp keepI_true ih.toI hctx (ScopeOK.toX hsc) hocc hq hok trivial (fixFree_false _)
    he ht hor hplain hrun

theorem visitExprM_app_step (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (ih : StepIHM E B view cfg decls Q fuel) {f a : Lean.Expr}
    (hplain : ∀ c us, (Lean.Expr.app f a).getAppFn = .const c us →
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv)) :
    ExprSpecM E B view cfg decls Q (fuel + 1) (.app f a) :=
  (visitExprM_app_stepI hG hQapp keepI_true ih.toI hplain).toM

theorem visitExprM_const_step (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (ih : StepIHM E B view cfg decls Q fuel) {c : Name} {us : List Level}
    (hplain : casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
      ∀ rv, findDecl decls c ≠ some (.recInfo rv)) :
    ExprSpecM E B view cfg decls Q (fuel + 1) (.const c us) :=
  (visitExprM_const_stepI (us := us) hG hQapp keepI_true ih.toI hplain).toM

end

end EraseProof.Machine.Trav.M
