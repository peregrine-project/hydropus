import EraseProof.Machine.Iface6.CtorNR
import EraseProof.Machine.Iface4.QuotN

/-!
# The quotient step

The erasure represents an element of a quotient by an element of the underlying type, so `Quot.mk`
and `Quot.lift` have their own rules (`ErasesMR.quotMk`, `ErasesMR.quotLift`). From the induction
hypothesis `ExprSpecNR` (`Iface6/StepsN.lean`), a run on a spine with one of these heads returns an
erasure: `visitAppNR_quot` for `visitApp`, `exprSpecNR_quot` for `visitExpr`.
`visitAppArgs_listNR` gives the erasures of the arguments position by position.

Counterpart: none (MetaRocq has no quotients).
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

/-- `visitAppArgs` at the restricted hypothesis, in the positional form
(`visitAppArgs_loopNR`). -/
theorem visitAppArgs_listNR
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {j : Nat} {args : List Lean.Expr}
    {tf r : LBTerm} {st st' : ErasureState} {ps ps' : PureState}
    (hargs : ∀ a ∈ args, ExprSpecNR E B view cfg decls R Q j a)
    (hqa : ∀ a ∈ args, Q a ∧ FixUs tc lps a)
    (htyp : ∀ a ∈ args, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hctx : Steps.CtxOK E B lps Γ Δ cfg tc ps)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (hdf : ErasesDepsMR E B (evalEnvOf view cfg decls) st.gdecls tf)
    (hrun : (visitAppArgs (m := PureM) (j + 1) tf args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ as' : List LBTerm, r = mkApps tf as' ∧ args.length = as'.length ∧
      (∀ (i : Nat) a a', args[i]? = some a → as'[i]? = some a' →
        ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ a a') ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  rw [visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun
  obtain ⟨as', hF, rfl, hdeps, hok', hx', hn'⟩ := visitAppArgs_loopNR hRk args hargs hqa htyp hctx hok hR
    hdf hrun
  refine ⟨as', rfl, hF.length_eq, ?_, hdeps, hok', hx', hn'⟩
  intro i a a' ha ha'
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 ha'
  exact (List.forall₂_iff_get.1 hF).2 i hi hi'

/-- **`visitApp` on a `Quot.mk` or `Quot.lift` spine over `StateOKMX`, at the restricted
hypothesis**: η-expanded to the arity, then erased by `ErasesMR.quotMk` or `ErasesMR.quotLift`.
Counterpart: none. -/
theorem visitAppNR_quot (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (ih : ∀ m ≤ fuel, ∀ e, ExprSpecNR E B view cfg decls R Q m e)
    {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal}
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hqv : findDecl decls c = some (.quotInfo qv))
    (hqs : (quotEvalArity qv.kind).isSome)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hq : Q e) (hfu : FixUs tc lps e)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  -- the spine
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by rw [← hfn]; exact mkAppN_spine e
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ Steps.spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hqA⟩ := hQ (Q := Q) hQapp hq
  obtain ⟨-, hfA⟩ := hQ (Q := FixUs tc lps) (fun _ _ h => FixUs.app h) hfu
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hqv
  obtain ⟨η, hB⟩ := hG.prog.lookup_quot hcP
  have htyped := TrM.quot_args_typed hB (by rw [hsp]; exact he) ht
  have hargs : ∀ a ∈ Steps.spineArgs e, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hqA a ha, htyped a ha⟩
  have hshape := ProgEnv.quot_shape hG.prog hcP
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
        .ok ((some (.quotInfo qv), st), ps) by
    show Except.ok ((findConst decls c, st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hqv], ok_bind'] at hrun
  dsimp only at hrun
  have ihf : ∀ e, ExprSpecNR E B view cfg decls R Q f2 e := fun e => ih f2 (by omega) e
  obtain ⟨cval, kind⟩ := qv
  cases kind with
  | type => simp [quotEvalArity] at hqs
  | ind => simp [quotEvalArity] at hqs
  | ctor =>
    simp only at hrun
    obtain ⟨body, hpk⟩ : ∃ body, peelForalls 3 cval.type = some body := by
      rcases hshape with ⟨-, hk, -⟩ | ⟨-, -, hp⟩ | ⟨-, hk, -⟩ | ⟨-, hk⟩
      · cases hk
      · exact Option.isSome_iff_exists.1 hp
      · cases hk
      · cases hk
    refine withAppEtaNR_spec (ci := .quotInfo ⟨cval, .ctor⟩) hG hQfv hqv
      (by simp [specialArity, evalEnvOf, hqv, quotEvalArity]) hpk ?_ hfn hctx hargs hfA hok hR he ht
      hrun
    intro lps' n' Γ' Δ' st₁ st₁' tc' ps₁ ps₁' r' as hctx' hargs' hfa' hlen' hok' hR' _ hrun'
    beta_reduce at hrun'
    obtain ⟨x0, x1, x2, rest, rfl⟩ : ∃ x0 x1 x2 rest, as = x0 :: x1 :: x2 :: rest := by
      rcases as with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
      all_goals first | exact ⟨_, _, _, _, rfl⟩ | (simp at hlen')
    rw [runPure_bind] at hrun'
    obtain ⟨⟨⟨a, sa⟩, pa⟩, hg, hrun'⟩ := OracleWhnf.ok_of_bind hrun'
    obtain ⟨ha, rfl, rfl⟩ := getOrFail_run hg
    simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at ha
    subst ha
    rw [runPure_bind] at hrun'
    obtain ⟨⟨⟨tf, st₂⟩, ps₂⟩, hf, hrun'⟩ := OracleWhnf.ok_of_bind hrun'
    obtain ⟨h1, x', hx, X, hX⟩ := hargs' x2 (.tail _ (.tail _ (.head _)))
    obtain ⟨herf, hdf, hokf, hxf, hnf⟩ := ihf x2 h1 (hfa' x2 (.tail _ (.tail _ (.head _)))) hx ⟨X, hX⟩
      hctx' hok' hR' hf
    rw [show (List.toArray (x0 :: x1 :: x2 :: rest)).extract 3 = rest.toArray by simp] at hrun'
    cases f2 with
    | zero => rw [visitAppArgs] at hrun'; cases hrun'
    | succ i =>
    have hsub : ∀ b ∈ rest, b ∈ x0 :: x1 :: x2 :: rest := fun b hb => .tail _ (.tail _ (.tail _ hb))
    obtain ⟨as', rfl, hlen, hers, hdeps, hokr, hxr, hnr⟩ := visitAppArgs_listNR hRk
      (fun b _ => ih i (by omega) b) (fun b hb => ⟨(hargs' b (hsub b hb)).1, hfa' b (hsub b hb)⟩)
      (fun b hb => (hargs' b (hsub b hb)).2) (hctx'.mono hnf) hokf (hRk _ _ _ hok' hokf hxf hR')
      hdf hrun'
    refine ⟨ErasesMR.quotMk (α := x0) (r := x1) (extra := rest) hqv rfl herf hlen hers,
      hdeps, hokr, LenvExt.trans hxf hxr, Nat.le_trans hnf hnr, ?_⟩
    rw [AbsFV.closedn_mkApps]
    exact ⟨closedMR_of_arg hctx' hargs' (.tail _ (.tail _ (.head _))) herf,
      closedMR_of_args (hctx'.mono hnf) hargs' hsub hlen hers⟩
  | lift =>
    simp only at hrun
    obtain ⟨body, hpk⟩ : ∃ body, peelForalls 6 cval.type = some body := by
      rcases hshape with ⟨-, hk, -⟩ | ⟨-, hk, -⟩ | ⟨-, -, hp⟩ | ⟨-, hk⟩
      · cases hk
      · cases hk
      · exact Option.isSome_iff_exists.1 hp
      · cases hk
    refine withAppEtaNR_spec (ci := .quotInfo ⟨cval, .lift⟩) hG hQfv hqv
      (by simp [specialArity, evalEnvOf, hqv, quotEvalArity]) hpk ?_ hfn hctx hargs hfA hok hR he ht
      hrun
    intro lps' n' Γ' Δ' st₁ st₁' tc' ps₁ ps₁' r' as hctx' hargs' hfa' hlen' hok' hR' _ hrun'

    beta_reduce at hrun'
    obtain ⟨x0, x1, x2, x3, x4, x5, rest, rfl⟩ : ∃ x0 x1 x2 x3 x4 x5 rest,
        as = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest := by
      rcases as with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, rest⟩⟩⟩⟩⟩⟩
      all_goals first | exact ⟨_, _, _, _, _, _, _, rfl⟩ | (simp at hlen')
    rw [runPure_bind] at hrun'
    obtain ⟨⟨⟨a, sa⟩, pa⟩, hg, hrun'⟩ := OracleWhnf.ok_of_bind hrun'
    obtain ⟨ha, rfl, rfl⟩ := getOrFail_run hg
    simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at ha
    subst ha
    rw [runPure_bind] at hrun'
    obtain ⟨⟨⟨tf, st₂⟩, ps₂⟩, hf, hrun'⟩ := OracleWhnf.ok_of_bind hrun'
    obtain ⟨h1, x', hx, X, hX⟩ := hargs' x3 (.tail _ (.tail _ (.tail _ (.head _))))
    obtain ⟨herf, hdf, hokf, hxf, hnf⟩ := ihf x3 h1
      (hfa' x3 (.tail _ (.tail _ (.tail _ (.head _))))) hx ⟨X, hX⟩ hctx' hok' hR' hf
    rw [show (List.toArray (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest)).extract 5 =
      (x5 :: rest).toArray by simp] at hrun'
    cases f2 with
    | zero => rw [visitAppArgs] at hrun'; cases hrun'
    | succ i =>
    have hsub : ∀ b ∈ x5 :: rest, b ∈ x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest :=
      fun b hb => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hb))))
    obtain ⟨as', rfl, hlen, hers, hdeps, hokr, hxr, hnr⟩ := visitAppArgs_listNR hRk
      (fun b _ => ih i (by omega) b) (fun b hb => ⟨(hargs' b (hsub b hb)).1, hfa' b (hsub b hb)⟩)
      (fun b hb => (hargs' b (hsub b hb)).2) (hctx'.mono hnf) hokf (hRk _ _ _ hok' hokf hxf hR')
      hdf hrun'
    obtain ⟨q', rest', rfl⟩ : ∃ q' rest', as' = q' :: rest' := by
      rcases as' with _ | ⟨q', rest'⟩
      · simp at hlen
      · exact ⟨_, _, rfl⟩
    refine ⟨ErasesMR.quotLift (α := x0) (r := x1) (β := x2) (h := x4) (extra := rest) hqv rfl
      herf (hers 0 _ _ rfl rfl) (by simpa using hlen)
      (fun i a a' h1 h2 => hers (i + 1) a a' h1 h2),
      hdeps, hokr, LenvExt.trans hxf hxr, Nat.le_trans hnf hnr, ?_⟩
    rw [AbsFV.closedn_mkApps]
    exact ⟨closedMR_of_arg hctx' hargs' (.tail _ (.tail _ (.tail _ (.head _)))) herf,
      closedMR_of_args (hctx'.mono hnf) hargs' hsub hlen hers⟩

/-- **The `quot` step at the restricted hypothesis**: an application or a constant whose head is
`Quot.mk` or `Quot.lift`, by `visitAppNR_quot`; when the oracle erases the spine, the result is `□`.
Counterpart: none. -/
theorem exprSpecNR_quot (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal}
    (ih : StepIHNR E B view cfg decls R Q fuel)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hqv : findDecl decls c = some (.quotInfo qv))
    (hqs : (quotEvalArity qv.kind).isSome) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppNR_quot hG hRk hQfv hQapp (fun m hm => ih.expr m hm) hfn hci hca hqv hqs hctx hq
      hfu hok hR he ht hrun
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppNR_quot hG hRk hQfv hQapp (fun m hm => ih.expr m hm) hfn hci hca hqv hqs hctx hq
      hfu hok hR he ht hrun
  | _ => simp [Lean.Expr.getAppFn] at hfn

end

end EraseProof.Machine.Iface6
