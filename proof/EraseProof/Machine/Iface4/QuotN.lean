import EraseProof.Machine.Iface4.EtaN
import EraseProof.Machine.Trav.M.Quot

/-!
# Erasures of spine arguments are closed

The relation `ErasesMR` relates a Lean term to its λ□ erasures under the `.machine` encoding of
`Nat`. Let the context have no bound locals, and let the arguments of an application be typed terms.

* `closedMR_of_arg`: an erasure of one of the arguments has no loose de Bruijn index.
* `closedMR_of_args`: the same for the erasures of the arguments beyond the arity of the head.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- `visitAppArgs` under `ArgSpecN`, in the positional form (`visitAppArgs_loopNN`). -/
theorem visitAppArgs_listN {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {j : Nat} {args : List Lean.Expr}
    {tf r : LBTerm} {st st' : ErasureState} {ps ps' : PureState}
    (hargs : ∀ a ∈ args, ArgSpecN E B view cfg decls lps Γ Δ tc j a)
    (htyp : ∀ a ∈ args, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hctx : Steps.CtxOK E B lps Γ Δ cfg tc ps)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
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
  obtain ⟨as', hF, rfl, hdeps, hok', hx', hn'⟩ := visitAppArgs_loopNN args hargs htyp hctx hok hdf hrun
  refine ⟨as', rfl, hF.length_eq, ?_, hdeps, hok', hx', hn'⟩
  intro i a a' ha ha'
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 ha'
  exact (List.forall₂_iff_get.1 hF).2 i hi hi'

/-- An erasure of an argument of a spine, in a context without bound locals, is closed.
-/
theorem closedMR_of_arg {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {ps : PureState} {as : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hargs : ∀ a ∈ as, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    {x : Lean.Expr} {x' : LBTerm} (hx : x ∈ as)
    (h : ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ x x') : closedn 0 x' = true := by
  obtain ⟨-, y, hy, -⟩ := hargs x hx
  have := ErasesM.closed hy h.toM
  rwa [countP_none hctx.nobv] at this

/-- The erasures of the arguments beyond the arity are closed. -/
theorem closedMR_of_args {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {ps : PureState}
    {as rest : List Lean.Expr} {rest' : List LBTerm} (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hargs : ∀ a ∈ as, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hsub : ∀ x ∈ rest, x ∈ as) (hlen : rest.length = rest'.length)
    (hers : ∀ (i : Nat) a a', rest[i]? = some a → rest'[i]? = some a' →
      ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ a a') :
    ∀ a' ∈ rest', closedn 0 a' = true := by
  intro a' ha'
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ha'
  have hk' : k < rest.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hk).1
  exact closedMR_of_arg hctx hargs (hsub _ (List.getElem_mem hk'))
    (hers k _ _ (List.getElem?_eq_getElem hk') hk)

/-- **`visitApp` on a `Quot.mk` or `Quot.lift` spine over `StateOKMX`**
(`visitAppM_quotI` at the corrected relation, without the scope): η-expanded to the arity
(`withAppEtaN_spec`), then erased by `ErasesMR.quotMk` or `ErasesMR.quotLift`. Counterpart:
none. -/
theorem visitAppN_quot (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (ih : ∀ m ≤ fuel, ∀ e, Q e → ExprSpecN E B view cfg decls m e)
    {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal}
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hqv : findDecl decls c = some (.quotInfo qv))
    (hqs : (quotEvalArity qv.kind).isSome)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hq : Q e)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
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
  have ihf : ∀ e, Q e → ExprSpecN E B view cfg decls f2 e := fun e => ih f2 (by omega) e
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
    refine withAppEtaN_spec (ci := .quotInfo ⟨cval, .ctor⟩) hG hQfv hqv
      (by simp [specialArity, evalEnvOf, hqv, quotEvalArity]) hpk ?_ hfn hctx hargs hok he ht hrun
    intro lps' n' Γ' Δ' st₁ st₁' tc' ps₁ ps₁' r' as hctx' hargs' hlen' hok' _ hrun'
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
    obtain ⟨herf, hdf, hokf, hxf, hnf⟩ := ihf x2 h1 hx ⟨X, hX⟩ hctx' hok' hf
    rw [show (List.toArray (x0 :: x1 :: x2 :: rest)).extract 3 = rest.toArray by simp] at hrun'
    cases f2 with
    | zero => rw [visitAppArgs] at hrun'; cases hrun'
    | succ i =>
    have hsub : ∀ b ∈ rest, b ∈ x0 :: x1 :: x2 :: rest := fun b hb => .tail _ (.tail _ (.tail _ hb))
    obtain ⟨as', rfl, hlen, hers, hdeps, hokr, hxr, hnr⟩ := visitAppArgs_listN
      (fun b hb => ih i (by omega) b (hargs' b (hsub b hb)).1 (lps := lps') (Γ := Γ') (Δ := Δ')
        (tc := tc')) (fun b hb => (hargs' b (hsub b hb)).2) (hctx'.mono hnf) hokf hdf hrun'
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
    refine withAppEtaN_spec (ci := .quotInfo ⟨cval, .lift⟩) hG hQfv hqv
      (by simp [specialArity, evalEnvOf, hqv, quotEvalArity]) hpk ?_ hfn hctx hargs hok he ht hrun
    intro lps' n' Γ' Δ' st₁ st₁' tc' ps₁ ps₁' r' as hctx' hargs' hlen' hok' _ hrun'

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
    obtain ⟨herf, hdf, hokf, hxf, hnf⟩ := ihf x3 h1 hx ⟨X, hX⟩ hctx' hok' hf
    rw [show (List.toArray (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest)).extract 5 =
      (x5 :: rest).toArray by simp] at hrun'
    cases f2 with
    | zero => rw [visitAppArgs] at hrun'; cases hrun'
    | succ i =>
    have hsub : ∀ b ∈ x5 :: rest, b ∈ x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest :=
      fun b hb => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hb))))
    obtain ⟨as', rfl, hlen, hers, hdeps, hokr, hxr, hnr⟩ := visitAppArgs_listN
      (fun b hb => ih i (by omega) b (hargs' b (hsub b hb)).1 (lps := lps') (Γ := Γ') (Δ := Δ')
        (tc := tc')) (fun b hb => (hargs' b (hsub b hb)).2) (hctx'.mono hnf) hokf hdf hrun'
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

/-- **The `quot` step over `StateOKMX`** (`visitExprM_quot_stepI` at the corrected
relation, without the scope): an application or a constant whose head is `Quot.mk` or
`Quot.lift`, through `visitApp_quot`; when the oracle erases the spine,
`Erases.box`. -/
theorem exprSpecN_quot {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal}
    (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (ih : ∀ m ≤ fuel, ∀ e, Q e → ExprSpecN E B view cfg decls m e) (hq : Q e)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hqv : findDecl decls c = some (.quotInfo qv))
    (hqs : (quotEvalArity qv.kind).isSome) :
    ExprSpecN E B view cfg decls (fuel + 1) e := by
  intro lps n Γ Δ tc t he ht st ps r st' ps' hctx hok hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppN_quot hG hQfv hQapp ih hfn hci hca hqv hqs hctx hq hok he ht hrun
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppN_quot hG hQfv hQapp ih hfn hci hca hqv hqs hctx hq hok he ht hrun
  | _ => simp [Lean.Expr.getAppFn] at hfn

end

end EraseProof.Machine.Iface4
