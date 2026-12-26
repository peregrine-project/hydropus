import EraseProof.Machine.Trav.M.Eta
import EraseProof.Core.StepsQuot

/-!
# The quotient step of the `.machine` induction

The quotient step for the specification of the traversal of expressions, after `Core/StepsQuot.lean`: a spine headed by `Quot.mk` or
`Quot.lift`, η-expanded to its arity (`withAppEtaM_specX`) and erased by `ErasesM.quotMk`, `ErasesM.quotLift`
(the field `quot` of `StepsM`).

Counterpart: none (MetaRocq has no quotients; Lean's code generator represents a quotient by its
elements).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

/-- An erasure of an argument of a saturated spine, in a context without bound locals, is
closed. -/
theorem closedM_of_arg {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {ps : PureState} {as : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hargs : ∀ a ∈ as, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    {x : Lean.Expr} {x' : LBTerm} (hx : x ∈ as)
    (h : ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ x x') : closedn 0 x' = true := by
  obtain ⟨-, -, y, hy, -⟩ := hargs x hx
  have := ErasesM.closed hy h
  rwa [countP_none hctx.nobv] at this

/-- The erasures of the arguments beyond the arity, pointwise erasures of arguments of the spine,
are closed. -/
theorem closedM_of_args {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {ps : PureState}
    {as rest : List Lean.Expr} {rest' : List LBTerm} (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hargs : ∀ a ∈ as, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hsub : ∀ x ∈ rest, x ∈ as) (hlen : rest.length = rest'.length)
    (hers : ∀ (i : Nat) a a', rest[i]? = some a → rest'[i]? = some a' →
      ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ a a') :
    ∀ a' ∈ rest', closedn 0 a' = true := by
  intro a' ha'
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ha'
  have hk' : k < rest.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hk).1
  exact closedM_of_arg hctx hargs (hsub _ (List.getElem_mem hk'))
    (hers k _ _ (List.getElem?_eq_getElem hk') hk)

/-- `visitApp fuel e` at the pure backend on a spine whose head is `Quot.mk` or `Quot.lift`, from
`visitExpr` and `visitMutual` at the fuels up to `fuel` (`ih`): the spine is η-expanded to the
arity (`withAppEtaM_specX`), and the saturated spine is erased by `ErasesM.quotMk` (the element
applied to the arguments beyond the arity) or `ErasesM.quotLift` (the function applied to the
quotient and the arguments beyond the arity). Reference: `visitConstApp`
(`LeanToLambdaBox/Erasure.lean:948`). -/
theorem visitAppM_quotI (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q fuel) {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal}
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hqv : findDecl decls c = some (.quotInfo qv))
    (hqs : (quotEvalArity qv.kind).isSome)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hq : Q e) (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hI : I st) (hfX : FixFree X tc)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  -- the spine
  have hsp : mkAppN (.const c us) (spineArgs e).toArray = e := by rw [← hfn]; exact mkAppN_spine e
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hoccA⟩ := hQ (Q := fun x => ∀ d ls, OccursAt d ls x → InScope tc lps S d ls)
    (fun f a h => ⟨fun d ls hd => h d ls (.inl hd), fun d ls hd => h d ls (.inr hd)⟩) hocc
  obtain ⟨-, hqA⟩ := hQ (Q := Q) hQapp hq
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hqv
  obtain ⟨η, hB⟩ := hG.prog.lookup_quot hcP
  have htyped := TrM.quot_args_typed hB (by rw [hsp]; exact he) ht
  have hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hoccA a ha, hqA a ha, htyped a ha⟩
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
  have ihf : ∀ e, ExprSpecMI E B view cfg decls I X Q f2 e := fun e => ih.expr f2 (by omega) e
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
    refine withAppEtaM_specX (ci := .quotInfo ⟨cval, .ctor⟩) (I := I) (X := X) hG hQfv hqv
      (by simp [specialArity, evalEnvOf, hqv, quotEvalArity]) hpk ?_ hfn hctx hsc hargs hok hI hfX
      he ht hrun
    intro lps' n' Γ' Δ' S' st₁ st₁' tc' ps₁ ps₁' r' as hctx' hsc' hargs' hlen' hok' hI' hfX' _ hrun'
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
    obtain ⟨h0, h1, x', hx, X, hX⟩ := hargs' x2 (.tail _ (.tail _ (.head _)))
    have ⟨herf, hdf, hgf⟩ := ihf x2 hctx' hsc' h0 h1 hok' hI' hfX' hx ⟨X, hX⟩ hf
    rw [show (List.toArray (x0 :: x1 :: x2 :: rest)).extract 3 = rest.toArray by simp] at hrun'
    cases f2 with
    | zero => rw [visitAppArgs] at hrun'; cases hrun'
    | succ i =>
    have hsub : ∀ b ∈ rest, b ∈ x0 :: x1 :: x2 :: rest := fun b hb => .tail _ (.tail _ (.tail _ hb))
    obtain ⟨as', rfl, hlen, hers, hdeps, hgr⟩ := visitAppArgsM_listI hK
      (fun e => ih.expr i (by omega) e) (hctx'.mono hgf.next) hsc'
      (fun b hb => hargs' b (hsub b hb)) hgf.inv (hK.grows hok' hgf hI') hfX' hrun'
    refine ⟨ErasesM.quotMk (α := x0) (r := x1) (extra := rest) hqv rfl herf hlen hers,
      depsM_mkApps_intro (ErasesDepsM.ext hgr.ext hdf) hdeps, hgf.trans hgr, ?_⟩
    rw [AbsFV.closedn_mkApps]
    exact ⟨closedM_of_arg hctx' hargs' (.tail _ (.tail _ (.head _))) herf,
      closedM_of_args (hctx'.mono hgf.next) hargs' hsub hlen hers⟩
  | lift =>
    simp only at hrun
    obtain ⟨body, hpk⟩ : ∃ body, peelForalls 6 cval.type = some body := by
      rcases hshape with ⟨-, hk, -⟩ | ⟨-, hk, -⟩ | ⟨-, -, hp⟩ | ⟨-, hk⟩
      · cases hk
      · cases hk
      · exact Option.isSome_iff_exists.1 hp
      · cases hk
    refine withAppEtaM_specX (ci := .quotInfo ⟨cval, .lift⟩) (I := I) (X := X) hG hQfv hqv
      (by simp [specialArity, evalEnvOf, hqv, quotEvalArity]) hpk ?_ hfn hctx hsc hargs hok hI hfX
      he ht hrun
    intro lps' n' Γ' Δ' S' st₁ st₁' tc' ps₁ ps₁' r' as hctx' hsc' hargs' hlen' hok' hI' hfX' _ hrun'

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
    obtain ⟨h0, h1, x', hx, X, hX⟩ := hargs' x3 (.tail _ (.tail _ (.tail _ (.head _))))
    have ⟨herf, hdf, hgf⟩ := ihf x3 hctx' hsc' h0 h1 hok' hI' hfX' hx ⟨X, hX⟩ hf
    rw [show (List.toArray (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest)).extract 5 =
      (x5 :: rest).toArray by simp] at hrun'
    cases f2 with
    | zero => rw [visitAppArgs] at hrun'; cases hrun'
    | succ i =>
    have hsub : ∀ b ∈ x5 :: rest, b ∈ x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest :=
      fun b hb => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hb))))
    obtain ⟨as', rfl, hlen, hers, hdeps, hgr⟩ := visitAppArgsM_listI hK
      (fun e => ih.expr i (by omega) e) (hctx'.mono hgf.next) hsc'
      (fun b hb => hargs' b (hsub b hb)) hgf.inv (hK.grows hok' hgf hI') hfX' hrun'
    obtain ⟨q', rest', rfl⟩ : ∃ q' rest', as' = q' :: rest' := by
      rcases as' with _ | ⟨q', rest'⟩
      · simp at hlen
      · exact ⟨_, _, rfl⟩
    refine ⟨ErasesM.quotLift (α := x0) (r := x1) (β := x2) (h := x4) (extra := rest) hqv rfl herf
      (hers 0 _ _ rfl rfl) (by simpa using hlen) (fun i a a' h1 h2 => hers (i + 1) a a' h1 h2),
      depsM_mkApps_intro (ErasesDepsM.ext hgr.ext hdf) hdeps, hgf.trans hgr, ?_⟩
    rw [AbsFV.closedn_mkApps]
    exact ⟨closedM_of_arg hctx' hargs' (.tail _ (.tail _ (.tail _ (.head _)))) herf,
      closedM_of_args (hctx'.mono hgf.next) hargs' hsub hlen hers⟩

/-- The `quot` step: an application or a constant whose head is `Quot.mk` or
`Quot.lift`, through `visitApp_quot`; when the oracle erases the spine, the result is `□`. -/
theorem visitExprM_quot_stepI {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal}
    (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) (hK : KeepI E B (evalEnvOf view cfg decls) I)
    (ih : StepIHMI E B view cfg decls I X Q fuel)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hqv : findDecl decls c = some (.quotInfo qv))
    (hqs : (quotEvalArity qv.kind).isSome) :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) e := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx hsc hocc hq hok hI hfX he ht hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact visitExprM_box hG hctx hok he ht hor
    exact visitAppM_quotI hG hQfv hQapp hK ih hfn hci hca hqv hqs hctx hsc hocc hq hok hI hfX he ht hrun
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact visitExprM_box hG hctx hok he ht hor
    exact visitAppM_quotI hG hQfv hQapp hK ih hfn hci hca hqv hqs hctx hsc hocc hq hok hI hfX he ht hrun
  | _ => simp [Lean.Expr.getAppFn] at hfn

/-! ### At `I := fun _ => True` -/

theorem visitAppM_quot (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (ih : StepIHM E B view cfg decls Q fuel) {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal}
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hqv : findDecl decls c = some (.quotInfo qv))
    (hqs : (quotEvalArity qv.kind).isSome)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hq : Q e) (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitAppM_quotI (I := fun _ => True) (X := fun _ => False) hG hQfv hQapp keepI_true ih.toI hfn hci hca hqv hqs hctx (ScopeOK.toX hsc)
    hocc hq hok trivial (fixFree_false _) he ht hrun

theorem visitExprM_quot_step {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal}
    (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) (ih : StepIHM E B view cfg decls Q fuel)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hqv : findDecl decls c = some (.quotInfo qv))
    (hqs : (quotEvalArity qv.kind).isSome) :
    ExprSpecM E B view cfg decls Q (fuel + 1) e :=
  (visitExprM_quot_stepI hG hQfv hQapp keepI_true ih.toI hfn hci hca hqv hqs).toM

end

end EraseProof.Machine.Trav.M
