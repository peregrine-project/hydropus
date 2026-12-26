import EraseProof.Machine.Trav.M.Eta

/-!
# The constructor step of the `.machine` induction

The constructor step for the specification of the traversal of expressions, after `Core/StepsCtor.lean`, on a constructor spine whose
head is neither `Nat.zero` nor `Nat.succ` (`hQctor`; those are erased by the `.machine`
branches): the rule
`ErasesM.ctor`, whose premise `cv.induct ≠ Nat` holds since the closure's constructors of `Nat`
are `Nat.zero` and `Nat.succ` (`hnatC`).

Counterpart: the `tConstruct` case of `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tConstruct` (`MR E/Extract.v:106`).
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

/-- `visitConstructor (j + 1) c args` at the pure backend on a constructor `c` with at least its
arity of arguments, each translated and typed: every field is kept (`KeepMasks`), so the result is
the λ□ constructor of `c`'s inductive applied to erasures of the arguments, closed, with the
inductive's block erased. Reference: the `tConstruct` case of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem visitConstructorM_coreI (hG : CoreEnvM E B P decls view cfg) {j : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q j)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {c : Name} {cv : ConstructorVal} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hargs : ∀ a ∈ args, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hc : findDecl decls c = some (.ctorInfo cv))
    (hlen : cv.numParams + cv.numFields ≤ args.length)
    (hnat : cfg.nat = .machine → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (hrun : (visitConstructor (m := PureM) (j + 1) c args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ iid as', r = mkApps (.construct iid cv.cidx List.nil) as' ∧
      IndIdOf (evalEnvOf view cfg decls) cv.induct = some iid ∧ args.length = as'.length ∧
      (∀ (i : Nat) a a', args[i]? = some a → as'[i]? = some a' →
        ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ a a') ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ closedn 0 r = true := by
  rw [visitConstructor, runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hci, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfc, h1, h2⟩ := getConst_run hci
  subst st₁ ps₁
  rw [show findConst decls c = findDecl decls c from rfl, hc] at hfc
  cases hfc
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hci, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfi, h1, h2⟩ := getConst_run hci
  subst st₁ ps₁
  cases ci with
  | inductInfo iv =>
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨rr, st₁⟩, ps₁⟩, hreg, hrun⟩ := OracleWhnf.ok_of_bind hrun
    have h1 : ps₁ = ps := KeepsPS.register_inductive iv _ _ _ _ _ _ hreg
    subst ps₁
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨mask, st₂⟩, ps₂⟩, hmask, hrun⟩ := OracleWhnf.ok_of_bind hrun
    obtain ⟨hmk, h1, h2⟩ := getOrFail_run hmask
    subst st₂ ps₂
    dsimp only at hrun
    rw [runPure_bind, isExtern_runPure, ok_bind'] at hrun
    dsimp only at hrun
    rw [runPure_read_bind] at hrun
    have hmem : ConstantInfo.ctorInfo cv ∈ decls := (findDecl_eq_some hc).1
    have hcn : cv.name = c := (findDecl_eq_some hc).2
    have hph := hG.phase _ hmem
    have hne : (view.isExtern c && tc.config.1 == .preferAxiom) = false := by
      rw [hctx.config]
      cases hcfg : cfg.1 with
      | preferAxiom =>
        have := hph.2 hcfg
        rw [hcn] at this
        simp [this]
      | _ => cases view.isExtern c <;> rfl
    rw [hne, ite_eq_right Bool.false_ne_true, runPure_read_bind, hctx.config] at hrun
    have hiv : findDecl (evalEnvOf view cfg decls).decls cv.induct = some (.inductInfo iv) := hfi
    have hname : iv.name = cv.induct := (findDecl_eq_some hiv).2
    have hirr : tc.config.remove_irrel_constr_args = false := by
      rw [hctx.config]; exact hG.irr iv ⟨_, (findDecl_eq_some hiv).1, rfl⟩
    have hph' : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
        PhaseIDecl (⟨decls, view⟩ : PureCtx).view tc.config (evalEnvOf view cfg decls).decls ci := by
      rw [hctx.config]; exact hG.phase
    have hiv' : findDecl (evalEnvOf view cfg decls).decls iv.name = some (.inductInfo iv) := by
      rw [hname]; exact hiv
    obtain ⟨hok₁, hext₁, hcst₁, hiid, hkm⟩ :=
      register_inductive_okM hG.prog hG.wf hG.sub hok rfl hirr hph' hG.bn hiv' hreg
    have hreg₁ := register_inductive_mem hG.prog hG.sub rfl hirr hph' hiv' hreg
    rw [hname] at hiid hreg₁
    obtain ⟨hcpos, -⟩ := SimInd.ctor_block hG.prog hG.sub hc hiv
    have hmask' : mask = Array.replicate cv.numFields .keep := by
      have := hkm.2 cv.cidx _ cv hcpos hc
      rw [hmk] at this
      cases this; rfl
    split at hrun
    · exact absurd rfl (hnat ‹cfg.nat = .machine›).1
    · exact absurd rfl (hnat ‹cfg.nat = .machine›).2
    all_goals
      rw [hmask', extracts_keep args cv.numParams cv.numFields hlen] at hrun
      cases j with
      | zero => rw [visitAppArgs] at hrun; cases hrun
      | succ i =>
        obtain ⟨as', rfl, hlen', hers, hdeps, hgr⟩ :=
          visitAppArgsM_listI hK (fun e => ih.expr i (by omega) e) hctx hsc hargs hok₁
            (hK.congr hcst₁ hI) hfX hrun
        have hind : ErasesInd E B (evalEnvOf view cfg decls) st'.gdecls cv.induct :=
          StateLemmas.ErasesInd.ext hgr.ext (hok₁.inductives _ rr hreg₁).2.1
        refine ⟨_, as', rfl, hiid, hlen', hers,
          depsM_mkApps_intro (.construct hiid hind (by simp)) hdeps,
          GrowsM.trans ⟨hok₁, hext₁, Nat.le_refl _, ?_⟩ hgr, ?_⟩
        · intro c' kn h1 h2
          rw [hcst₁, h1] at h2
          cases h2
        · refine AbsFV.closedn_mkApps.2 ⟨rfl, fun a' ha' => ?_⟩
          obtain ⟨i', ha'i⟩ := List.mem_iff_getElem?.1 ha'
          have hi : i' < args.length := by rw [hlen']; exact (List.getElem?_eq_some_iff.1 ha'i).1
          have hai : args[i']? = some args[i'] := List.getElem?_eq_getElem hi
          obtain ⟨-, -, a₀, hta, -⟩ := hargs _ (List.mem_of_getElem? hai)
          have := ErasesM.closed hta (hers i' _ a' hai ha'i)
          rwa [countP_none hctx.nobv] at this
  | _ => dsimp only at hrun; cases hrun

/-- `visitConstructor` on a constructor of an inductive that is not in `Prop`: an erasure
(`ErasesM.ctor`). Reference: rule `erases_tConstruct` (`MR E/Extract.v:106`). -/
theorem visitConstructorM_specI (hG : CoreEnvM E B P decls view cfg) {j : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q j)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {c : Name} {us : List Level} {cv : ConstructorVal} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hargs : ∀ a ∈ args, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hc : findDecl decls c = some (.ctorInfo cv))
    (hlen : cv.numParams + cv.numFields ≤ args.length)
    (hnprop : ¬ PropInductive E B cv.induct) (hnn : cv.induct ≠ ``Nat)
    (hnat : cfg.nat = .machine → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (hrun : (visitConstructor (m := PureM) (j + 1) c args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) args.toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ closedn 0 r = true := by
  obtain ⟨iid, as', rfl, hiid, hlen', hers, hdeps, hgr, hcl⟩ :=
    visitConstructorM_coreI hG hK ih hctx hsc hargs hc hlen hnat hok hI hfX hrun
  exact ⟨.ctor hc hnn hnprop hiid hlen hlen' hers, hdeps, hgr, hcl⟩

/-- `visitApp` on a constructor spine that the oracle keeps: `visitConstApp`'s constructor branch,
η-expanded by `withAppEtaToMinArity` (`etaGoM_specX`). -/
theorem visitAppM_ctorI (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ) {fuel : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q fuel) {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hzs : c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hq : Q e)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  obtain ⟨cv, hc, rfl⟩ : ∃ cv, findDecl decls c = some (.ctorInfo cv) ∧
      k = cv.numParams + cv.numFields := by
    unfold ctorArity? at hca
    split at hca
    · rename_i cv hcv
      cases hca
      exact ⟨cv, hcv, rfl⟩
    · cases hca
  -- the spine
  have hA : (e.withApp fun _ as => as) = (spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN (.const c us) (spineArgs e).toArray = e := by rw [← hfn]; exact mkAppN_spine e
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hoccA⟩ := hQ (Q := fun x => ∀ d ls, OccursAt d ls x → InScope tc lps S d ls)
    (fun f a h => ⟨fun d ls hd => h d ls (.inl hd), fun d ls hd => h d ls (.inr hd)⟩) hocc
  obtain ⟨-, hqA⟩ := hQ (Q := Q) hQapp hq
  have hnat : cfg.nat = .machine → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ := fun _ => hzs
  have hnn : cv.induct ≠ ``Nat := fun h => by
    rcases hnatC c cv hc h with rfl | rfl
    · exact hzs.1 rfl
    · exact hzs.2 rfl
  -- the constructor's block
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hc
  obtain ⟨ι, η, s, k', o, hB, -, -, -, hord, -⟩ := hG.prog.lookup_ctor hcP
  have he' := he
  rw [← hsp] at he'
  obtain ⟨bs', hlenb, htr, hsat⟩ := TrM.special_inv hB rfl he'
  have htyped := ctor_args_typed hord hsat ht
  have hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
    intro a ha
    refine ⟨hoccA a ha, hqA a ha, ?_⟩
    obtain ⟨i, hai⟩ := List.mem_iff_getElem?.1 ha
    have hi : i < bs'.length := by rw [← hlenb]; exact (List.getElem?_eq_some_iff.1 hai).1
    have hbi : bs'[i]? = some bs'[i] := List.getElem?_eq_getElem hi
    exact ⟨_, htr i a _ hai hbi, htyped _ (List.mem_of_getElem? hbi)⟩
  -- the inductive is not in `Prop`: the oracle would have erased the spine
  have hnprop : ¬ PropInductive E B cv.induct := by
    intro hprop
    obtain ⟨ι₀, ζ₀, E₀, B₀, η₀, lps₀, Is, Cs, Rs, orders, s₀, k₀, hblk, hcv, hI⟩ :=
      SrcProof.ctor_mem_block hG.prog (findDecl_eq_some hcP).1
    have hfI := CasesWhred.findDecl_of_nodup hG.prog.fresh hI
    obtain ⟨-, -, hind, -⟩ := hblk.ctor s₀ k₀
    rw [CasesWhred.name_inductInfo, ← hind, ← hcv] at hfI
    obtain ⟨-, -, -, hcl, -⟩ := hG.deps _ (findDecl_eq_some hc).1
    obtain ⟨ci₁, hci₁⟩ := Option.isSome_iff_exists.mp (hcl cv rfl)
    have h1 := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci₁
    rw [hfI] at h1
    cases h1
    obtain ⟨-, -, ⟨nn, u, har, hu⟩, -⟩ := hG.phase _ (findDecl_eq_some hci₁).1
    have hu0 : u = .zero := (RegisterInd.propInductive_iff hG.prog hG.wf hfI har
      (hu.imp_right (Or.imp_right fun h => h.1))).1 hprop
    have hpi : (evalEnvOf view cfg decls).propInd cv.induct = true := by
      simp [EvalEnv.propInd, evalEnvOf, hci₁, har, hu0, EvidentZero]
    have hev := SrcProof.ctor_evidentProp hG.prog hG.wf hG.sub hc hpi
    have := Pure.isErasable_ctorProp (σ := evalEnvOf view cfg decls) rfl hc hev
      (by rw [hsp]; exact hor)
    cases this
  have hca' : ctorArity? decls c = some (cv.numParams + cv.numFields) := by
    unfold ctorArity?
    rw [show findConst decls c = findDecl decls c from rfl, hc]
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
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (cv.numParams + cv.numFields), st), ps) by
    show Except.ok ((ctorArity? decls c, st), ps) = _; rw [hca'], ok_bind'] at hrun
  dsimp only at hrun
  -- the declared type of the constructor has its arity of leading `Π`s
  obtain ⟨ι₀, ζ₀, E₀, B₀, η₀, lps₀, Is, Cs, Rs, orders, s₀, k₀, hblk, hcv, -⟩ :=
    SrcProof.ctor_mem_block hG.prog (findDecl_eq_some hcP).1
  subst hcv
  obtain ⟨body, -, hpk, -⟩ := hblk.ctorType s₀ k₀
  obtain ⟨-, -, -, -, hnpar, -⟩ := hblk.ctor s₀ k₀
  rw [← hnpar] at hpk
  refine withAppEtaM_specX (I := I) (X := X) hG hQfv hc (by simp [specialArity, evalEnvOf, hc]) hpk ?_
    hfn hctx hsc hargs hok hI hfX he ht hrun
  intro lps' n' Γ' Δ' S' st₁ st₁' tc' ps₁ ps₁' r' as' hctx' hsc' hargs' hlen' hok' hI' hfX' _ hrun'

  beta_reduce at hrun'
  cases f2 with
  | zero => rw [visitConstructor] at hrun'; cases hrun'
  | succ g =>
  exact visitConstructorM_specI hG hK ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩
    hctx' hsc' hargs' hc hlen' hnprop hnn hnat hok' hI' hfX' hrun'

/-- The `ctor` step: an application or a constant whose head is a constructor and not
a recognized `casesOn` constant, through `visitAppM_ctorI`. Reference: the `tConstruct` case of
`erases_erase` (`MR E/ErasureFunction.v:1228`), rule `erases_tConstruct`
(`MR E/Extract.v:106`). -/
theorem visitExprM_ctor_stepI {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQctor : ∀ e c us, Q e → e.getAppFn = .const c us → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ) (hK : KeepI E B (evalEnvOf view cfg decls) I)
    (ih : StepIHMI E B view cfg decls I X Q fuel)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k) :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) e := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx hsc hocc hq hok hI hfX he ht hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact visitExprM_box hG hctx hok he ht hor
    exact visitAppM_ctorI hG hQfv hQapp hnatC hK ih (hQctor _ c us hq hfn) hfn hci hca hctx hsc hocc hq
      hok hI hfX he ht hor hrun
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact visitExprM_box hG hctx hok he ht hor
    exact visitAppM_ctorI hG hQfv hQapp hnatC hK ih (hQctor _ c us hq hfn) hfn hci hca hctx hsc hocc hq
      hok hI hfX he ht hor hrun
  | _ => simp [Lean.Expr.getAppFn] at hfn

/-! ### At `I := fun _ => True` -/

theorem visitConstructorM_core (hG : CoreEnvM E B P decls view cfg) {j : Nat}
    (ih : StepIHM E B view cfg decls Q j)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {c : Name} {cv : ConstructorVal} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hargs : ∀ a ∈ args, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hc : findDecl decls c = some (.ctorInfo cv))
    (hlen : cv.numParams + cv.numFields ≤ args.length)
    (hnat : cfg.nat = .machine → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hrun : (visitConstructor (m := PureM) (j + 1) c args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ iid as', r = mkApps (.construct iid cv.cidx List.nil) as' ∧
      IndIdOf (evalEnvOf view cfg decls) cv.induct = some iid ∧ args.length = as'.length ∧
      (∀ (i : Nat) a a', args[i]? = some a → as'[i]? = some a' →
        ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ a a') ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ closedn 0 r = true :=
  visitConstructorM_coreI (I := fun _ => True) (X := fun _ => False) hG keepI_true ih.toI hctx (ScopeOK.toX hsc) hargs hc hlen hnat hok
    trivial (fixFree_false _) hrun

theorem visitConstructorM_spec (hG : CoreEnvM E B P decls view cfg) {j : Nat}
    (ih : StepIHM E B view cfg decls Q j)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {c : Name} {us : List Level} {cv : ConstructorVal} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hargs : ∀ a ∈ args, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hc : findDecl decls c = some (.ctorInfo cv))
    (hlen : cv.numParams + cv.numFields ≤ args.length)
    (hnprop : ¬ PropInductive E B cv.induct) (hnn : cv.induct ≠ ``Nat)
    (hnat : cfg.nat = .machine → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hrun : (visitConstructor (m := PureM) (j + 1) c args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) args.toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ closedn 0 r = true :=
  visitConstructorM_specI (I := fun _ => True) (X := fun _ => False) hG keepI_true ih.toI hctx (ScopeOK.toX hsc) hargs hc hlen hnprop hnn
    hnat hok trivial (fixFree_false _) hrun

theorem visitAppM_ctor (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ) {fuel : Nat}
    (ih : StepIHM E B view cfg decls Q fuel) {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hzs : c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hq : Q e)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitAppM_ctorI (I := fun _ => True) (X := fun _ => False) hG hQfv hQapp hnatC keepI_true ih.toI hzs hfn hci hca hctx (ScopeOK.toX hsc)
    hocc hq hok trivial (fixFree_false _) he ht hor hrun

theorem visitExprM_ctor_step {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQctor : ∀ e c us, Q e → e.getAppFn = .const c us → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ) (ih : StepIHM E B view cfg decls Q fuel)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k) :
    ExprSpecM E B view cfg decls Q (fuel + 1) e :=
  (visitExprM_ctor_stepI hG hQfv hQapp hQctor hnatC keepI_true ih.toI hfn hci hca).toM

end

end EraseProof.Machine.Trav.M
