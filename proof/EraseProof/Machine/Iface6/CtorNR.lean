import EraseProof.Machine.Iface6.AppNR
import EraseProof.Machine.Iface4.CtorSpineN

/-!
# The constructor step

The erasure of a constructor spine, from the induction hypothesis `ExprSpecNR`
(`Iface6/StepsN.lean`) at the arguments. The arguments satisfy the condition `FixUs` on the
occurrences of fix variables; the new variables of an η-expansion satisfy it trivially. The
hypothesis `hRk` says that runs keep the state predicate `R`.

* `visitConstructorNR_core`, `visitConstructorNR_spec`: `visitConstructor` on a saturated spine.
* `EtaNR`, `withAppEtaNR_spec`: the η-expansion to the constructor's arity, the instance of
  `Iface4/EtaN.lean`'s `withAppEtaW_spec` at the invariant `FixUs` and `R`.
* `visitAppNR_ctor`: `visitApp` on a constructor spine, with η-expansion.

Counterpart: the `tConstruct` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tConstruct` (`MR E/Extract.v:106`).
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

/-- **`visitConstructor` on a constructor with at least its arity of arguments, over
`StateOKMX`, at the restricted hypothesis**: every field is kept, so the result is the λ□
constructor applied to erasures of the arguments, closed, with erased dependencies. The arguments
are visited from the state after `register_inductive`, whose predicate `hRk` keeps. Counterpart:
the `tConstruct` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem visitConstructorNR_core (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv) {j : Nat}
    (ih : ∀ m ≤ j, ∀ e, ExprSpecNR E B view cfg decls R Q m e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {c : Name} {cv : ConstructorVal} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hargs : ∀ a ∈ args, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hfa : ∀ a ∈ args, FixUs tc lps a)
    (hc : findDecl decls c = some (.ctorInfo cv))
    (hlen : cv.numParams + cv.numFields ≤ args.length)
    (hnat : cfg.nat = .machine → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (hrun : (visitConstructor (m := PureM) (j + 1) c args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ iid as', r = mkApps (.construct iid cv.cidx List.nil) as' ∧
      IndIdOf (evalEnvOf view cfg decls) cv.induct = some iid ∧ args.length = as'.length ∧
      (∀ (i : Nat) a a', args[i]? = some a → as'[i]? = some a' →
        ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ a a') ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ closedn 0 r = true := by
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
      register_inductive_okX hG.prog hG.wf hG.sub hok rfl hirr hph' hG.bn hiv' hreg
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
        rw [visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun
        obtain ⟨as', hF, rfl, hdeps, hok', hx', hn'⟩ := visitAppArgs_loopNR hRk args
          (fun a _ => ih i (by omega) a) (fun a ha => ⟨(hargs a ha).1, hfa a ha⟩)
          (fun a ha => (hargs a ha).2) hctx hok₁ (hRk _ _ _ hok hok₁ hext₁ hR) (.construct hiid (hok₁.inductives _ rr hreg₁).2.1
            (by simp)) hrun
        have hlen' : args.length = as'.length := hF.length_eq
        have hers : ∀ (i : Nat) a a', args[i]? = some a → as'[i]? = some a' →
            ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ a a' := by
          intro i a a' ha ha'
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
          obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 ha'
          exact (List.forall₂_iff_get.1 hF).2 i hi hi'
        refine ⟨_, as', rfl, hiid, hlen', hers, hdeps, hok', LenvExt.trans hext₁ hx', hn', ?_⟩
        refine AbsFV.closedn_mkApps.2 ⟨rfl, fun a' ha' => ?_⟩
        obtain ⟨i', ha'i⟩ := List.mem_iff_getElem?.1 ha'
        have hi : i' < args.length := by rw [hlen']; exact (List.getElem?_eq_some_iff.1 ha'i).1
        have hai : args[i']? = some args[i'] := List.getElem?_eq_getElem hi
        obtain ⟨-, a₀, hta, -⟩ := hargs _ (List.mem_of_getElem? hai)
        have := ErasesM.closed hta (hers i' _ a' hai ha'i).toM
        rwa [countP_none hctx.nobv] at this
  | _ => dsimp only at hrun; cases hrun

/-- **`visitConstructor` on a constructor of an inductive that is not in `Prop` and not `Nat`,
over `StateOKMX`, at the restricted hypothesis**: an erasure by `ErasesMR.ctor`. Counterpart:
MetaRocq's rule `erases_tConstruct`
(`MR E/Extract.v:106`). -/
theorem visitConstructorNR_spec (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv) {j : Nat}
    (ih : ∀ m ≤ j, ∀ e, ExprSpecNR E B view cfg decls R Q m e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {c : Name} {us : List Level} {cv : ConstructorVal} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hargs : ∀ a ∈ args, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hfa : ∀ a ∈ args, FixUs tc lps a)
    (hc : findDecl decls c = some (.ctorInfo cv))
    (hlen : cv.numParams + cv.numFields ≤ args.length)
    (hnprop : ¬ PropInductive E B cv.induct) (hnn : cv.induct ≠ ``Nat)
    (hnat : cfg.nat = .machine → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (hrun : (visitConstructor (m := PureM) (j + 1) c args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) args.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ closedn 0 r = true := by
  obtain ⟨iid, as', rfl, hiid, hlen', hers, hdeps, hok', hx, hn, hcl⟩ :=
    visitConstructorNR_core hG hRk ih hctx hargs hfa hc hlen hnat hok hR hrun
  exact ⟨.ctor hc hnn hnprop hiid hlen hlen' hers, hdeps, hok', hx, hn, hcl⟩

/-- **At the restricted hypothesis** (`SatSpecN`, with the fix-variable occurrences of
the arguments and the state predicate). **The continuation on a saturated spine, over `StateOKMX`** (`SatSpecMX` at the
corrected relation, without the scope): on a spine of `c.{us}` with at least `ar` arguments of
`Q`, translated and typed, from a state with `StateOKMX`, a successful run of the continuation
erases the spine, with erased dependencies, keeps `StateOKMX`, extends the λ□ environment, does
not decrease the counter and returns a closed term. Counterpart: none. -/
def SatSpecNR (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo)
    (R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop) (Q : Lean.Expr → Prop) (ar : Nat) (c : Name) (us : List Level)
    (kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃st st' : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps ps' : PureState⦄ ⦃r : LBTerm⦄
    ⦃as : List Lean.Expr⦄,
    CtxOK E B lps Γ Δ cfg tc ps →
    (∀ a ∈ as, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
    (∀ a ∈ as, FixUs tc lps a) →
    ar ≤ as.length → StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
    (∃ t U, TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t ∧ E[Γ] ⊢ t : U) →
    (kont (.const c us) as.toArray).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ closedn 0 r = true

/-- **The η-expansion loop at the restricted hypothesis** (`etaGoN_spec`; the new
variable has no constant occurrence). **The η-expansion loop over `StateOKMX`** (`etaGoM_specX` at the corrected
relation, without the scope). Counterpart: none. -/
theorem etaGoNR_spec (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x)) {ar : Nat}
    {c : Name} {us : List Level} {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (hk : SatSpecNR E B view cfg decls R Q ar c us kont) :
    ∀ (m fuel : Nat) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
      {ps ps' : PureState} {r : LBTerm} {T : Lean.Expr} {T' : Metalean.Expr ζ lps.length n}
      {as : List Lean.Expr},
      CtxOK E B lps Γ Δ cfg tc ps →
      (∀ a ∈ as, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
      (∀ a ∈ as, FixUs tc lps a) →
      (ar = as.length + m ∨ (m = 0 ∧ ar ≤ as.length)) →
      (∃ body, peelForalls m T = some body) → TrM E B lps Γ Δ T T' → E[Γ] ⊢ T' typ →
      StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
      (∃ t, TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t ∧ E[Γ] ⊢ t : T') →
      (withAppEtaToMinArity.go (m := PureM) ar kont fuel T (.const c us) as.toArray).runPure
        st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
      ∀ w, lamsOf m T (etaBody c us as m) = some w →
        ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ w r ∧
          ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
          StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
          ps.next ≤ ps'.next ∧ closedn 0 r = true := by
  intro m
  induction m with
  | zero =>
    intro fuel lps n Γ Δ st st' tc ps ps' r T T' as hctx hargs hfa hlen _ _ _ hok hR hsp hrun w hw
    cases fuel with
    | zero => rw [withAppEtaToMinArity.go] at hrun; cases hrun
    | succ fuel =>
    rw [withAppEtaToMinArity.go, ite_eq_left (show as.toArray.size ≥ ar by simp; omega)] at hrun
    cases hw
    have hw : etaBody c us as 0 = mkAppN (.const c us) as.toArray := by
      simp [etaBody, liftLooseBVars'_zero]
    rw [hw]
    obtain ⟨t, ht, htT⟩ := hsp
    exact hk hctx hargs hfa (by omega) hok hR ⟨t, T', ht, htT⟩ hrun
  | succ m ihm =>
    intro fuel lps n Γ Δ st st' tc ps ps' r T T' as hctx hargs hfa hlen hpk hT hT' hok hR hsp hrun w hw
    cases fuel with
    | zero => rw [withAppEtaToMinArity.go] at hrun; cases hrun
    | succ fuel =>
    rw [withAppEtaToMinArity.go, ite_eq_right (by simp; omega)] at hrun
    obtain ⟨body, hpk⟩ := hpk
    obtain ⟨nm, d, b, bi, rfl, hpb⟩ := OracleInfer.peelForalls_succ hpk
    obtain ⟨d', b', rfl, hd, hb⟩ := SrcDefeq.trM_forallE_inv hT
    obtain ⟨lT, hlT⟩ := hT'
    obtain ⟨hd', hb'⟩ := Metalean.Defeq.forallE_inv hlT
    simp only [forallMonocular, Lean.Expr.isForall, ite_true, withLocalDecl] at hrun
    rw [runPure_bind, show (pure (Lean.Expr.forallE nm d b bi) : EraseT PureM Lean.Expr).runPure st tc
      ⟨decls, view⟩ ps = .ok ((.forallE nm d b bi, st), ps) from rfl, ok_bind'] at hrun
    dsimp only at hrun
    rw [runPure_bind, fresh_run, ok_bind'] at hrun
    dsimp only at hrun
    rw [runPure_withReader, runPure_bind] at hrun
    obtain ⟨⟨⟨r₀, st₁⟩, ps₁⟩, hgo, hrun⟩ := OracleWhnf.ok_of_bind hrun
    dsimp only at hrun
    rw [mkLambda_run (l := ⟨pureFVar ps.next, nm, d, none⟩) rfl rfl] at hrun
    cases hrun
    have hxΔ : Δ.findF (pureFVar ps.next) = none := hctx.freshNext
    have hctx' := hctx.pushFVar (nm := nm) hd hd' (tc.lctx.mkLocalDecl (pureFVar ps.next) nm d bi)
    have hΓ' : E[Γ.snoc d'] ⊢ ok := hctx'.wf
    have hargs' : ∀ a ∈ as ++ [.fvar (pureFVar ps.next)], Q a ∧
        ∃ a', TrM E B lps (Γ.snoc d') (Δ.pushLam (some (pureFVar ps.next))) a a' ∧
          ∃ A, E[Γ.snoc d'] ⊢ a' : A := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨h2, a', hta, A, hA⟩ := hargs a ha
        exact ⟨h2, a'.wk, TrM.weakFV hxΔ hta, A.wk, hA.wk d'⟩
      · rw [List.mem_singleton] at ha
        subst ha
        refine ⟨hQfv _, .var (Fin.last n),
          .fvar ?_, _, hΓ'.var (Fin.last n)⟩
        simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote]
    have hfa' : ∀ a ∈ as ++ [.fvar (pureFVar ps.next)], FixUs tc lps a := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hfa a ha
      · rw [List.mem_singleton] at ha
        subst ha
        intro d us y ho _
        simp [OccursAt] at ho
    simp only [lamsOf, Option.map_eq_some_iff] at hw
    obtain ⟨w₁, hw₁, rfl⟩ := hw
    have hw' := lamsOf_inst (.fvar (pureFVar ps.next)) m b _ w₁ 0 hw₁
    rw [Nat.zero_add, etaBody_inst] at hw'
    rw [show Backend.instantiate1 PureM b (.fvar (pureFVar ps.next)) =
      b.instantiate1' (.fvar (pureFVar ps.next)) from rfl, List.push_toArray] at hgo
    -- the spine applied to the new variable translates to a term typed at the codomain
    have hsp' : ∃ t₁, TrM E B lps (Γ.snoc d') (Δ.pushLam (some (pureFVar ps.next)))
        (mkAppN (.const c us) (as ++ [Lean.Expr.fvar (pureFVar ps.next)]).toArray) t₁ ∧
        E[Γ.snoc d'] ⊢ t₁ : b' := by
      obtain ⟨t, ht, htT⟩ := hsp
      have hvar : TrM E B lps (Γ.snoc d') (Δ.pushLam (some (pureFVar ps.next)))
          (.fvar (pureFVar ps.next)) (.var (Fin.last n)) :=
        .fvar (by simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote])
      obtain ⟨t₁, ht₁, hred⟩ := TrM.apps (TrM.weakFV hxΔ ht) (.cons hvar .nil)
      have happ := app_var_typed htT hΓ'
      have hd₁ := Metalean.WHRedS.defeq hG.wf hΓ' hred (by simpa using happ)
      refine ⟨t₁, ?_, hd₁.right⟩
      rw [SrcDefeq.mkAppN_snoc]
      exact ht₁
    obtain ⟨her, hdeps, hok', hx', hn', hcl⟩ := ihm fuel hctx' hargs' hfa' (by
        rcases hlen with h | ⟨h, -⟩
        · left; simp only [List.length_append, List.length_singleton]; omega
        · omega)
      ⟨_, OracleInfer.peelForalls_inst _ m b body 0 hpb⟩ (TrM.inst_fvar hxΔ hb) hb' hok hR hsp' hgo _
      hw'
    have hfvΔ : ∀ {e : Lean.Expr}, FVarsIn (fun y => (Δ.findF y).isSome) e →
        FVarsIn (· ≠ pureFVar ps.next) e :=
      fun h => fvarsIn_mono (fun y hy hyx => by subst hyx; simp [hxΔ] at hy) h
    have hfv : FVarsIn (· ≠ pureFVar ps.next) w₁ :=
      fvarsIn_lamsOf hw₁ (hfvΔ (TrM.fvarsIn hT).2) (fvarsIn_etaBody fun a ha => by
        obtain ⟨-, a', hta, -⟩ := hargs a ha
        exact hfvΔ (TrM.fvarsIn hta))
    exact ⟨.lam hd hd' (ErasesMR.abstract hG.prog hG.sub hxΔ hfv hcl her),
      .lambda (ErasesDepsMR.toBvar hdeps 0), hok', hx', Nat.le_trans (Nat.le_succ _) hn',
      closedn_toBvar _ r₀ 0 hcl⟩

/-- **`withAppEtaToMinArity` at the restricted hypothesis** (`withAppEtaW_spec` at `EtaNR R`).
Reference: none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`). -/
theorem withAppEtaNR_spec (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    {ar f : Nat} {c : Name}
    {us : List Level} {ci : ConstantInfo} {body : Lean.Expr}
    {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (hci : findDecl decls c = some ci) (hsa : specialArity (evalEnvOf view cfg decls) c = some ar)
    (hpk : peelForalls ar ci.type = some body)
    (hk : SatSpecNR E B view cfg decls R Q ar c us kont)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr} (hfn : e.getAppFn = .const c us)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hargs : ∀ a ∈ Steps.spineArgs e, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hfa : ∀ a ∈ Steps.spineArgs e, FixUs tc lps a)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (withAppEtaToMinArity (m := PureM) f e ar kont).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hA : (e.withApp fun _ as => as) = (Steps.spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by rw [← hfn]; exact mkAppN_spine e
  rw [withAppEtaToMinArity, runPure_read_bind, runPure_read_bind, runPure_bind,
    inferType_runPure] at hrun
  rcases hinf : Pure.inferType ⟨decls⟩ oracleFuel tc.locals List.nil e with err | T
  · rw [hinf] at hrun; cases hrun
  rw [hinf, show Except.map (fun T => ((T, st), ps)) (Except.ok T : Except EraseError Lean.Expr) =
    Except.ok ((T, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [withApp_eq, hfn, hA] at hrun
  obtain ⟨T', hTT', htT'⟩ :=
    Pure.inferType_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hinf
  have hT'typ : E[Γ] ⊢ T' typ := htT'.regular
  have hpkI := OracleInfer.peelForalls_instLevels ci.levelParams us _ _ _ hpk
  have hfc : findConst decls c = some ci := hci
  have hinf' := hinf
  rw [← hsp] at hinf'
  by_cases hlt : (Steps.spineArgs e).length < ar
  · have hc'' : ∀ ci', findConst decls c = some ci' → us.length = ci'.levelParams.length →
        peelForalls ar (Pure.instLevels ci'.levelParams us ci'.type) =
          some (Pure.instLevels ci.levelParams us body) := by
      intro ci' hci' _
      rw [hfc] at hci'
      cases hci'
      exact hpkI
    have hpT := OracleInfer.spine_type hc'' (Steps.spineArgs e) (by omega) hinf'
    have hpiT := spine_piInst hfc hpkI (Steps.spineArgs e) (by omega) hinf'
    obtain ⟨w, hw⟩ := lamsOf_some _ T (etaBody c us (Steps.spineArgs e) (ar - (Steps.spineArgs e).length)) hpT
    obtain ⟨her, hdeps, hok', hx', hn', -⟩ := etaGoNR_spec hG hQfv hk _ f hctx hargs hfa
      (.inl (by omega)) ⟨_, hpT⟩ hTT' hT'typ hok hR ⟨t, by rw [hsp]; exact he, htT'⟩ hrun w hw
    refine ⟨?_, hdeps, hok', hx', hn'⟩
    have hη : (evalEnvOf view cfg decls).etaSpine? c us (Steps.spineArgs e) = some w := by
      unfold EvalEnv.etaSpine?
      rw [show findDecl (evalEnvOf view cfg decls).decls c = some ci from hci, hsa]
      simp only [ite_eq_left hlt]
      rw [hpiT]
      exact hw
    rw [← hsp]
    exact .eta hη her
  · obtain ⟨her, hdeps, hok', hx', hn', -⟩ := etaGoNR_spec hG hQfv hk 0 f hctx hargs hfa
      (.inr ⟨rfl, by omega⟩) ⟨T, rfl⟩ hTT' hT'typ hok hR ⟨t, by rw [hsp]; exact he, htT'⟩ hrun _ rfl
    refine ⟨?_, hdeps, hok', hx', hn'⟩
    have hw : etaBody c us (Steps.spineArgs e) 0 = e := by
      simp only [etaBody, liftLooseBVars'_zero, List.map_id', List.range_zero, List.reverse_nil,
        List.map_nil, List.append_nil]
      exact hsp
    rw [hw] at her
    exact her

/-- **`visitApp` on a constructor spine that the oracle keeps, over `StateOKMX`, at the restricted
hypothesis**: `visitConstApp`'s constructor branch, η-expanded by `withAppEtaToMinArity`.
Counterpart: MetaRocq's rule `erases_tConstruct` (`MR E/Extract.v:106`). -/
theorem visitAppNR_ctor (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ) {fuel : Nat}
    (ih : ∀ m ≤ fuel, ∀ e, ExprSpecNR E B view cfg decls R Q m e)
    {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hzs : c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hq : Q e) (hfu : FixUs tc lps e)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  obtain ⟨cv, hc, rfl⟩ : ∃ cv, findDecl decls c = some (.ctorInfo cv) ∧
      k = cv.numParams + cv.numFields := by
    unfold ctorArity? at hca
    split at hca
    · rename_i cv hcv
      cases hca
      exact ⟨cv, hcv, rfl⟩
    · cases hca
  -- the spine
  have hA : (e.withApp fun _ as => as) = (Steps.spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by rw [← hfn]; exact mkAppN_spine e
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ Steps.spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hqA⟩ := hQ (Q := Q) hQapp hq
  obtain ⟨-, hfA⟩ := hQ (Q := FixUs tc lps) (fun _ _ h => FixUs.app h) hfu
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
  have hargs : ∀ a ∈ Steps.spineArgs e,
      Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
    intro a ha
    refine ⟨hqA a ha, ?_⟩
    obtain ⟨i, hai⟩ := List.mem_iff_getElem?.1 ha
    have hi : i < bs'.length := by rw [← hlenb]; exact (List.getElem?_eq_some_iff.1 hai).1
    have hbi : bs'[i]? = some bs'[i] := List.getElem?_eq_getElem hi
    exact ⟨_, htr i a _ hai hbi, htyped _ (List.mem_of_getElem? hbi)⟩
  -- the inductive is not in `Prop`: the oracle would have erased the spine
  have hnprop : ¬ PropInductive E B cv.induct := by
    intro hprop
    obtain ⟨ι₀, ζ₀, E₀, B₀, η₀, lps₀, Is, Cs, Rs, orders, s₀, k₀, hblk, hcv, hIs⟩ :=
      SrcProof.ctor_mem_block hG.prog (findDecl_eq_some hcP).1
    have hfI := CasesWhred.findDecl_of_nodup hG.prog.fresh hIs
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
  refine withAppEtaNR_spec hG hQfv hc (by simp [specialArity, evalEnvOf, hc]) hpk ?_
    hfn hctx hargs hfA hok hR he ht hrun
  intro lps' n' Γ' Δ' st₁ st₁' tc' ps₁ ps₁' r' as' hctx' hargs' hfa' hlen' hok' hR' _ hrun'

  beta_reduce at hrun'
  cases f2 with
  | zero => rw [visitConstructor] at hrun'; cases hrun'
  | succ g =>
  exact visitConstructorNR_spec hG hRk (j := g) (fun m hm => ih m (by omega)) hctx' hargs' hfa' hc
    hlen' hnprop hnn hnat hok' hR' hrun'

/-- **The `ctor` step at the restricted hypothesis**, in the shape of `StepsNRRest.ctor`
(`exprSpecN_ctor`): an application or a constant whose head is a constructor and not a
recognized `casesOn` constant, through `visitAppNR_ctor`. Counterpart: the `tConstruct` case of
`erases_erase` (`MR E/ErasureFunction.v:1228`), rule `erases_tConstruct`
(`MR E/Extract.v:106`). -/
theorem exprSpecNR_ctor (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQctor : ∀ e c us, Q e → e.getAppFn = .const c us → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (ih : StepIHNR E B view cfg decls R Q fuel)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppNR_ctor hG hRk hQfv hQapp hnatC (fun m hm => ih.expr m hm)
      (hQctor _ c us hq hfn) hfn hci hca hctx hq hfu hok hR he ht hor hrun
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppNR_ctor hG hRk hQfv hQapp hnatC (fun m hm => ih.expr m hm)
      (hQctor _ c us hq hfn) hfn hci hca hctx hq hfu hok hR he ht hor hrun
  | _ => simp [Lean.Expr.getAppFn] at hfn

end

end EraseProof.Machine.Iface6
