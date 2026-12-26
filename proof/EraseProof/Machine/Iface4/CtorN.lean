import EraseProof.Machine.Iface4.AppN
import EraseProof.Machine.Trav.M.Ctor

/-!
# The constructor step over `StateOKMX`

A step of the traversal's correctness, for the state invariant `StateOKMX` (with an exception for
`Nat.rec`) and the relations `ErasesMR` (`visitConstructorN_core`, `visitConstructorN_spec`; the
versions over `ErasesM` are in `Trav/M/Ctor.lean`). A constructor other than `Nat.zero` and `Nat.succ` with at least its arity of arguments registers its
inductive's block (`register_inductive_okX`) and erases to the λ□ constructor applied to the
erasures of the arguments (`ErasesMR.ctor`). A constructor spine below its arity is
treated in `CtorSpineN.lean`.

Counterpart: the `tConstruct` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tConstruct` (`MR E/Extract.v:106`).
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

/-- **`visitConstructor` on a constructor with at least its arity of arguments, over
`StateOKMX`** (`visitConstructorM_coreI` at the corrected relation, without the
scope): every field is kept, so the result is the λ□ constructor applied to erasures of the
arguments, closed, with erased dependencies. Counterpart: the `tConstruct` case of
`erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem visitConstructorN_core (hG : CoreEnvM E B P decls view cfg) {j : Nat}
    (ih : ∀ m ≤ j, ∀ e, Q e → ExprSpecN E B view cfg decls m e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {c : Name} {cv : ConstructorVal} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hargs : ∀ a ∈ args, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hc : findDecl decls c = some (.ctorInfo cv))
    (hlen : cv.numParams + cv.numFields ≤ args.length)
    (hnat : cfg.nat = .machine → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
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
        obtain ⟨as', hF, rfl, hdeps, hok', hx', hn'⟩ := visitAppArgs_loopNN args
          (fun a ha => ih i (by omega) a (hargs a ha).1 (lps := lps) (Γ := Γ) (Δ := Δ) (tc := tc))
          (fun a ha => (hargs a ha).2) hctx hok₁ (.construct hiid (hok₁.inductives _ rr hreg₁).2.1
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
over `StateOKMX`** (`visitConstructorM_specI` at the corrected relation, without the
scope): an erasure by `ErasesMR.ctor`. Counterpart: rule `erases_tConstruct`
(`MR E/Extract.v:106`). -/
theorem visitConstructorN_spec (hG : CoreEnvM E B P decls view cfg) {j : Nat}
    (ih : ∀ m ≤ j, ∀ e, Q e → ExprSpecN E B view cfg decls m e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {c : Name} {us : List Level} {cv : ConstructorVal} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hargs : ∀ a ∈ args, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hc : findDecl decls c = some (.ctorInfo cv))
    (hlen : cv.numParams + cv.numFields ≤ args.length)
    (hnprop : ¬ PropInductive E B cv.induct) (hnn : cv.induct ≠ ``Nat)
    (hnat : cfg.nat = .machine → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hrun : (visitConstructor (m := PureM) (j + 1) c args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) args.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ closedn 0 r = true := by
  obtain ⟨iid, as', rfl, hiid, hlen', hers, hdeps, hok', hx, hn, hcl⟩ :=
    visitConstructorN_core hG ih hctx hargs hc hlen hnat hok hrun
  exact ⟨.ctor hc hnn hnprop hiid hlen hlen' hers, hdeps, hok', hx, hn, hcl⟩

end

end EraseProof.Machine.Iface4
