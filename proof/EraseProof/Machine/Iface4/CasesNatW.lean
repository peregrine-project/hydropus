import EraseProof.Machine.Trav.M.CasesNatInd
import EraseProof.Machine.Iface4.SuccOracleL

/-!
# The erasure on a fragment with `Nat.casesOn` spines under `CasesNatOracleMW`

`erasePureD_erasesM_fragSNW`: on a fragment with `Nat.zero`, `Nat.succ` and `Nat.casesOn` spines, the
output of `erasePureD` is an erasure of the program (`ErasesM`, `ErasesDepsM`, `LenvClosed`). The
oracle's answers are asked under the locals of a well-formed context only
(`CasesNatOracleMW`, `Iface4/SuccOracleL.lean`): the `Nat.casesOn` step asks them for the
variable it introduces for `n`, which the context's locals do not bind
(`findLocal_none_of_findF`, from `CtxOK.fresh` and `LocalsOK`). Since `CasesNatOracleMW` holds
when the successor alternatives pass a check under the context's locals, the fragment theorem admits successor alternatives with free variables that pass it (`erasePureD_erasesM_fragSNL`).

Counterpart: the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`); none for
the `.machine` encoding.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame StepsCases StepsCasesCase Machine
open EraseProof.Machine.Iface4

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

/-- `visitCases` on saturated spines at `.machine` with the `Nat` branch (`casesSatSpecM_ofI` with
the step for `Nat.casesOn`). -/
theorem casesSatSpecM_ofNIW (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hC : FragCasesNM cfg Q) (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B)
    (hO : CasesNatOracleMW E B cfg decls Q)
    (hmach : cfg.nat = .machine) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    (hIr : ∀ {st : ErasureState}, I st → NatDepsReg st) (hXb : X ``Nat.beq) (hXs : X ``Nat.sub)
    {j : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q j) {c : Name}
    {ci : CasesInfo} (hci : casesInfo? decls c = some ci) :
    CasesSatSpecMI E B view cfg decls I X Q j c ci := by
  intro lps n Γ Δ S us as t st tc ps r st' ps' hctx hsc hocc hq hok hI hfX he ht hsat hrun
  obtain ⟨iv, cd, hiv, hd, hdn, -, har, hdp⟩ := casesInfo?_eval (view := view) (cfg := cfg) hci
  by_cases hlp : cd.levelParams.length = iv.levelParams.length
  · exact casesSatM_box hG hci hd hiv hlp hctx hok he ht hsat hrun
  have hmlt : casesMajor iv < as.length := by simp only [casesArity] at har; omega
  cases hTL : Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals (as[casesMajor iv]'hmlt) with
  | error err =>
    exfalso
    have hdisc : as.toArray[ci.discrPos]? = some (as[casesMajor iv]'hmlt) := by
      rw [hdp]; simp
    cases j with
    | zero => rw [visitCases] at hrun; cases hrun
    | succ j =>
    rw [visitCases, TravFrame.runPure_bind, StepsCases.getOrFail_run hdisc, Steps.ok_bind'] at hrun
    dsimp only at hrun
    rw [TravFrame.runPure_bind,
      StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hiv),
      Steps.ok_bind'] at hrun
    dsimp only at hrun
    rw [TravFrame.runPure_bind, hdn,
      StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hd),
      Steps.ok_bind'] at hrun
    dsimp only at hrun
    simp only [show (cd.levelParams.length == iv.levelParams.length) = false by simpa using hlp,
      Bool.false_eq_true, ↓reduceIte] at hrun
    rw [TravFrame.runPure_read_bind, TravFrame.runPure_read_bind, TravFrame.runPure_bind,
      TravFrame.runPure_liftM, TravFrame.typeLevel_run, hTL] at hrun
    obtain ⟨_, h, -⟩ := OracleWhnf.ok_of_bind hrun
    cases h
  | «ok» u =>
    have hu : ∀ m, as[casesMajor iv]? = some m →
        Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals m = .ok u := fun m hm => by
      rw [List.getElem?_eq_getElem hmlt] at hm
      cases hm
      exact hTL
    by_cases hred : u.isNeverZero = false ∧ iv.ctors.length = 1
    · exact casesSatM_reducedI hG hF.appQ hK ih hci hd hiv hlp hred.2 hu hred.1 hctx hsc hocc hq hok hI hfX
        he ht hsat hrun
    · have hc3 : u.isNeverZero = true ∨ iv.ctors.length ≠ 1 := by
        cases hz : u.isNeverZero
        · exact .inr fun h1 => hred ⟨hz, h1⟩
        · exact .inl rfl
      obtain ⟨⟨T₀, hc₀, hT₀⟩, -⟩ := casesInfo?_spec hci
      have hname : iv.name = ci.indName := (findDecl_eq_some hiv).2
      by_cases hN : iv.name = ``Nat
      · have hcN : c = ``Nat.casesOn := by rw [hc₀, ← hT₀, ← hname, hN]
        subst hcN
        have hivN : findDecl decls ``Nat = some (.inductInfo iv) := by rw [← hN, hname]; exact hiv
        exact casesSatM_caseNatI hG hF hK ih hci hd hiv hlp hu hctx hsc hocc hq hok hI hfX he ht hsat
          hmach hN (hNE.natInd iv hivN) (hC.natLam us as hq) (hC.natMF us as hq) hD hbd hIr hXb hXs
          hNE.ops (fun x hx T hT b hb => by
            rcases List.mem_append.1 hT with h | h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl | rfl
              · exact hO.oracle hctx x hx us as hq _ (by simp) b hb
              · exact hO.oracle hctx x hx us as hq _ (by simp) b hb
              · exact isErasable_fvar_natCase hG hD hNv x tc.locals b hb
              · exact isErasable_lit_natCase hG hD hNv hctx _ 0 b hb
              · exact isErasable_lit_natCase hG hD hNv hctx _ 1 b hb
            · exact hO.oracle hctx x hx us as hq _ (List.mem_append_right _ h) b hb) hrun
      · refine casesSatM_caseI hG hF hQfvapp hK ih hci hd hiv hlp hu hc3 hctx hsc hocc hq hok hI hfX he ht
          hsat ⟨fun h => hN ?_, hC.notInt c us as hq⟩ hrun
        rw [hc₀] at h
        cases h
        rw [hname]; exact hT₀

/-- **The `casesOn` step at `.machine` with `Nat.casesOn`** (`visitExprM_cases_stepI` with the
`Nat` branch), under `CasesNatOracleMW`. -/
theorem visitExprM_cases_stepNIW (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hC : FragCasesNM cfg Q) (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B)
    (hO : CasesNatOracleMW E B cfg decls Q)
    (hmach : cfg.nat = .machine) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    (hIr : ∀ {st : ErasureState}, I st → NatDepsReg st) (hXb : X ``Nat.beq) (hXs : X ``Nat.sub)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q fuel)
    (hc : e.getAppFn = .const c us) (hci : casesInfo? decls c = some ci) :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) e :=
  casesM_step_of_satI hG hC.fvApp ih hc hci fun j hj =>
    casesSatSpecM_ofNIW hG hF hC.fvApp hC hNE hNv hO hmach hD hbd hIr hXb hXs hK
      ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩ hci

/-- **`StepsMI` under the registration invariant on the fragment with `Nat.zero`, `Nat.succ` and
`Nat.casesOn` spines**, the `casesNat` branch under `CasesNatOracleMW`. -/
theorem stepsMI_ofSNW (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    (hM : MutEnvMR E B P decls view cfg NatAx Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hm : cfg.nat = .machine) (hF : FragSM decls Q) (hC : FragCasesNM cfg Q)
    (hL : FragLetM decls cfg Q) (hN : NatEnvM E B) (hNE : NatCasesEnvM decls)
    (hO : CasesNatOracleMW E B cfg decls Q) (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T) :
    StepsMI E B decls view cfg NatDepsReg NatAx Q where
  machine := hm
  keep := keepI_natDepsReg hM.inj
  mdataQ := hF.mdataQ
  lamQ := hF.lamQ
  projQ := hF.projQ
  appQ := hF.appQ
  litSplit := hsplit
  letE ih := visitExprM_letE_stepI hG hD hL.letV hL.letB (keepI_natDepsReg hM.inj) ih
  ctor ih hfn hci hca :=
    visitExprM_ctor_stepS hG hm hF hN (keepI_natDepsReg hM.inj) id natAx_add ih hfn hci hca
  cases ih hc hci := visitExprM_cases_stepNIW hG ⟨hF.lamQ, hF.appQ⟩ hC hNE hN hO hm hD hbd id natAx_beq
    natAx_sub (keepI_natDepsReg hM.inj) ih hc hci
  quot ih hfn hci hca hqv hqs :=
    visitExprM_quot_stepI hG hF.fvarQ hF.appQ (keepI_natDepsReg hM.inj) ih hfn hci hca hqv hqs
  recr _ happ _ _ hrec := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => absurd hrec (hL.noRec hq happ)
  mutDeclStep ih := visitMutualM_stepR hG hdc hM hD (keepI_natDepsReg hM.inj)
    (fun hI hnew => natDepsReg_fresh hI hnew) ih

/-- **`erasePureD` at `.machine` on the fragment with `Nat.zero`, `Nat.succ` and `Nat.casesOn`
spines**, under the registration invariant and the oracle's answers on the synthesized terms of
`casesNat` (`CasesNatOracleMW`): the conjuncts `ErasesM`, `ErasesDepsM`, `LenvClosed` of
`erasePureD_erasesM_statement'`. -/
theorem erasePureD_erasesM_fragSNW
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvMR E B P decls view cfg NatAx Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hF : FragSM decls Q) (hC : FragCasesNM cfg Q) (hL : FragLetM decls cfg Q) (hN : NatEnvM E B)
    (hNE : NatCasesEnvM decls) (hO : CasesNatOracleMW E B cfg decls Q)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) {lps : List Name} {e : Lean.Expr}
    {p : Program} {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv :=
  erasePureD_erasesM_of_stepsMI (stepsMI_ofSNW hG hdc hM hD hm hF hC hL hN hNE hO hbd hsplit) hG
    (fun _ _ _ hd => ⟨(declare_okM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty ⟨_, _, hd⟩).1,
      natDepsReg_declare hG hM.inj hm hpa hirr hax hd⟩)
    hsc hcE hQ he hty hrun

/-- **`erasePureD` at `.machine` on the fragment with `Nat.casesOn` spines whose successor
alternatives pass the check under the context's locals** (alternatives with free
variables admitted): `erasePureD_erasesM_fragSNW` with `CasesNatOracleMW` derived from
that check (the types of the operations are given by `OpTypes`). -/
theorem erasePureD_erasesM_fragSNL
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvMR E B P decls view cfg NatAx Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hF : FragSM decls Q) (hC : FragCasesNM cfg Q) (hL : FragLetM decls cfg Q) (hN : NatEnvM E B)
    (hNE : NatCasesEnvM decls) (hOp : Pipeline.Spec.OpTypes E B)
    (hlB : ∀ ηB : Metalean.Head ζ (.inductive Metalean.Bool.sig), B ``Bool = some (.ind ηB 0) →
      (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level 0)} ≠ .zero)
    (hQL : SuccAltsLQ E B cfg decls Q)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) {lps : List Name} {e : Lean.Expr}
    {p : Program} {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv :=
  erasePureD_erasesM_fragSNW hG hdc hM hD hm hpa hirr hF hC hL hN hNE
    (casesNatOracleMW_of_succAltsLQ hG hD hN hOp hlB hQL) hbd hsplit hax hsc hcE hQ he hty hrun

end

/-- `CasesNatOracleMW` holds on a fragment without `Nat.casesOn` spines (vacuously). -/
theorem casesNatOracleMW_pureLamL {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {cfg : ErasureConfig} {decls : List ConstantInfo} : CasesNatOracleMW E B cfg decls PureLamL :=
  casesNatOracleM_pureLamL.toW

end EraseProof.Machine.Trav.M
