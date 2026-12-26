import EraseProof.Machine.Trav.M.CasesNatStep
import EraseProof.Machine.Trav.M.NonVacuityS
import EraseProof.Partial.LitNE6

/-!
# The erasability oracle on the `Nat` terms of the `casesNat` branch

At `.machine`, `Nat.casesOn` erases to a `case` on `Nat.beq n 0` under a new local `n : Nat`. The
traversal asks the oracle `Pure.isErasable` whether the parts of this term are erasable.

* `NatCasesEnvM`: conditions on the program's closure. `Nat` has the constructors `Nat.zero`,
  `Nat.succ` and no parameter or index; `Nat.beq` and `Nat.sub` are no special constants.
* `isErasable_lit_natCase`, `isErasable_fvar_natCase`: if the oracle answers on a `Nat` literal or
  on the variable `n`, the answer is `false`. The proofs use the facts `NatEnvM` on `Nat`.

Counterpart: the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`); none for
the `.machine` encoding.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame StepsCases StepsCasesCase Machine

/-- The fragment conditions of the `casesOn` step with `Nat.casesOn` spines admitted. -/
structure FragCasesNM (cfg : ErasureConfig) (Q : Lean.Expr → Prop) : Prop where
  fvApp : ∀ f x, Q f → Q (.app f (.fvar x))
  notInt : ∀ c us xs0, Q (mkAppN (.const c us) (List.toArray xs0)) → c ≠ ``Int.casesOn
  natLam : ∀ us xs0, Q (mkAppN (.const ``Nat.casesOn us) (List.toArray xs0)) →
    ∀ s, xs0[3]? = some s → ∃ nm A b bi, s = .lam nm A b bi
  natMF : ∀ us xs0, Q (mkAppN (.const ``Nat.casesOn us) (List.toArray xs0)) →
    ∀ s, xs0[3]? = some s → FrameM.MachineFreeM cfg s

/-- Closure facts of the `casesNat` step. -/
structure NatCasesEnvM (decls : List ConstantInfo) : Prop where
  natInd : ∀ iv, findDecl decls ``Nat = some (.inductInfo iv) →
    iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0
  ops : ∀ k ∈ [``Nat.beq, ``Nat.sub], casesInfo? decls k = none ∧ ctorArity? decls k = none ∧
    (∀ q, findConst decls k ≠ some (.quotInfo q)) ∧ (∀ rv, findConst decls k ≠ some (.recInfo rv))

/-- **The open part of T5**: the oracle keeps the synthesized terms of the `casesNat` branch. -/
structure CasesNatOracleM (decls : List ConstantInfo) (Q : Lean.Expr → Prop) : Prop where
  oracle : ∀ (ls : List Local) (x : FVarId) (us : List Level) (as : List Lean.Expr),
    Q (mkAppN (.const ``Nat.casesOn us) as.toArray) →
    ∀ T ∈ [mkAppN (.const ``Nat.beq List.nil) (List.toArray [.fvar x, .lit (.natVal 0)]),
        mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)])] ++
        (as[3]?.toList.map fun s => Lean.Expr.app s
          (mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)]))),
      ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel
        (⟨x, `n, .const ``Nat List.nil, none⟩ :: ls) T = .ok b → b = false

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

/-- **The oracle keeps a `Nat` literal** under any locals extending those of a well-formed
context: the literal has no free variable, so the oracle answers as under the context's locals
(`Pure.isErasable_agree`), where a `true` answer would make the literal erasable
(`Pure.isErasable_sound` through `isErasable_false_of`), against `lit_not_erasable`. Counterpart:
MetaRocq's `isErasable` of constructors of non-propositional inductives (`MR E/EArities.v`). -/
theorem isErasable_lit_natCase (hG : CoreEnvM E B P decls view cfg)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hN : NatEnvM E B) {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {tc : TravCtx}
    {ps : PureState} (hctx : CtxOK E B lps Γ Δ cfg tc ps) (l : Local) (k : Nat) :
    ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel (l :: tc.locals) (.lit (.natVal k)) = .ok b →
      b = false := by
  intro b h
  rw [Pure.isErasable_agree (S := fun _ => False) (ls₂ := tc.locals) hD.closed
    (fun _ h => h.elim) (fun _ h => h.elim) (by simp [FVarsIn])] at h
  obtain ⟨l', htr, A, hA⟩ := hN.lit_typed (Γ := Γ) (Δ := Δ) k
  exact isErasable_false_of hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv htr ⟨A, hA⟩
    (EraseProof.Partial.lit_not_erasable hG.wf hctx.wf hN.lev k) b h

/-- **The oracle keeps the variable `n : Nat`** of the `casesNat` branch: it reads the locals
only at `n` (`Pure.isErasable_agree`), so it answers as in the context with the one variable
`n : Nat`, whose translation is a variable typed at the inductive bound to `Nat`, at a nonzero
level (`NatEnvM`), hence not erasable (`IsErasable.ind_level_zero`). Counterpart: MetaRocq's
`isErasable` of a variable of a non-propositional inductive type (`MR E/EArities.v`). -/
theorem isErasable_fvar_natCase (hG : CoreEnvM E B P decls view cfg)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hNv : NatEnvM E B) (x : FVarId) (ls : List Local) :
    ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel (⟨x, `n, .const ``Nat List.nil, none⟩ :: ls)
      (.fvar x) = .ok b → b = false := by
  intro b h
  have hfx : Pure.findLocal (⟨x, `n, .const ``Nat List.nil, none⟩ :: ls) x =
      some ⟨x, `n, .const ``Nat List.nil, none⟩ := by
    simp [Pure.findLocal]
  have hfx1 : Pure.findLocal [⟨x, `n, .const ``Nat List.nil, none⟩] x =
      some ⟨x, `n, .const ``Nat List.nil, none⟩ := by
    simp [Pure.findLocal]
  rw [Pure.isErasable_agree (S := (· = x)) (ls₂ := [⟨x, `n, .const ``Nat List.nil, none⟩])
    hD.closed
    (fun y hy l hl => by
      subst hy; rw [hfx] at hl; cases hl
      exact ⟨by simp [FVarsIn], fun v hv => nomatch hv⟩)
    (fun y hy => by subst hy; rw [hfx, hfx1]) (show FVarsIn (· = x) (.fvar x) from rfl)] at h
  obtain ⟨ηNat, -, -, hB, -, -⟩ := hNv.binds
  obtain ⟨ls0, hls⟩ : ∃ ls, TrLevels (List.nil : List Name) List.nil natSig.nlevels = some ls :=
    ⟨_, rfl⟩
  obtain rfl : ls0 = ![] := funext fun i => i.elim0
  have hsat : SatTr E (List.nil : List Name) (.ind ηNat 0) List.nil
      (List.ofFn (![] : Fin 0 → Metalean.Expr ζ 0 0) ++
        List.ofFn (![] : Fin 0 → Metalean.Expr ζ 0 0) ++ List.nil)
      ((Metalean.Expr.ind ηNat 0 ![] ![] ![]).appList List.nil) :=
    .indSat ![] ![] List.nil hls
  have hA : TrM E B List.nil (.nil : Metalean.Ctx ζ 0 0 0) List.nil (.const ``Nat List.nil)
      ((Metalean.Expr.ind ηNat 0 ![] ![] ![]).appList List.nil) :=
    .special (as := List.nil) hB rfl (by simp) (fun i a a' h => by simp at h) hsat
  have hind : E[(.nil : Metalean.Ctx ζ 0 0 0)] ⊢
      ((Metalean.Expr.ind ηNat 0 ![] ![] ![]).appList List.nil : Metalean.Expr ζ 0 0) :
      .sort ((E.get ηNat).block.level{![]}) :=
    .indDF (fun p => p.elim0) (fun i => i.elim0)
  have hA' : E[(.nil : Metalean.Ctx ζ 0 0 0)] ⊢
      ((Metalean.Expr.ind ηNat 0 ![] ![] ![]).appList List.nil : Metalean.Expr ζ 0 0) typ := ⟨_, hind⟩
  have hnil : E[(.nil : Metalean.Ctx ζ 0 0 0)] ⊢ ok := .nil
  have hΓ' : E[(Metalean.Ctx.nil : Metalean.Ctx ζ 0 0 0).snoc
      ((Metalean.Expr.ind ηNat 0 ![] ![] ![]).appList List.nil)] ⊢ ok := .snoc hnil hA'
  have hloc := LocalsOK.pushFVar (lps := List.nil) (Γ := .nil) (Δ := List.nil) (ls := List.nil)
    (x := x) (nm := `n) (fun l hl => nomatch hl) rfl hA hA' hnil
  obtain ⟨T, t, -, hF, ht, -⟩ := hloc _ (List.mem_singleton_self _)
  refine isErasable_false_of hG.prog hG.wf hG.sub hΓ' hloc
    (fun i => by simp [MLCtx.pushLam, MLCtx.findB]) (.fvar hF) ⟨T, ht⟩ ?_ b h
  rintro ⟨t', ht', her⟩
  generalize hxe : Lean.Expr.fvar x = e at ht'
  cases ht' with
  | fvar hF' =>
    cases hxe
    rw [hF] at hF'
    cases hF'
    have hF0 : (MLCtx.pushLam (List.nil : MLCtx ζ 0 0) (some x)).findF x =
        some (.var (Fin.last 0)) := by
      simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote]
    rw [hF0] at hF
    cases hF
    have htv : E[(Metalean.Ctx.nil : Metalean.Ctx ζ 0 0 0).snoc
        ((Metalean.Expr.ind ηNat 0 ![] ![] ![]).appList List.nil)] ⊢
        (.var (Fin.last 0)) : (.ind ηNat 0 ![] ![] ![]) := by
      have hv := hΓ'.var (Fin.last 0)
      rw [Metalean.Ctx.get_last] at hv
      convert hv using 1
      simp only [Metalean.Expr.appList, Metalean.Expr.wk]
      congr 1 <;> funext i <;> exact i.elim0
    exact hNv.lev (lps := List.nil) ηNat hB (IsErasable.ind_level_zero (ps := ![]) (is := ![]) hG.wf hΓ' her htv
      (.single ⟨_, .indDF (fun p => p.elim0) (fun i => i.elim0)⟩))
  | special => exact absurd hxe (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hxe

/-- `visitCases` on saturated spines at `.machine` with the `Nat` branch (`casesSatSpecM_ofI` with
`casesSatM_caseNatI`). -/
theorem casesSatSpecM_ofNI (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hC : FragCasesNM cfg Q) (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B)
    (hO : CasesNatOracleM decls Q)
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
          hNE.ops (fun x _ T hT b hb => by
            rcases List.mem_append.1 hT with h | h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl | rfl
              · exact hO.oracle tc.locals x us as hq _ (by simp) b hb
              · exact hO.oracle tc.locals x us as hq _ (by simp) b hb
              · exact isErasable_fvar_natCase hG hD hNv x tc.locals b hb
              · exact isErasable_lit_natCase hG hD hNv hctx _ 0 b hb
              · exact isErasable_lit_natCase hG hD hNv hctx _ 1 b hb
            · exact hO.oracle tc.locals x us as hq _ (List.mem_append_right _ h) b hb) hrun
      · refine casesSatM_caseI hG hF hQfvapp hK ih hci hd hiv hlp hu hc3 hctx hsc hocc hq hok hI hfX he ht
          hsat ⟨fun h => hN ?_, hC.notInt c us as hq⟩ hrun
        rw [hc₀] at h
        cases h
        rw [hname]; exact hT₀

/-- **The `casesOn` step at `.machine` with `Nat.casesOn`** (`visitExprM_cases_stepI` with the
`Nat` branch), under `CasesNatOracleM`. -/
theorem visitExprM_cases_stepNI (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hC : FragCasesNM cfg Q) (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B)
    (hO : CasesNatOracleM decls Q)
    (hmach : cfg.nat = .machine) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    (hIr : ∀ {st : ErasureState}, I st → NatDepsReg st) (hXb : X ``Nat.beq) (hXs : X ``Nat.sub)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q fuel)
    (hc : e.getAppFn = .const c us) (hci : casesInfo? decls c = some ci) :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) e :=
  casesM_step_of_satI hG hC.fvApp ih hc hci fun j hj =>
    casesSatSpecM_ofNI hG hF hC.fvApp hC hNE hNv hO hmach hD hbd hIr hXb hXs hK
      ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩ hci

/-- **`StepsMI` under the registration invariant on the fragment with `Nat.zero`, `Nat.succ` and
`Nat.casesOn` spines**, the `casesNat` branch under `CasesNatOracleM`. -/
theorem stepsMI_ofSN (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    (hM : MutEnvMR E B P decls view cfg NatAx Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hm : cfg.nat = .machine) (hF : FragSM decls Q) (hC : FragCasesNM cfg Q)
    (hL : FragLetM decls cfg Q) (hN : NatEnvM E B) (hNE : NatCasesEnvM decls)
    (hO : CasesNatOracleM decls Q) (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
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
  cases ih hc hci := visitExprM_cases_stepNI hG ⟨hF.lamQ, hF.appQ⟩ hC hNE hN hO hm hD hbd id natAx_beq
    natAx_sub (keepI_natDepsReg hM.inj) ih hc hci
  quot ih hfn hci hca hqv hqs :=
    visitExprM_quot_stepI hG hF.fvarQ hF.appQ (keepI_natDepsReg hM.inj) ih hfn hci hca hqv hqs
  recr _ happ _ _ hrec := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => absurd hrec (hL.noRec hq happ)
  mutDeclStep ih := visitMutualM_stepR hG hdc hM hD (keepI_natDepsReg hM.inj)
    (fun hI hnew => natDepsReg_fresh hI hnew) ih

/-- **`erasePureD` at `.machine` on the fragment with `Nat.zero`, `Nat.succ` and `Nat.casesOn`
spines**, under the registration invariant and the oracle's answers on the synthesized terms of
`casesNat` (`CasesNatOracleM`): the conjuncts `ErasesM`, `ErasesDepsM`, `LenvClosed` of
`erasePureD_erasesM_statement'`. -/
theorem erasePureD_erasesM_fragSN
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvMR E B P decls view cfg NatAx Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hF : FragSM decls Q) (hC : FragCasesNM cfg Q) (hL : FragLetM decls cfg Q) (hN : NatEnvM E B)
    (hNE : NatCasesEnvM decls) (hO : CasesNatOracleM decls Q)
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
  erasePureD_erasesM_of_stepsMI (stepsMI_ofSN hG hdc hM hD hm hF hC hL hN hNE hO hbd hsplit) hG
    (fun _ _ _ hd => ⟨(declare_okM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty ⟨_, _, hd⟩).1,
      natDepsReg_declare hG hM.inj hm hpa hirr hax hd⟩)
    hsc hcE hQ he hty hrun

end

/-! ### Witnesses -/

theorem fragCasesNM_pureLamL {cfg : ErasureConfig} : FragCasesNM cfg PureLamL where
  fvApp _ _ h := ⟨h, trivial⟩
  notInt c us xs0 h := absurd (Pipeline.Spec.getAppFn_mkAppN_const' c us xs0) (pureLamL_getAppFn h)
  natLam us xs0 h := absurd (Pipeline.Spec.getAppFn_mkAppN_const' _ us xs0) (pureLamL_getAppFn h)
  natMF us xs0 h := absurd (Pipeline.Spec.getAppFn_mkAppN_const' _ us xs0) (pureLamL_getAppFn h)

/-- `CasesNatOracleM` holds on a fragment without `Nat.casesOn` spines (vacuously). -/
theorem casesNatOracleM_pureLamL {decls : List ConstantInfo} : CasesNatOracleM decls PureLamL where
  oracle _ _ us as h := absurd (Pipeline.Spec.getAppFn_mkAppN_const' _ us as) (pureLamL_getAppFn h)

theorem natCasesEnvM_nil : NatCasesEnvM List.nil where
  natInd _ h := nomatch h
  ops k _ := ⟨casesInfo?_nil k, by simp [ctorArity?, findConst],
    fun _ h => by simp [findConst] at h, fun _ h => by simp [findConst] at h⟩

end EraseProof.Machine.Trav.M
