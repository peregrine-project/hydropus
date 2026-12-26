import EraseProof.Machine.Iface4.CasesNatN

/-!
# The premise on the state for the `Nat.casesOn` branch

At `nat := .machine` the eraser translates `Nat.casesOn` through the operations `Nat.beq` and
`Nat.sub`. `NatR st fv` says that these are registered in the state `st` and are not among the fix
variables `fv`, so that they erase to λ□ constants.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame StepsCases Machine

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **`ExprSpecN` under a predicate `R` of the start state and the context's fix variables**
(`ExprSpecMI` with its state predicate `I` and fix-variable set `X`). Counterpart:
`erases_erase` (`MR E/ErasureFunction.v:1228`). -/
def ExprSpecNP (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop)
    (fuel : Nat) (e : Lean.Expr) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃tc : TravCtx⦄ ⦃t : Metalean.Expr ζ lps.length n⦄, TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
  ∀ ⦃st : ErasureState⦄ ⦃ps : PureState⦄ ⦃r : LBTerm⦄ ⦃st' : ErasureState⦄ ⦃ps' : PureState⦄,
    Steps.CtxOK E B lps Γ Δ cfg tc ps → StateOKMX E B (evalEnvOf view cfg decls) st →
    R st tc.fixvars →
    (visitExpr (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next

/-- **`CasesSatSpecN` under a predicate `R` of the start state and the context's fix variables**
(`CasesSatSpecMI` with its state predicate `I` and fix-variable set `X`). Counterpart: the `tCase` case
of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
def CasesSatSpecNP (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (Q : Lean.Expr → Prop)
    (R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop) (j : Nat) (c : Name)
    (ci : CasesInfo) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃us : List Level⦄ ⦃as : List Lean.Expr⦄ ⦃t : Metalean.Expr ζ lps.length n⦄
    ⦃st : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps : PureState⦄ ⦃r : LBTerm⦄ ⦃st' : ErasureState⦄
    ⦃ps' : PureState⦄,
    CtxOK E B lps Γ Δ cfg tc ps →
    Q (mkAppN (.const c us) as.toArray) →
    StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
    TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t → (∃ T, E[Γ] ⊢ t : T) →
    ci.arity ≤ as.length →
    (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps') →
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next

/-- **`goN_spec` under a predicate `R`** of the state and fix variables, which the η-expansion
keeps (it changes neither). Counterpart: none (MetaRocq η-expands in λ□,
`MR E/EEtaExpanded.v`). -/
theorem goNP_spec {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hG : CoreEnvM E B P decls view cfg)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x))) {j : Nat} {c : Name} {ci : CasesInfo}
    {ci₀ : ConstantInfo} {us : List Level} (hsat : CasesSatSpecNP E B view cfg decls Q R j c ci)
    (hd : findDecl decls c = some ci₀)
    (hspec : specialArity (evalEnvOf view cfg decls) c = some ci.arity)
    (hsp : ∀ b, B c = some b → b.isSpecial = false) :
    ∀ (f : Nat) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {as : List Lean.Expr} {T : Lean.Expr}
      {t : Metalean.Expr ζ lps.length n} {st : ErasureState} {tc : TravCtx} {ps : PureState}
      {r : LBTerm} {st' : ErasureState} {ps' : PureState},
      CtxOK E B lps Γ Δ cfg tc ps →
      Q (mkAppN (.const c us) as.toArray) →
      StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
      TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t → (∃ U, E[Γ] ⊢ t : U) →
      (as.length < ci.arity → piInst as (Pure.instLevels ci₀.levelParams us ci₀.type) = some T ∧
        ci.arity - as.length ≤ forallArity T ∧ ∃ T', TrM E B lps Γ Δ T T' ∧ E[Γ] ⊢ t : T') →
      (withAppEtaToMinArity.go (m := PureM) ci.arity
        (fun _ args => visitCases (m := PureM) j ci args) f T (.const c us) as.toArray).runPure
          st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
      (as.length < ci.arity → ∃ e', (evalEnvOf view cfg decls).etaSpine? c us as = some e' ∧
        ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e' r) ∧
      (ci.arity ≤ as.length →
        ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r) ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hns : ∀ as : List Lean.Expr, ¬ SpecialHead B (mkAppN (.const c us) as.toArray) := by
    rintro as ⟨c', us', b, hc', hb, hs⟩
    rw [SrcDefeq.getAppFn_mkAppN_const] at hc'
    cases hc'
    rw [hsp b hb] at hs
    cases hs
  intro f
  induction f with
  | zero =>
    intro lps n Γ Δ as T t st tc ps r st' ps' _ _ _ _ _ _ _ hrun
    rw [withAppEtaToMinArity.go] at hrun
    cases hrun
  | succ f ih =>
    intro lps n Γ Δ as T t st tc ps r st' ps' hctx hq hok hR he ht0 hshape hrun
    rw [withAppEtaToMinArity.go] at hrun
    split at hrun
    · rename_i hge
      simp only [List.size_toArray, ge_iff_le] at hge
      obtain ⟨h1, h2, h3, h4, h5⟩ := hsat hctx hq hok hR he ht0 hge hrun
      exact ⟨fun h => absurd hge (by omega), fun _ => h1, h2, h3, h4, h5⟩
    · rename_i hge
      simp only [List.size_toArray, ge_iff_le, Nat.not_le] at hge
      obtain ⟨hpi, hTa, htyp⟩ := hshape hge
      obtain ⟨x, A, b, bi, b₀, rfl, heta⟩ := etaSpine?_cases (σ := evalEnvOf view cfg decls)
        (us := us) hd hspec hge hpi hTa
      rw [forallMonocular_run, runPure_bind] at hrun
      obtain ⟨⟨⟨r₁, st₁⟩, ps₁⟩, hgo, hrun⟩ := OracleWhnf.ok_of_bind hrun
      dsimp only at hrun
      rw [mkLambda_run (l := ⟨pureFVar ps.next, x, A, none⟩) rfl rfl] at hrun
      cases hrun
      obtain ⟨T', hTT', htT'⟩ := htyp
      obtain ⟨A₁, B₁, rfl, hA, hb⟩ := SrcDefeq.trM_forallE_inv hTT'
      obtain ⟨_, hTs⟩ := htT'.regular
      have hA₁ : E[Γ] ⊢ A₁ typ := (Metalean.Defeq.forallE_inv hTs).1
      have hxΔ := hctx.freshNext
      have hctx' := hctx.pushFVar (nm := x) hA hA₁ (tc.lctx.mkLocalDecl (pureFVar ps.next) x A bi)
      have harr : as.toArray.push (Lean.Expr.fvar (pureFVar ps.next)) =
          (as ++ [Lean.Expr.fvar (pureFVar ps.next)]).toArray := by simp
      rw [harr] at hgo
      have hsnoc := SrcDefeq.mkAppN_snoc c us as (Lean.Expr.fvar (pureFVar ps.next))
      have he' : TrM E B lps (Γ.snoc A₁) (Δ.pushLam (some (pureFVar ps.next)))
          (mkAppN (.const c us) (as ++ [Lean.Expr.fvar (pureFVar ps.next)]).toArray)
          (.app t.wk (.var (Fin.last n))) := by
        rw [hsnoc]
        exact .app (hns as) (TrM.weakFV hxΔ he)
          (TrM.fvar (by simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote]))
      have ht' := app_var_typed htT' hctx'.wf
      have hpi' : piInst (as ++ [Lean.Expr.fvar (pureFVar ps.next)])
          (Pure.instLevels ci₀.levelParams us ci₀.type) =
          some (b.instantiate1' (Lean.Expr.fvar (pureFVar ps.next))) := by
        rw [SimIota.piInst_append, hpi]; rfl
      have hTa' : ci.arity - (as ++ [Lean.Expr.fvar (pureFVar ps.next)]).length ≤
          forallArity (b.instantiate1' (Lean.Expr.fvar (pureFVar ps.next))) := by
        have := forallArity_inst (Lean.Expr.fvar (pureFVar ps.next)) b 0
        simp only [forallArity] at hTa
        simp only [List.length_append, List.length_singleton]
        omega
      obtain ⟨hshort, hsat', hdeps, hok', hx', hn'⟩ := ih hctx'
        (by rw [hsnoc]; exact hQfvapp _ _ hq) hok hR he' ⟨_, ht'⟩
        (fun _ => ⟨hpi', hTa', B₁, TrM.inst_fvar hxΔ hb, ht'⟩) hgo
      obtain ⟨ar, har, -, hsh, hst⟩ := SimIota.etaSpine?_snoc (Lean.Expr.fvar (pureFVar ps.next)) heta
      rw [hspec] at har
      cases har
      have hb₀ : ErasesMR E B lps (evalEnvOf view cfg decls) (Γ.snoc A₁)
          (Δ.pushLam (some (pureFVar ps.next))) (b₀.instantiate1' (Lean.Expr.fvar (pureFVar ps.next)))
          r₁ := by
        by_cases hlt' : as.length + 1 < ci.arity
        · obtain ⟨e', he'', her⟩ := hshort (by simpa using hlt')
          rw [hsh hlt'] at he''
          cases he''
          exact her
        · rw [hst (by omega)]
          exact hsat' (by simp; omega)
      have hcl : closedn 0 r₁ = true := by
        have hsp' : ErasesMR E B lps (evalEnvOf view cfg decls) (Γ.snoc A₁)
            (Δ.pushLam (some (pureFVar ps.next)))
            (mkAppN (.const c us) (as ++ [Lean.Expr.fvar (pureFVar ps.next)]).toArray) r₁ := by
          by_cases hlt' : as.length + 1 < ci.arity
          · exact .eta (hsh hlt') hb₀
          · exact hsat' (by simp; omega)
        have := ErasesM.closed he' hsp'.toM
        rwa [countP_none hctx'.nobv] at this
      have hfv : FVarsIn (· ≠ pureFVar ps.next) (Lean.Expr.lam x A b₀ bi) := by
        have h := fvarsIn_etaSpine heta
          (fun ci' hci' => fvarsIn_mono (fun _ h => h.elim)
            (AbsFV.closed_types hG.prog hG.sub c ci' hci').2) (TrM.fvarsIn he)
        exact fvarsIn_mono (fun y hy hyx => by subst hyx; simp [hxΔ] at hy) h
      refine ⟨fun _ => ⟨_, heta, .lam hA hA₁ (ErasesMR.abstract hG.prog hG.sub hxΔ hfv.2 hcl hb₀)⟩,
        fun h => absurd h (by omega), .lambda (ErasesDepsMR.toBvar hdeps 0), hok', hx',
        Nat.le_trans (Nat.le_succ _) hn'⟩


/-- **`casesN_step_of_sat` under a predicate `R`** of the state and fix variables: the `casesOn` step at `fuel + 1` from the correctness of `visitCases` on saturated spines
(`CasesSatSpec`) at the fuel `visitConstApp` passes it: after the oracle (`visitExpr_box`), a
spine headed by the recognized `casesOn` constant `c` reaches `withAppEtaToMinArity` with the
oracle's type of the spine, which is the declared type of `c` instantiated (`inferType_spine`,
the recognizer's `Π`s); a short spine erases as its η-expansion (`go_spec`, `ErasesM.eta`), a
saturated one as `visitCases` erases it. Reference: the `tCase` case of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem casesNP_step_of_sat {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hG : CoreEnvM E B P decls view cfg)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x))) {fuel : Nat}
    {e : Lean.Expr} {c : Name} {us : List Level}
    {ci : CasesInfo} (hc : e.getAppFn = .const c us) (hci : casesInfo? decls c = some ci)
    (hsat : ∀ j, j + 2 = fuel → CasesSatSpecNP E B view cfg decls Q R j c ci) (hq : Q e) :
    ExprSpecNP E B view cfg decls R (fuel + 1) e := by
  intro lps n Γ Δ tc t he ht st ps r st' ps' hctx hok hR hrun
  have hor2 : (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok true ∧ r = .box ∧ st' = st ∧
      ps' = ps) ∨ (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false ∧
      (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) := by
    cases e with
    | app f a => rw [visitExpr] at hrun; exact oracle_run hrun
    | const c' us' => rw [visitExpr] at hrun; exact oracle_run hrun
    | _ => simp [Lean.Expr.getAppFn] at hc
  rcases hor2 with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hvA⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  clear hrun
  obtain ⟨iv, d, -, hd, har, hfa⟩ := casesInfo?_arity hci
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hc]; exact mkAppN_spine e
  have hA : (e.withApp fun _ as => as) = (Steps.spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hspc : ∀ b, B c = some b → b.isSpecial = false := by
    intro b hb
    cases hs : b.isSpecial
    · rfl
    · exfalso
      rcases SrcDefeq.special_kind hG.prog hb hs
        (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hd) with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  cases fuel with
  | zero => rw [visitApp] at hvA; cases hvA
  | succ k =>
  rw [visitApp] at hvA
  split at hvA
  swap
  · rename_i hne; exact absurd hc (hne c us)
  cases k with
  | zero => rw [visitConstApp] at hvA; cases hvA
  | succ j =>
  rw [visitConstApp, withApp_eq] at hvA
  split at hvA
  swap
  · rename_i hne; exact absurd hc (hne c us)
  rename_i c' us' hc'
  rw [hc] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) c) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((some ci, st), ps) by
    show Except.ok ((casesInfo? decls c, st), ps) = _; rw [hci], ok_bind'] at hvA
  dsimp only at hvA
  rw [Erasure.withAppEtaToMinArity, runPure_read_bind, runPure_read_bind, runPure_bind,
    runPure_liftM, inferType_run] at hvA
  cases hinf : Pure.inferType ⟨decls⟩ oracleFuel tc.locals List.nil e with
  | error err => rw [hinf] at hvA; cases hvA
  | «ok» T =>
  rw [hinf] at hvA
  dsimp only [Except.map] at hvA
  rw [ok_bind', ok_bind'] at hvA
  dsimp only at hvA
  rw [withApp_eq, hc, hA] at hvA
  have hdc : findConst decls c = some (.defnInfo d) := hd
  have hle : ∀ {as : List Lean.Expr}, as.length < ci.arity →
      as.length ≤ forallArity (Pure.instLevels d.levelParams us d.type) := fun h => by
    rw [forallArity_instLevels]; omega
  have he' : TrM E B lps Γ Δ (mkAppN (.const c us) (Steps.spineArgs e).toArray) t := by
    rw [hsp]; exact he
  obtain ⟨hshort, hsat', hdeps, hok', hx', hn'⟩ := goNP_spec (us := us) hG hQfvapp (hsat j rfl) hd
    (specialArity_cases hci) hspc j hctx (by rw [hsp]; exact hq) hok hR he' ht
    (fun hlt => by
      have hpi : piInst (Steps.spineArgs e) (Pure.instLevels d.levelParams us d.type) = some T :=
        inferType_spine (cx := ⟨decls⟩) (ls := tc.locals) hdc (Steps.spineArgs e) (hle hlt)
        (by rw [hsp]; exact hinf)
      obtain ⟨T₀, hT₀, hfT⟩ := piInst_isSome (Steps.spineArgs e) (hle hlt)
      rw [hpi] at hT₀
      cases hT₀
      rw [forallArity_instLevels] at hfT
      exact ⟨hpi, by omega, Pure.inferType_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals
        hctx.nobv he ht hinf⟩) hvA
  refine ⟨?_, hdeps, hok', hx', hn'⟩
  by_cases hlt : (Steps.spineArgs e).length < ci.arity
  · obtain ⟨e', heta, her⟩ := hshort hlt
    have := ErasesMR.eta heta her
    rwa [hsp] at this
  · have := hsat' (by omega)
    rwa [hsp] at this

/-- The predicate of the `Nat.casesOn` branch: the operations are registered and are no fix
variables. Counterpart: none. -/
def NatR (st : ErasureState) (fv : Option (Erasure.AssocMap Name FVarId)) : Prop :=
  NatDepsReg st ∧ (fv.bind fun m => m[``Nat.beq]?) = none ∧ (fv.bind fun m => m[``Nat.sub]?) = none

/-- **`visitCases` on saturated spines over `StateOKMX` with the `Nat` branch**
(`casesSatSpecM_ofNI` at the corrected relation, without the scope), under `NatR`.
Counterpart: the `tCase` case of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem casesSatSpecNP_ofN (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hC : FragCasesNM cfg Q) (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B)
    (hO : CasesNatOracleM decls Q) (hinj : KernameInj decls)
    (hmach : cfg.nat = .machine) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    {j : Nat} (ih : ∀ m ≤ j, ∀ e, Q e → ExprSpecN E B view cfg decls m e) {c : Name}
    {ci : CasesInfo} (hci : casesInfo? decls c = some ci) :
    CasesSatSpecNP E B view cfg decls Q NatR j c ci := by
  intro lps n Γ Δ us as t st tc ps r st' ps' hctx hq hok hR he ht hsat hrun
  obtain ⟨hI, hXb, hXs⟩ := hR
  obtain ⟨iv, cd, hiv, hd, hdn, -, har, hdp⟩ := casesInfo?_eval (view := view) (cfg := cfg) hci
  by_cases hlp : cd.levelParams.length = iv.levelParams.length
  · exact casesSatN_box hG hci hd hiv hlp hctx hok he ht hsat hrun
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
    · exact casesSatN_reduced hG hF.appQ ih hci hd hiv hlp hred.2 hu hred.1 hctx hq hok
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
        exact casesSatN_caseNat hG hF ih hci hd hiv hlp hu hctx hq hok hI hinj he ht hsat
          hmach hN (hNE.natInd iv hivN) (hC.natLam us as hq) (hC.natMF us as hq) hD hbd hXb hXs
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
      · refine casesSatN_case hG hF hQfvapp ih hci hd hiv hlp hu hc3 hctx hq hok he ht
          hsat ⟨fun h => hN ?_, hC.notInt c us as hq⟩ hrun
        rw [hc₀] at h
        cases h
        rw [hname]; exact hT₀

/-- **The `casesOn` step over `StateOKMX` with `Nat.casesOn`**
(`visitExprM_cases_stepNI` at the corrected relation, without the scope), under `NatR`.
Counterpart: the `tCase` case of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem exprSpecNP_casesN (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hC : FragCasesNM cfg Q) (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B)
    (hO : CasesNatOracleM decls Q) (hinj : KernameInj decls)
    (hmach : cfg.nat = .machine) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo}
    (ih : ∀ m ≤ fuel, ∀ e, Q e → ExprSpecN E B view cfg decls m e)
    (hc : e.getAppFn = .const c us) (hci : casesInfo? decls c = some ci) (hq : Q e) :
    ExprSpecNP E B view cfg decls NatR (fuel + 1) e :=
  casesNP_step_of_sat hG hC.fvApp hc hci (fun j hj =>
    casesSatSpecNP_ofN hG hF hC.fvApp hC hNE hNv hO hinj hmach hD hbd
      (fun m hm => ih m (by omega)) hci) hq

end

end EraseProof.Machine.Iface4
