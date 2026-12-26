import Middle.ComposeK.Iface7.PremisesE
import EraseProof.Machine.Iface7.KnRec

/-!
# The premise bundle with `NoShadow` reduced to `visitMutual`

`NRPremisesF`: `NRPremisesE` with the premise `hns` (`NoShadow` of the eraser's output) replaced by
`hmut`, the invariant `KnI` over the runs of `visitMutual` from states in which the constant is
unregistered (at every fuel at which the runs of `visitExpr` below keep `KnI`). `hns` follows from
`hmut`, with `CoreEnvM` assembled from `FrontHyp`,
the closure facts and the bundle (as in `travMRStatementFN_of_premisesCC`), `BoolDecl` from
`MachineSrc` (`boolDecl_of_sub`), and `Nat.beq`, `Nat.sub` in the closure (the bundle's `hax`) and no
block names (`knNotBlock_natAx`).

`travMRStatementFN_of_premisesF`, `lean_veir_correct_DCLEAN_of_premisesF`,
`lean_veir_correct_DCLEAN_pass_of_premisesF`.

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`); `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface7

open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 EraseProof.Machine.Iface6
  EraseProof.Machine.Iface4 EraseProof.Machine.Iface5 EraseProof.Machine.Iface3
  EraseProof.Machine.Trav EraseProof.Machine.Trav.M EraseProof.Machine.Iface7

/-- **The premise bundle with `hns` replaced by the `visitMutual` sub-arm of `KnI`**.
Counterpart: none. -/
structure NRPremisesF {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : MutEnvMR E B P decls view cfg (fun _ => False) Q
  hD : FrameM.DeclsOK ⟨decls, view⟩ cfg
  hnx : ∀ c, (c = ``Int.neg ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨ c = ``Nat.rec) →
      ∀ ci, findDecl decls c = some ci →
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) →
      c ≠ ``Nat.rec ∧
        (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true)
  hQm : ∀ {d e}, Q (.mdata d e) → Q e
  hQl : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
      Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y))
  hQv : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
      Q v ∧ FrameM.MachineFreeM cfg v
  hQb : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
      Q (b.instantiate1' (.fvar y))
  hQp : ∀ {s i b}, Q (.proj s i b) → Q b
  hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → Q (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        Q (natLimbSplit k) ∧ ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T
  hQfv : ∀ x, Q (.fvar x)
  hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a
  hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x))
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us →
      (Steps.spineArgs e).length = 1 ∧ Q (.lit (.natVal 1))
  hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.all = [``Nat] ∧
      ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true
  hrecQ : ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      c = ``Nat.rec ∧
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ (Steps.spineArgs e).length ∧
      ∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → motiveErasableB decls m = true
  htypR : ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
        {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs e, ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A
  hF : FragLAM Q
  hC : FragCasesNM cfg Q
  hNEi : ∀ iv, findDecl decls ``Nat = some (.inductInfo iv) →
    iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0
  hNv : NatEnvM E B
  hO : CasesNatOracleM decls Q
  hirr : cfg.remove_irrel_constr_args = false
  hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg
  hdum0 : findConst decls `_inhabitedExprDummy = none
  hax : ∀ n ∈ natAxNames, ∃ ci, findDecl (evalEnvOf view cfg decls).decls n = some ci ∧
    ErasesDeclM E B (evalEnvOf view cfg decls) ci ⟨none⟩
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec
  hmut : ∀ i, (∀ j ≤ i, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) →
    ∀ c st tc ps st' ps', tc.config = cfg → KnI (evalEnvOf view cfg decls) st →
    st.constants[c]? = none →
    (visitMutual (m := PureM) i c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
    KnI (evalEnvOf view cfg decls) st'
  hdeps : EraseProof.Machine.DepClosedA decls (axiomatized view cfg)
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- **The traversal statement from `NRPremisesF`** (`travMRStatementFN_of_premisesE` with `hns`
derived from `hinj`, the axiom declarations and the closure facts). Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFN_of_premisesF
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesF p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFN :=
  travMRStatementFN_of_premisesE fun p hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H p hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    have hG : CoreEnvM p.E p.B p.P decls p.view p.cfg :=
      ⟨hF.henv, hF.hwf, hsub, h.hdeps, hbn, h.hphase, fun _ _ => h.hirr, har, h.hD.idx⟩
    have hbd : BoolDecl (evalEnvOf p.view p.cfg decls) :=
      boolDecl_of_sub hsub (fun n hn => hin n (by simp only [List.mem_cons, List.not_mem_nil] at hn ⊢; tauto))
        hM.boolDecl
    have hpres : ∀ {n}, n ∈ natAxNames → (findDecl decls n).isSome := fun {n} hn => by
      obtain ⟨ci, hc, -⟩ := h.hax n hn
      exact Option.isSome_iff_exists.2 ⟨ci, hc⟩
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
      hD := h.hD
      hnx := h.hnx
      hQm := h.hQm
      hQl := h.hQl
      hQv := h.hQv
      hQb := h.hQb
      hQp := h.hQp
      hsplit := h.hsplit
      hQfv := h.hQfv
      hQapp := h.hQapp
      hQfvapp := h.hQfvapp
      hhead := h.hhead
      hsucc := h.hsucc
      hNR := h.hNR
      hrecQ := h.hrecQ
      htypR := h.htypR
      hF := h.hF
      hC := h.hC
      hNEi := h.hNEi
      hNv := h.hNv
      hO := h.hO
      hirr := h.hirr
      hint := h.hint
      hdum0 := h.hdum0
      hax := h.hax
      hdd := h.hdd
      hq := h.hq
      hkd := h.hkd
      hdeps := h.hdeps
      hphase := h.hphase
      hns := noShadow_of_mut (e := p.e) hG hinj (axDeclOKM_of h.hax) hnat hext h.hirr hbd
        (hpres beq_mem_natAxNames) (knNotBlock_natAx _ _ beq_mem_natAxNames)
        (hpres sub_mem_natAxNames) (knNotBlock_natAx _ _ sub_mem_natAxNames) h.hmut
    }

/-- **Lean to VeIR from `NRPremisesF`**. Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_of_premisesF
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesF p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN :=
  lean_veir_correct_DCLEAN_of_travFN (travMRStatementFN_of_premisesF H)

/-- **Lean to VeIR over the compiler composed with the η-pass, from `NRPremisesF`**.
Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_pass_of_premisesF
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesF p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN_pass :=
  lean_veir_correct_DCLEAN_pass (lean_veir_correct_DCLEAN_of_premisesF H)

end Middle.ComposeK.Iface7
