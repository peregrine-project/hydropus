import Middle.ComposeK.Iface6.PassFN
import EraseProof.Machine.Iface6.EnvFacts
import EraseProof.Machine.Iface6.ProgEnvK
import EraseProof.Machine.Iface7.NoLimbsCore

/-!
# The open step from a premise bundle

`NRPremises`: the premises of the erasure traversal at one program that the context of the open
step does not give (that context gives `FrontHyp`'s translation and typing of the main term,
`realisedAxB`, the configuration and the run). The conjunct `noLimbsProg` is
`EraseProof.Machine.Iface7.noLimbsProg_of_core`, without a literal bound.
`travMRStatementFN_of_premises`: the open step from `NRPremises` at every program
(`travMRStatementFN_of_premisesC`: the bundle may use the closure facts of
`collectDepsMachine_spec`); `lean_veir_correct_DCLEAN_of_premises`: the end-to-end statement
from it.

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`); `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface6

open Middle.ComposeK.Iface5 EraseProof.Machine.Iface6 EraseProof.Machine.Iface4
  EraseProof.Machine.Iface5 EraseProof.Machine.Iface3 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M

/-- **The premises of the open step at one program** (those of the erasure traversal that the
context of the open step does not give: the environment facts `CoreEnvM`, the facts on mutual blocks (field `hM`),
`FrameM.DeclsOK`, the fragment `Q` with its closure conditions, the `casesOn` premises, `NoShadow` of the output; no literal bound;
`hdd` asks `Decidable` declared as in Lean only when the closure declares a realised operation with
a `Decidable` result, `DecOpIn`).
Counterpart: none. -/
structure NRPremises {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hG : CoreEnvM E B P decls view cfg
  hM : MutEnvMR E B P decls view cfg (fun _ => False) Q
  hD : FrameM.DeclsOK ⟨decls, view⟩ cfg
  hnx : ∀ c, (c = ``Int.neg ∨ c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
      c = ``Nat.rec) → ∀ ci, findDecl decls c = some ci →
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
      (c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧ ¬ SpecialHead B (.const c us) ∧
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
  hz0 : ∀ cv, findDecl decls ``Nat.zero = some (.ctorInfo cv) → cv.numParams + cv.numFields = 0
  hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us →
      (Steps.spineArgs e).length = 1 ∧ ∀ {lps : List Name} {n : Nat}
        {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok →
        (Q (.lit (.natVal 1)) ∧
          ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A) ∧
        ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1))
  hcl : ClosedDecls decls
  hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec
  hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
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
  hNE : NatCasesEnvM decls
  hNv : NatEnvM E B
  hO : CasesNatOracleM decls Q
  hirr : cfg.remove_irrel_constr_args = false
  hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1
  hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg
  hdum0 : findConst decls `_inhabitedExprDummy = none
  hinj : KernameInj decls
  hax : AxDeclOKM E B (evalEnvOf view cfg decls)
  hbd : BoolDecl (evalEnvOf view cfg decls)
  hnpB : ¬ PropInductive E B ``Bool
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec
  hns : ∀ (pr : Program) (inl : List Kername), erasePureD view cfg decls e = .ok (pr, inl) →
    ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv

/-- **The traversal statement from the premises at every program**: the open step of the
end-to-end statement reduces to `NRPremises` (the traversal's theorem at each program and
`EraseProof.Machine.Iface7.noLimbsProg_of_core`).
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFN_of_premises
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        ∃ Q, NRPremises p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFN := by
  intro p hF hnat hext hM hC hS _ decls pr inl hcd hrb hep
  obtain ⟨Q, h⟩ := H p hF hnat hext hM hC hS decls hcd hrb
  obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres⟩ := erasePureD_travMR_natRZ h.hG h.hM h.hD h.hnx h.hQm h.hQl h.hQv h.hQb h.hQp h.hsplit h.hQfv h.hQapp h.hQfvapp h.hhead h.hz0 h.hs1 h.hsucc (hnatC_of h.hG h.hNE) h.hcl h.hnb h.hNR h.hrecQ h.htypR h.hF h.hC h.hNE h.hNv h.hO h.hirr (realisedAxV_of_B hrb) h.hall h.hint h.hdum0 h.hinj h.hax hnat hext h.hbd h.hnpB h.hdd h.hq hF.he hF.hty h.hkd hep (h.hns pr inl hep)
  exact ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres,
    EraseProof.Machine.Iface7.noLimbsProg_of_core h.hG hnat h.hirr hep⟩

/-- **Lean to VeIR from the premises at every program** (the end-to-end statement from the open
step, with `travMRStatementFN_of_premises`). Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_of_premises
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        ∃ Q, NRPremises p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN :=
  lean_veir_correct_DCLEAN_of_travFN (travMRStatementFN_of_premises H)


/-- **The traversal statement from the premises, given the closure facts of `collectDepsMachine`**:
`travMRStatementFN_of_premises` where the bundle may use the facts that
`collectDepsMachine_spec` derives from `FrontHyp`, `CollectMHyp` and `MachineSrc` (the closure is a
sub-environment of the program, `KernameInj`, `BlockNamesInj`, `ArityTypes`, and `Nat.zero`,
`Nat.succ`, `Bool`, `Bool.false`, `Bool.true` are in it). Counterpart: `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFN_of_premisesC
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremises p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFN :=
  travMRStatementFN_of_premises fun p hF hnat hext hM hC hS decls hcd hrb => by
    obtain ⟨hsub, -, -, -, -, hinj, hbn, har, hin⟩ :=
      collectDepsMachine_spec hF.henv hF.hview hF.hpre hF.he hC hM hcd
    exact H p hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin

/-- **The premise bundle without what the front facts give** (`NRPremises` without `CoreEnvM`'s
fields `ProgEnv`, `EnvWF`, `SubEnv`, `BlockNamesInj`, `ArityTypes` and without `KernameInj`, which
`FrontHyp` and `collectDepsMachine_spec` give, without the arities `hz0`, `hs1` of `Nat.zero`
and `Nat.succ`, which `hz0_of` and `hs1_of` derive from `CoreEnvM` and `NatEnvM`, and without
`ClosedDecls` and `NoIndexFields`, the fields `closed` and `idx` of `hD`, and without the
inductive-wise `remove_irrel_constr_args` premise, which `hirr` gives, and without `KnNotBlock … Nat.rec`, which holds
outright, `knNotBlock_natRec`, as does `AxDeclOKM`'s `KnNotBlock` part, `axDeclOKM_of`; `hnx`
without its case `Nat.succ`, `hnx_of`; `hall` at inductives only, `hall_of`; `hNR` without the
name of `Nat.rec`'s recursor, `hNR_of`; `hsucc` without the literal `1`'s translation, typing
and non-erasability; `hhead` without its kername conjunct and `¬ SpecialHead`, `hhead_of`, `hhead2_of`).
Counterpart: none. -/
structure NRPremisesC {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hNE : NatCasesEnvM decls
  hNv : NatEnvM E B
  hO : CasesNatOracleM decls Q
  hirr : cfg.remove_irrel_constr_args = false
  hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ iv, findConst decls d = some (.inductInfo iv) → iv.all.length = 1
  hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg
  hdum0 : findConst decls `_inhabitedExprDummy = none
  hax : ∀ n ∈ natAxNames, ∃ ci, findDecl (evalEnvOf view cfg decls).decls n = some ci ∧
    ErasesDeclM E B (evalEnvOf view cfg decls) ci ⟨none⟩
  hbd : BoolDecl (evalEnvOf view cfg decls)
  hnpB : ¬ PropInductive E B ``Bool
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec
  hns : ∀ (pr : Program) (inl : List Kername), erasePureD view cfg decls e = .ok (pr, inl) →
    ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv
  hdeps : EraseProof.Machine.DepClosedA decls (axiomatized view cfg)
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- **The traversal statement from the smaller bundle `NRPremisesC`** (`travMRStatementFN_of_premisesC`
with `CoreEnvM` assembled from `FrontHyp`, the closure facts, the bundle's `hdeps` (`DepClosedA`),
`PhaseIDecl` and `hirr` and `NoIndexFields` of `hD`). Counterpart: `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFN_of_premisesCC
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesC p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFN :=
  travMRStatementFN_of_premisesC fun p hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H p hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    have hG : CoreEnvM p.E p.B p.P decls p.view p.cfg :=
      ⟨hF.henv, hF.hwf, hsub, h.hdeps, hbn, h.hphase, fun _ _ => h.hirr, har, h.hD.idx⟩
    refine ⟨Q, ?_⟩
    exact {
      hG := hG
      hM := h.hM
      hD := h.hD
      hnx := hnx_of hG h.hNv h.hnx
      hQm := h.hQm
      hQl := h.hQl
      hQv := h.hQv
      hQb := h.hQb
      hQp := h.hQp
      hsplit := h.hsplit
      hQfv := h.hQfv
      hQapp := h.hQapp
      hQfvapp := h.hQfvapp
      hhead := hhead_of h.hkd (hhead2_of hG h.hhead)
      hz0 := hz0_of hG h.hNv
      hs1 := hs1_of hG h.hNv
      hsucc := hsucc_of hG h.hNv h.hsucc
      hcl := h.hD.closed
      hnb := knNotBlock_natRec _
      hNR := hNR_of h.hNR
      hrecQ := h.hrecQ
      htypR := h.htypR
      hF := h.hF
      hC := h.hC
      hNE := h.hNE
      hNv := h.hNv
      hO := h.hO
      hirr := h.hirr
      hall := hall_of hG h.hall
      hint := h.hint
      hdum0 := h.hdum0
      hinj := hinj
      hax := axDeclOKM_of h.hax
      hbd := h.hbd
      hnpB := h.hnpB
      hdd := h.hdd
      hq := h.hq
      hkd := h.hkd
      hns := h.hns
    }

/-- **Lean to VeIR from the smaller bundle** (the end-to-end statement from the open step, with
`travMRStatementFN_of_premisesCC`). Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_of_premisesCC
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesC p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN :=
  lean_veir_correct_DCLEAN_of_travFN (travMRStatementFN_of_premisesCC H)

/-- **Lean to VeIR over the compiler composed with the η-pass, from the smaller bundle**
(`lean_veir_correct_DCLEAN_pass` with `lean_veir_correct_DCLEAN_of_premisesCC`): no premise
`SuccLamOK`. Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_pass_of_premisesCC
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesC p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN_pass :=
  lean_veir_correct_DCLEAN_pass (lean_veir_correct_DCLEAN_of_premisesCC H)

end Middle.ComposeK.Iface6
