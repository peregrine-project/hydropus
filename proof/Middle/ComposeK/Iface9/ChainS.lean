import Middle.ComposeK.Iface8.ChainR
import EraseProof.Machine.Iface9.MutualA
import EraseProof.Machine.Iface9.KnA

/-!
# The front statement at one program

`TravMRStatementFNAt p` is the statement about the eraser at the front program `p`. Under `FrontHyp p`,
machine `Nat`s, the option `preferAxiom` and the conditions on the source and its closure, it says that
every successful run of the eraser on the closure gives a λ□ program that

* is related to the main term by `ErasesMR` and to the environment by `ErasesDepsMR`;
* has a closed environment whose entries satisfy `MachineLenv`, `EntriesMR` and `AxResOK`;
* has no λ named `limbs` (`noLimbsProg`).

The file states it and proves nothing about it.

Counterpart: MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`); CertiRocq's
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface9

open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 Middle.ComposeK.Iface7 Middle.ComposeK.Iface8
  EraseProof.Machine.Iface6 EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface3 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  EraseProof.Machine.Iface7 EraseProof.Machine.Iface8

/-- **The front statement at one program**: a successful run of the eraser on the closure gives a λ□
program related to the source by `ErasesMR` and `ErasesDepsMR`, with the environment conditions that
the later passes need. It has no condition on the successor alternatives of the program's `Nat.casesOn`
spines (`SuccLamOK`, a premise of `TravMRStatementFN`): the condition on `Nat.casesOn` that the proof uses
is about the terms of the closure. -/
abbrev TravMRStatementFNAt (p : FrontProg) : Prop :=
    FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
    ∀ (decls : List ConstantInfo) (pr : Program) (inl : List Kername),
      collectDepsMachine p.view p.cfg p.e = .ok decls →
      realisedAxB p.view p.cfg decls = true →
      erasePureD p.view p.cfg decls p.e = .ok (pr, inl) →
      ∃ lenv tb, pr = .untyped lenv (some tb) ∧
        EraseProof.Machine.ErasesMR p.E p.B p.lps (evalEnvOf p.view p.cfg decls) .nil List.nil
          p.e tb ∧
        EraseProof.Machine.ErasesDepsMR p.E p.B (evalEnvOf p.view p.cfg decls) lenv tb ∧
        LenvClosed lenv ∧ EraseProof.Machine.MachineLenv p.E p.B (evalEnvOf p.view p.cfg decls) lenv ∧
        EntriesMR p.E p.B (evalEnvOf p.view p.cfg decls) lenv ∧
        LcnfProof.LBEnv.G0.N.AxResOK lenv ∧ Middle.LBoxNat.noLimbsProg (lenv, tb) = true

/-- `TravMRStatementFNAt` at every program gives `TravMRStatementFN`, which has the premise `SuccLamOK` more. -/
theorem travMRStatementFN_of_at (H : ∀ p, TravMRStatementFNAt p) : TravMRStatementFN :=
  fun p hF hnat hext hM hC hS _ => H p hF hnat hext hM hC hS

/-- `NRPremises` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesS0 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hG : CoreEnvM E B P decls view cfg
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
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

/-- `travMRStatementFN_of_premises` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesS0
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        ∃ Q, NRPremisesS0 p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p := by
  intro hF hnat hext hM hC hS decls pr inl hcd hrb hep
  obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb
  obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres⟩ := EraseProof.Machine.Iface9.erasePureD_travMR_natRZA h.hG h.hM h.hD h.hnx h.hQm h.hQl h.hQv h.hQb h.hQp h.hsplit h.hQfv h.hQapp h.hQfvapp h.hhead h.hz0 h.hs1 h.hsucc (hnatC_of h.hG h.hNE) h.hcl h.hnb h.hNR h.hrecQ h.htypR h.hF h.hC h.hNE h.hNv h.hO h.hirr (realisedAxV_of_B hrb) h.hall h.hint h.hdum0 h.hinj h.hax hnat hext h.hbd h.hnpB h.hdd h.hq hF.he hF.hty h.hkd hep (h.hns pr inl hep)
  exact ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres,
    EraseProof.Machine.Iface7.noLimbsProg_of_core h.hG hnat h.hirr hep⟩

/-- `travMRStatementFN_of_premisesC` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesS0C
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesS0 p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesS0 p fun hF hnat hext hM hC hS decls hcd hrb => by
    obtain ⟨hsub, -, -, -, -, hinj, hbn, har, hin⟩ :=
      collectDepsMachine_spec hF.henv hF.hview hF.hpre hF.he hC hM hcd
    exact H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin

/-- `NRPremisesC` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSC {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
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

/-- `travMRStatementFN_of_premisesCC` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSC
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSC p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesS0C p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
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

/-- `NRPremisesD` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSD {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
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
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec
  hns : ∀ (pr : Program) (inl : List Kername), erasePureD view cfg decls e = .ok (pr, inl) →
    ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv
  hdeps : EraseProof.Machine.DepClosedA decls (axiomatized view cfg)
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- `travMRStatementFN_of_premisesD` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSD
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSD p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSC p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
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
      hNE := h.hNE
      hNv := h.hNv
      hO := h.hO
      hirr := h.hirr
      hall := h.hall
      hint := h.hint
      hdum0 := h.hdum0
      hax := h.hax
      hbd := boolDecl_of_sub hsub (fun n hn => hin n (by simp only [List.mem_cons, List.not_mem_nil] at hn ⊢; tauto)) hM.boolDecl
      hnpB := hM.boolNP
      hdd := h.hdd
      hq := h.hq
      hkd := h.hkd
      hns := h.hns
      hdeps := h.hdeps
      hphase := h.hphase
    }

/-- `NRPremisesE` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSE {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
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
  hns : ∀ (pr : Program) (inl : List Kername), erasePureD view cfg decls e = .ok (pr, inl) →
    ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv
  hdeps : EraseProof.Machine.DepClosedA decls (axiomatized view cfg)
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- `travMRStatementFN_of_premisesE` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSE
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSE p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSD p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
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
      hNE := ⟨h.hNEi, natCasesOps_of hF.henv hsub hM.tableNS⟩
      hNv := h.hNv
      hO := h.hO
      hirr := h.hirr
      hall := hall_of_src (view := p.view) (cfg := p.cfg) hF.henv hsub hM.tableNS hM.natDecl
      hint := h.hint
      hdum0 := h.hdum0
      hax := h.hax
      hdd := h.hdd
      hq := h.hq
      hkd := h.hkd
      hns := h.hns
      hdeps := h.hdeps
      hphase := h.hphase
    }

/-- `NRPremisesFx` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSF {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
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
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q)
  hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false
  hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false
  hrnb : ∀ c r, findDecl decls c = some (.recInfo r) →
    KnNotBlock (evalEnvOf view cfg decls) c
  hdeps : EraseProof.Machine.DepClosedA decls (axiomatized view cfg)
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- `travMRStatementFN_of_premisesFx` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSF
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSF p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSE p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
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
      hns := EraseProof.Machine.Iface8.noShadow_of_mutE (e := p.e) hG hinj (axDeclOKM_of h.hax) hnat hext h.hirr hbd
        (hpres beq_mem_natAxNames) (knNotBlock_natAx _ _ beq_mem_natAxNames)
        (hpres sub_mem_natAxNames) (knNotBlock_natAx _ _ sub_mem_natAxNames) h.hmut
        h.hnq h.hNr h.hadd h.hrnb
    }

/-- `NRPremisesGx` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSG {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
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
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q)
  hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false
  hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false
  hrnb : ∀ c r, findDecl decls c = some (.recInfo r) →
    KnNotBlock (evalEnvOf view cfg decls) c
  hdeps : EraseProof.Machine.DepClosedA decls (axiomatized view cfg)
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- `travMRStatementFN_of_premisesGx` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSG
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSG p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSF p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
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
      hdd := h.hdd
      hq := h.hq
      hkd := h.hkd
      hmut := h.hmut
      hnq := h.hnq
      hNr := h.hNr
      hadd := h.hadd
      hrnb := h.hrnb
      hdeps := h.hdeps
      hphase := h.hphase
      hax := hax_of_src hsub hM.table hcd
    }

/-- `NRPremisesHx` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSH {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
  hD : FrameM.DeclsOK ⟨decls, view⟩ cfg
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
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q)
  hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false
  hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false
  hrnb : ∀ c r, findDecl decls c = some (.recInfo r) →
    KnNotBlock (evalEnvOf view cfg decls) c
  hdeps : EraseProof.Machine.DepClosedA decls (axiomatized view cfg)
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- `travMRStatementFN_of_premisesHx` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSH
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSH p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSG p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
      hD := h.hD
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
      hdd := h.hdd
      hq := h.hq
      hkd := h.hkd
      hmut := h.hmut
      hnq := h.hnq
      hNr := h.hNr
      hadd := h.hadd
      hrnb := h.hrnb
      hdeps := h.hdeps
      hphase := h.hphase
      hnx := hnx_of_src hsub hM.table hM.natRecKn h.hint h.hdum0
    }

/-- `NRPremisesIx` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSI {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
  hD : FrameM.DeclsOK ⟨decls, view⟩ cfg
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
  hNv : NatEnvM E B
  hO : CasesNatOracleM decls Q
  hirr : cfg.remove_irrel_constr_args = false
  hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg
  hdum0 : findConst decls `_inhabitedExprDummy = none
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q)
  hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false
  hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false
  hrnb : ∀ c r, findDecl decls c = some (.recInfo r) →
    KnNotBlock (evalEnvOf view cfg decls) c
  hdeps : EraseProof.Machine.DepClosedA decls (axiomatized view cfg)
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- `travMRStatementFN_of_premisesIx` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSI
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSI p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSH p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
      hD := h.hD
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
      hNv := h.hNv
      hO := h.hO
      hirr := h.hirr
      hint := h.hint
      hdum0 := h.hdum0
      hdd := h.hdd
      hq := h.hq
      hkd := h.hkd
      hmut := h.hmut
      hnq := h.hnq
      hNr := h.hNr
      hadd := h.hadd
      hrnb := h.hrnb
      hdeps := h.hdeps
      hphase := h.hphase
      hNEi := hNEi_of hsub hF.henv h.hNv
    }

/-- `NRPremisesJx` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSJ {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
  hD : FrameM.DeclsOK ⟨decls, view⟩ cfg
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
  hNv : NatEnvM E B
  hO : CasesNatOracleM decls Q
  hirr : cfg.remove_irrel_constr_args = false
  hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg
  hdum0 : findConst decls `_inhabitedExprDummy = none
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q)
  hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false
  hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false
  hrnb : ∀ c r, findDecl decls c = some (.recInfo r) →
    KnNotBlock (evalEnvOf view cfg decls) c
  hdeps : EraseProof.Machine.DepClosedA decls (axiomatized view cfg)
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- `travMRStatementFN_of_premisesJx` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSJ
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSJ p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSI p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    have hdA := (collectDepsMachine_spec hF.henv hF.hview hF.hpre hF.he hC hM hcd).2.1
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
      hD := h.hD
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
      hrecQ := h.hrecQ
      htypR := h.htypR
      hF := h.hF
      hC := h.hC
      hNv := h.hNv
      hO := h.hO
      hirr := h.hirr
      hint := h.hint
      hdum0 := h.hdum0
      hdd := h.hdd
      hq := h.hq
      hkd := h.hkd
      hmut := h.hmut
      hnq := h.hnq
      hNr := h.hNr
      hadd := h.hadd
      hrnb := h.hrnb
      hdeps := h.hdeps
      hphase := h.hphase
      hNR := hNR_of_src hsub hF.henv h.hNv hdA hnat
    }

/-- `NRPremisesKx` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSK {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
  hD : FrameM.DeclsOK ⟨decls, view⟩ cfg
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
  hNv : NatEnvM E B
  hO : CasesNatOracleM decls Q
  hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg
  hdum0 : findConst decls `_inhabitedExprDummy = none
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q)
  hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false
  hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false
  hrnb : ∀ c r, findDecl decls c = some (.recInfo r) →
    KnNotBlock (evalEnvOf view cfg decls) c
  hdeps : EraseProof.Machine.DepClosedA decls (axiomatized view cfg)
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- `travMRStatementFN_of_premisesKx` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSK
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSK p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSJ p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    have hbd : BoolDecl (evalEnvOf p.view p.cfg decls) :=
      boolDecl_of_sub hsub (fun n hn => hin n (by simp only [List.mem_cons, List.not_mem_nil] at hn ⊢; tauto))
        hM.boolDecl
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (hin ``Bool (by simp))
    obtain ⟨iv, rfl⟩ := boolInd_of_boolDecl hbd ci hci
    have hirr := irr_of_collect hcd (findDecl_eq_some hci).1
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
      hD := h.hD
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
      hrecQ := h.hrecQ
      htypR := h.htypR
      hF := h.hF
      hC := h.hC
      hNv := h.hNv
      hO := h.hO
      hint := h.hint
      hdum0 := h.hdum0
      hdd := h.hdd
      hq := h.hq
      hkd := h.hkd
      hmut := h.hmut
      hnq := h.hnq
      hNr := h.hNr
      hadd := h.hadd
      hrnb := h.hrnb
      hdeps := h.hdeps
      hphase := h.hphase
      hirr := hirr
    }

/-- `NRPremisesLx` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSL {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
  hD : FrameM.DeclsOK ⟨decls, view⟩ cfg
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
  hNv : NatEnvM E B
  hO : CasesNatOracleM decls Q
  hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg
  hdum0 : findConst decls `_inhabitedExprDummy = none
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q)
  hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false
  hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false
  hrnb : ∀ c r, findDecl decls c = some (.recInfo r) →
    KnNotBlock (evalEnvOf view cfg decls) c
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- `travMRStatementFN_of_premisesLx` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSL
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSL p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSK p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    obtain ⟨-, hdeps, -⟩ := collectDepsMachine_spec hF.henv hF.hview hF.hpre hF.he hC hM hcd
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
      hD := h.hD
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
      hrecQ := h.hrecQ
      htypR := h.htypR
      hF := h.hF
      hC := h.hC
      hNv := h.hNv
      hO := h.hO
      hint := h.hint
      hdum0 := h.hdum0
      hdd := h.hdd
      hq := h.hq
      hkd := h.hkd
      hmut := h.hmut
      hnq := h.hnq
      hNr := h.hNr
      hadd := h.hadd
      hrnb := h.hrnb
      hphase := h.hphase
      hdeps := hdeps
    }

/-- `NRPremisesMx` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
  hD : FrameM.DeclsOK ⟨decls, view⟩ cfg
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
  hNv : NatEnvM E B
  hO : CasesNatOracleM decls Q
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q)
  hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false
  hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false
  hrnb : ∀ c r, findDecl decls c = some (.recInfo r) →
    KnNotBlock (evalEnvOf view cfg decls) c
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  hchk : slotsB P decls view cfg = true

/-- `travMRStatementFN_of_premisesMx` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSM
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSM p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSL p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    obtain ⟨hint, hdum0, hkd⟩ := slotsB_sound h.hchk
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
      hD := h.hD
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
      hrecQ := h.hrecQ
      htypR := h.htypR
      hF := h.hF
      hC := h.hC
      hNv := h.hNv
      hO := h.hO
      hdd := h.hdd
      hq := h.hq
      hmut := h.hmut
      hnq := h.hnq
      hNr := h.hNr
      hadd := h.hadd
      hrnb := h.hrnb
      hphase := h.hphase
      hint := hint
      hdum0 := hdum0
      hkd := hkd
    }

/-- `NRPremisesNx` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSN {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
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
  hNv : NatEnvM E B
  hO : CasesNatOracleM decls Q
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q)
  hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false
  hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false
  hrnb : ∀ c r, findDecl decls c = some (.recInfo r) →
    KnNotBlock (evalEnvOf view cfg decls) c
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  hchk : slotsB P decls view cfg = true
  hchkD : declsOKB decls view cfg = true

/-- `travMRStatementFN_of_premisesNx` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSN
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSN p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSM p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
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
      hrecQ := h.hrecQ
      htypR := h.htypR
      hF := h.hF
      hC := h.hC
      hNv := h.hNv
      hO := h.hO
      hdd := h.hdd
      hq := h.hq
      hmut := h.hmut
      hnq := h.hnq
      hNr := h.hNr
      hadd := h.hadd
      hrnb := h.hrnb
      hphase := h.hphase
      hchk := h.hchk
      hD := declsOK_of_B h.hchkD
    }

/-- `NRPremisesOx` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSO {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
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
  hNvl : ∀ {lps : List Name} (ηNat : Metalean.Head ζ (.inductive natSig)),
    B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
        Metalean.Level.zero
  hO : CasesNatOracleM decls Q
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q)
  hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false
  hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false
  hrnb : ∀ c r, findDecl decls c = some (.recInfo r) →
    KnNotBlock (evalEnvOf view cfg decls) c
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  hchk : slotsB P decls view cfg = true
  hchkD : declsOKB decls view cfg = true

/-- `travMRStatementFN_of_premisesOx` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSO
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSO p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSN p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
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
      hrecQ := h.hrecQ
      htypR := h.htypR
      hF := h.hF
      hC := h.hC
      hO := h.hO
      hdd := h.hdd
      hq := h.hq
      hmut := h.hmut
      hnq := h.hnq
      hNr := h.hNr
      hadd := h.hadd
      hrnb := h.hrnb
      hphase := h.hphase
      hchk := h.hchk
      hchkD := h.hchkD
      hNv := ⟨hM.natBinds, h.hNvl⟩
    }

/-- `NRPremisesPx` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSP {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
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
  hO : CasesNatOracleM decls Q
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q)
  hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false
  hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false
  hrnb : ∀ c r, findDecl decls c = some (.recInfo r) →
    KnNotBlock (evalEnvOf view cfg decls) c
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  hchk : slotsB P decls view cfg = true
  hchkD : declsOKB decls view cfg = true

/-- `travMRStatementFN_of_premisesPx` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSP
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSP p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSO p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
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
      hrecQ := h.hrecQ
      htypR := h.htypR
      hF := h.hF
      hC := h.hC
      hO := h.hO
      hdd := h.hdd
      hq := h.hq
      hmut := h.hmut
      hnq := h.hnq
      hNr := h.hNr
      hadd := h.hadd
      hrnb := h.hrnb
      hphase := h.hphase
      hchk := h.hchk
      hchkD := h.hchkD
      hNvl := natLev_of_src hM
    }

/-- `NRPremisesQ` with the field `hM` at `MutEnvMRA`. Counterpart: none. -/
structure NRPremisesSQ {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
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
  hO : CasesNatOracleM decls Q
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hchkS : EraseProof.Machine.Iface8.shadowFactsB decls = true
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  hchk : slotsB P decls view cfg = true
  hchkD : declsOKB decls view cfg = true

/-- `travMRStatementFN_of_premisesQ` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesSQ
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesSQ p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSP p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    have hs := h.hchkS
    simp only [EraseProof.Machine.Iface8.shadowFactsB, Bool.and_eq_true] at hs
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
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
      hrecQ := h.hrecQ
      htypR := h.htypR
      hF := h.hF
      hC := h.hC
      hO := h.hO
      hdd := h.hdd
      hq := h.hq
      hmut := h.hmut
      hnq := EraseProof.Machine.Iface8.noQuot_of_B hs.1.1.1
      hNr := EraseProof.Machine.Iface8.natRec_of_B hs.1.1.2
      hadd := EraseProof.Machine.Iface8.natAdd_of_B hs.1.2
      hrnb := EraseProof.Machine.Iface8.recNotBlock_of_B hs.2
      hphase := h.hphase
      hchk := h.hchk
      hchkD := h.hchkD
    }

/-- **The smallest premise bundle at `MutEnvMRA`**: `NRPremisesR` (23 fields: 20
propositions, 3 checks) with the field `hM` at the axiomatized declarations exempt
(`MutEnvMRA`) in place of `MutEnvMR` at `X := ∅`, which is false on every `.machine` closure
(`not_mutEnvMR_ble`, `not_mutEnvMR_ops`; A22, A23); `HMutE` and `hns` are derived as in
`NRPremisesR` (`hMutE_ofA`, `noShadow_of_mutE`). Counterpart: the hypotheses of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
structure NRPremisesS {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q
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
  hO : CasesNatOracleM decls Q
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hchkS : EraseProof.Machine.Iface8.shadowFactsB decls = true
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  hchk : slotsB P decls view cfg = true
  hchkD : declsOKB decls view cfg = true

/-- **`TravMRStatementFN` at a program from `NRPremisesS`** (`travMRStatementFN_of_premisesR`
at one program, with
`hM : MutEnvMRA …`; `HMutE` by `hMutE_ofA`; the chain below is the chain at `MutEnvMRA`,
ending in `erasePureD_travMR_natRZA`). Counterpart: `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesS
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesS p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesSQ p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
    obtain ⟨-, hdeps, -⟩ := collectDepsMachine_spec hF.henv hF.hview hF.hpre hF.he hC hM hcd
    have hbd : BoolDecl (evalEnvOf p.view p.cfg decls) :=
      boolDecl_of_sub hsub (fun n hn => hin n (by simp only [List.mem_cons, List.not_mem_nil] at hn ⊢; tauto))
        hM.boolDecl
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (hin ``Bool (by simp))
    obtain ⟨iv, rfl⟩ := boolInd_of_boolDecl hbd ci hci
    have hirr := irr_of_collect hcd (findDecl_eq_some hci).1
    have hD := declsOK_of_B h.hchkD
    have hG : CoreEnvM p.E p.B p.P decls p.view p.cfg :=
      ⟨hF.henv, hF.hwf, hsub, hdeps, hbn, h.hphase, fun _ _ => hirr, har, hD.idx⟩
    have hsl := slotsB_sound h.hchk
    refine ⟨Q, ?_⟩
    exact {
      hM := h.hM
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
      hrecQ := h.hrecQ
      htypR := h.htypR
      hF := h.hF
      hC := h.hC
      hO := h.hO
      hdd := h.hdd
      hq := h.hq
      hmut := EraseProof.Machine.Iface9.hMutE_ofA hG h.hM hinj hnat hirr (realisedAxV_of_B hrb)
        (hall_of hG (hall_of_src (view := p.view) (cfg := p.cfg) hF.henv hsub hM.tableNS hM.natDecl))
        hsl.1 hsl.2.1
      hchkS := h.hchkS
      hphase := h.hphase
      hchk := h.hchk
      hchkD := h.hchkD
    }

/-- **`TravMRStatementFN` from `NRPremisesS` at every program** (`travMRStatementFNAt_of_premisesS`).
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFN_of_premisesS
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesS p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFN :=
  travMRStatementFN_of_at fun p => travMRStatementFNAt_of_premisesS p (H p)

/-- **Lean to VeIR from `NRPremisesS`** (`lean_veir_correct_DCLEAN_of_travFN` with
`travMRStatementFN_of_premisesS`). Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_of_premisesS
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesS p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN :=
  lean_veir_correct_DCLEAN_of_travFN (travMRStatementFN_of_at fun p => travMRStatementFNAt_of_premisesS p (H p))

end Middle.ComposeK.Iface9
