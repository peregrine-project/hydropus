import Middle.ComposeK.Iface10.ChainU
import EraseProof.Machine.Iface11.MutualV

/-!
# The premise chain with weaker `Nat.casesOn` and `Nat.succ` premises

A chain of premise bundles `NRPremisesW0` … `NRPremisesW` for the erasure of the front, with the
theorems `travMRStatementFNAt_of_premisesW0` … `travMRStatementFNAt_of_premisesW`,
`travMRStatementFN_of_premisesW` and `lean_veir_correct_DCLEAN_of_premisesW`. The premises on the
fragment `Q` are:

| Field | Premise |
|---|---|
| `hsucc` | the literal `1` is in `Q` (at most one argument of `Nat.succ` follows from typing, `succ_args_le_one`) |
| `hC` | `FragCasesNV cfg Q`: the successor alternative is a λ or a free variable |
| `hO` | `CasesNatOracleMW E B cfg decls Q`: stated at the locals of a well-formed context |
| `hQfvapp` | `Iface14.FvCl Q`: closure under application to a variable, with `Nat.rec` alone exempted |

The bundle `NRPremisesU` implies `NRPremisesW` (`NRPremisesU.toW`).

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`); `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface11

open Middle.ComposeK.Iface9 (TravMRStatementFNAt)

open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 Middle.ComposeK.Iface7 Middle.ComposeK.Iface8
  EraseProof.Machine.Iface6 EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface3 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  EraseProof.Machine.Iface7 EraseProof.Machine.Iface8

/-- The first premise bundle of the chain (`HSuccV`, `FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesW0 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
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
  hsucc : EraseProof.Machine.Iface11.HSuccV E B Q
  hcl : ClosedDecls decls
  hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec
  hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNE : NatCasesEnvM decls
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesW0
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        ∃ Q, NRPremisesW0 p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p := by
  intro hF hnat hext hM hC hS decls pr inl hcd hrb hep
  obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb
  obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres⟩ := EraseProof.Machine.Iface11.erasePureD_travMR_natRZV h.hG h.hM h.hD h.hnx h.hQm h.hQl h.hQv h.hQb h.hQp h.hsplit h.hQfv h.hQapp h.hQfvapp h.hhead h.hz0 h.hs1 h.hsucc (hnatC_of h.hG h.hNE) h.hcl h.hnb h.hNR h.hrecQ h.htypR h.hF h.hC h.hNE h.hNv h.hO h.hirr (realisedAxV_of_B hrb) h.hall h.hint h.hdum0 h.hinj h.hax hnat hext h.hbd h.hnpB h.hdd h.hq hF.he hF.hty h.hkd hep (h.hns pr inl hep)
  exact ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres,
    EraseProof.Machine.Iface7.noLimbsProg_of_core h.hG hnat h.hirr hep⟩

/-- `travMRStatementFN_of_premisesC` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesW0C
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesW0 p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesW0 p fun hF hnat hext hM hC hS decls hcd hrb => by
    obtain ⟨hsub, -, -, -, -, hinj, hbn, har, hin⟩ :=
      collectDepsMachine_spec hF.henv hF.hview hF.hpre hF.he hC hM hcd
    exact H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWC {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.all = [``Nat] ∧
      ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNE : NatCasesEnvM decls
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWC
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWC p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesW0C p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      hsucc := EraseProof.Machine.Iface11.hsuccV_of hG h.hNv h.hsucc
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWD {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.all = [``Nat] ∧
      ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNE : NatCasesEnvM decls
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWD
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWD p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWC p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWE {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.all = [``Nat] ∧
      ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNEi : ∀ iv, findDecl decls ``Nat = some (.inductInfo iv) →
    iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWE
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWE p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWD p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWF {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.all = [``Nat] ∧
      ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNEi : ∀ iv, findDecl decls ``Nat = some (.inductInfo iv) →
    iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWF
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWF p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWE p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWG {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.all = [``Nat] ∧
      ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNEi : ∀ iv, findDecl decls ``Nat = some (.inductInfo iv) →
    iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWG
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWG p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWF p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWH {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.all = [``Nat] ∧
      ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNEi : ∀ iv, findDecl decls ``Nat = some (.inductInfo iv) →
    iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWH
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWH p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWG p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWI {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.all = [``Nat] ∧
      ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWI
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWI p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWH p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWJ {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWJ
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWJ p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWI p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWK {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWK
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWK p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWJ p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWL {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWL
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWL p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWK p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWM
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWM p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWL p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWN {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWN
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWN p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWM p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWO {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNvl : ∀ {lps : List Name} (ηNat : Metalean.Head ζ (.inductive natSig)),
    B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
        Metalean.Level.zero
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWO
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWO p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWN p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWP {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesWP
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWP p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWO p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- The premise bundle (`FragCasesNV`, `CasesNatOracleMW`, `hM` at `MutEnvMRA`). Counterpart: none. -/
structure NRPremisesWQ {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hchkS : EraseProof.Machine.Iface8.shadowFactsB decls = true
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  hchk : slotsB P decls view cfg = true
  hchkD : declsOKB decls view cfg = true

/-- `travMRStatementFN_of_premisesQ` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesWQ
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesWQ p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWP p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- **The last premise bundle of the chain**, with `FragCasesNV`, `CasesNatOracleMW` and the field
`hM` at `MutEnvMRA`, which exempts the axiomatized declarations. Counterpart: the hypotheses of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
structure NRPremisesW {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvCl Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface10.HRecQR view cfg decls Q
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hO : EraseProof.Machine.Iface4.CasesNatOracleMW E B cfg decls Q
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hchkS : EraseProof.Machine.Iface8.shadowFactsB decls = true
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  hchk : slotsB P decls view cfg = true
  hchkD : declsOKB decls view cfg = true

/-- **The front statement at a program from `NRPremisesW`**, with `hM : MutEnvMRA …`; the premise
`HMutE` follows by `hMutE_ofA`. Counterpart: `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesW
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesW p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesWQ p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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

/-- **The front statement from `NRPremisesW` at every program** (`travMRStatementFNAt_of_premisesW`).
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFN_of_premisesW
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesW p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFN :=
  Middle.ComposeK.Iface9.travMRStatementFN_of_at fun p => travMRStatementFNAt_of_premisesW p (H p)

/-- **Lean to VeIR from `NRPremisesW`** (the end-to-end statement from the open step, with
`travMRStatementFNAt_of_premisesW` at every program). Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_of_premisesW
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesW p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN :=
  lean_veir_correct_DCLEAN_of_travFN (Middle.ComposeK.Iface9.travMRStatementFN_of_at fun p => travMRStatementFNAt_of_premisesW p (H p))

/-- The bundle `NRPremisesU` implies `NRPremisesW`: the premises on `casesOn` are weakened, and
the one-argument conjunct of `hsucc` is dropped. Counterpart: none. -/
theorem NRPremisesU.toW {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    {e : Lean.Expr} (h : Middle.ComposeK.Iface10.NRPremisesU E B P decls view cfg Q e) :
    NRPremisesW E B P decls view cfg Q e :=
  { h with
    hQfvapp := EraseProof.Machine.Iface14.FvCl.of h.hF h.hQfvapp
    hsucc := fun e us hq hfn => (h.hsucc e us hq hfn).2
    hC := h.hC.toV
    hO := h.hO.toW }

end Middle.ComposeK.Iface11
