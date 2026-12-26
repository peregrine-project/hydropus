import Middle.ComposeK.Iface11.ChainW
import EraseProof.Machine.Iface12.HookT

/-!
# The premise bundle with `RecSimpleT1` and `RecMutSI` recursor heads

`NRPremisesTI` collects what the front statement `TravMRStatementFNAt` asks of one program beyond
`FrontHyp`: closure conditions of the fragment `Q`, the condition `HRecQTI` on recursor heads
(`Iface12/TravT.lean`: recursor heads in `RecSimple`, `RecSimpleT1` and
`RecMutSI`, mutual blocks with or without indices), the hook `htm : HookT view cfg E B decls` (the
core's route-5 hook, the minors' arguments typed, asked at the recursors of the closure outside
`RecSimple`; not computed by the eraser, so a premise of the program; `HookT.lean`), and four
checks on the closure. `travMRStatementFNAt_of_premisesTI` derives the other hypotheses of
`erasePureD_travMR_natRZH` and applies it.

The field `hQfvapp` (`FvClC`) is the closure condition of `Q` on applications to free variables; the
field `hO` (`Iface15.CasesOnOK`) is the condition on `Nat.casesOn`.

Counterpart: MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`); CertiRocq's
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface12

open Middle.ComposeK.Iface9 (TravMRStatementFNAt)

open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 Middle.ComposeK.Iface7 Middle.ComposeK.Iface8
  EraseProof.Machine.Iface6 EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface3 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  EraseProof.Machine.Iface7 EraseProof.Machine.Iface8 Middle.ComposeK.Iface11 Middle.ComposeK.Iface10

/-- `NRPremisesW0` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTI0 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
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
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNE : NatCasesEnvM decls
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTI0
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        ∃ Q, NRPremisesTI0 p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p := by
  intro hF hnat hext hM hC hS decls pr inl hcd hrb hep
  obtain ⟨Q, h⟩ := H hF hnat hext hM hC hS decls hcd hrb
  obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres⟩ := EraseProof.Machine.Iface12.erasePureD_travMR_natRZH h.hG h.hM h.hD h.hnx h.hQm h.hQl h.hQv h.hQb h.hQp h.hsplit h.hQfv h.hQapp h.hQfvapp h.hhead h.hz0 h.hs1 h.hsucc (hnatC_of h.hG h.hNE) h.hcl h.hnb h.hNR h.hrecQ h.htm h.htypR h.hF h.hC h.hNE h.hNv h.hO h.hirr (realisedAxV_of_B hrb) h.hall h.hint h.hdum0 h.hinj h.hax hnat hext h.hbd h.hnpB h.hdd h.hq hF.he hF.hty h.hkd hep (h.hns pr inl hep)
  exact ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres,
    EraseProof.Machine.Iface7.noLimbsProg_of_core h.hG hnat h.hirr hep⟩

/-- `travMRStatementFN_of_premisesC` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesTI0C
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTI0 p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTI0 p fun hF hnat hext hM hC hS decls hcd hrb => by
    obtain ⟨hsub, -, -, -, -, hinj, hbn, har, hin⟩ :=
      collectDepsMachine_spec hF.henv hF.hview hF.hpre hF.he hC hM hcd
    exact H hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin

/-- `NRPremisesWC` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIC {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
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
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNE : NatCasesEnvM decls
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIC
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIC p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTI0C p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWD` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTID {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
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
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNE : NatCasesEnvM decls
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTID
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTID p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIC p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWE` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIE {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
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
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNEi : ∀ iv, findDecl decls ``Nat = some (.inductInfo iv) →
    iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIE
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIE p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTID p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWF` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIF {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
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
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNEi : ∀ iv, findDecl decls ``Nat = some (.inductInfo iv) →
    iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIF
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIF p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIE p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWG` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIG {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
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
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNEi : ∀ iv, findDecl decls ``Nat = some (.inductInfo iv) →
    iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIG
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIG p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIF p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWH` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIH {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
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
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNEi : ∀ iv, findDecl decls ``Nat = some (.inductInfo iv) →
    iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIH
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIH p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIG p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWI` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTII {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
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
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTII
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTII p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIH p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWJ` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIJ {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIJ
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIJ p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTII p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWK` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIK {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIK
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIK p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIJ p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWL` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIL {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIL
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIL p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIK p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWM` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIM
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIM p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIL p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWN` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIN {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNv : NatEnvM E B
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIN
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIN p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIM p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWO` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIO {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hNvl : ∀ {lps : List Name} (ηNat : Metalean.Head ζ (.inductive natSig)),
    B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
        Metalean.Level.zero
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIO
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIO p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIN p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWP` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIP {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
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
theorem travMRStatementFNAt_of_premisesTIP
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIP p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIO p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- `NRPremisesWQ` with `hrecQ` at `HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm` (`HookT`, a premise of the program). Counterpart: none. -/
structure NRPremisesTIQ {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hmut : EraseProof.Machine.Iface8.HMutE decls view cfg
  hchkS : EraseProof.Machine.Iface8.shadowFactsB decls = true
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  hchk : slotsB P decls view cfg = true
  hchkD : declsOKB decls view cfg = true

/-- `travMRStatementFN_of_premisesQ` at one program, at the bundles with `hM : MutEnvMRA …`.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesTIQ
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTIQ p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIP p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- **The premise bundle with the wider recursor heads**: the premises on one program, with `hrecQ` at
`HRecQTI` (recursor heads in `RecSimpleT1` and `RecMutSI` admitted) and the route-5 hook `htm`
(`HookT`, a premise of the program). Counterpart: the hypotheses of
MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
structure NRPremisesTI {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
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
  hQfvapp : EraseProof.Machine.Iface14.FvClC Q
  hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true
  hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))
  hrecQ : EraseProof.Machine.Iface12.HRecQTI view cfg decls Q
  htm : EraseProof.Machine.Iface12.HookT view cfg E B decls
  htypR : EraseProof.Machine.Iface10.HTypRN E B decls Q
  hF : FragLAM Q
  hC : EraseProof.Machine.Iface11.FragCasesNV cfg Q
  hO : EraseProof.Machine.Iface15.CasesOnOK E B cfg decls Q
  hdd : EraseProof.Machine.Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls)
  hq : Q e
  hchkS : EraseProof.Machine.Iface8.shadowFactsB decls = true
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  hchk : slotsB P decls view cfg = true
  hchkD : declsOKB decls view cfg = true

/-- **The front statement at a program from `NRPremisesTI`**: the other hypotheses of
`erasePureD_travMR_natRZH` follow from `FrontHyp`, the source conditions and the checks of the
bundle. Counterpart: MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_premisesTI
    (p : FrontProg)
    (H : FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTI p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesTIQ p fun hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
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
      htm := h.htm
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

/-- **`TravMRStatementFN` from `NRPremisesTI` at every program** (`travMRStatementFNAt_of_premisesTI`).
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFN_of_premisesTI
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTI p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFN :=
  Middle.ComposeK.Iface9.travMRStatementFN_of_at fun p => travMRStatementFNAt_of_premisesTI p (H p)

/-- **Lean to VeIR from `NRPremisesTI`** (`lean_veir_correct_DCLEAN_of_travFN` with
`travMRStatementFN_of_premisesTI`). Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_of_premisesTI
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesTI p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN :=
  lean_veir_correct_DCLEAN_of_travFN (Middle.ComposeK.Iface9.travMRStatementFN_of_at fun p => travMRStatementFNAt_of_premisesTI p (H p))

/-- The bundle with the route-5 hook gives the new one (`hRecQTI_of_hRecQR`). Counterpart:
none. -/
theorem NRPremisesW.toTI {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    {e : Lean.Expr} (h : Middle.ComposeK.Iface11.NRPremisesW E B P decls view cfg Q e)
    (htm : EraseProof.Machine.Iface12.HookT view cfg E B decls) :
    NRPremisesTI E B P decls view cfg Q e :=
  { h with
    hrecQ := EraseProof.Machine.Iface12.hRecQTI_of_hRecQR h.hrecQ
    htm := htm
    hQfvapp := h.hQfvapp.toC
    hO := .of_W h.hQfvapp h.hO }

end Middle.ComposeK.Iface12
