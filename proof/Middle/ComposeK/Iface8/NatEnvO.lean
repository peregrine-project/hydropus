import Middle.ComposeK.Iface8.DeclsN

/-!
# The bundle with `NatEnvM`'s bindings from `MachineSrc`

`NatEnvM E B` (the bundles' field `hNv`) is the binding of `Nat`, `Nat.zero`,
`Nat.succ` to the Metalean inductive of `natSig` (`binds`) and the level of that block not zero
(`lev`). `binds` is `MachineSrc.natBinds`. `NRPremisesO`: `NRPremisesN` with `hNv` replaced by its
level part `hNvl`.

`travMRStatementFN_of_premisesO`, `lean_veir_correct_DCLEAN_of_premisesO`,
`lean_veir_correct_DCLEAN_pass_of_premisesO`.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface8

open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 Middle.ComposeK.Iface7 EraseProof.Machine.Iface6
  EraseProof.Machine.Iface4 EraseProof.Machine.Iface5 EraseProof.Machine.Iface3
  EraseProof.Machine.Trav EraseProof.Machine.Trav.M EraseProof.Machine.Iface7
  EraseProof.Machine.Iface8

/-- **The premise bundle with `NatEnvM`'s bindings derived** (`NRPremisesN` with `hNv` replaced
by its level part). Counterpart: none. -/
structure NRPremisesO {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : MutEnvMR E B P decls view cfg (fun _ => False) Q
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
  hmut : ∀ i, (∀ j ≤ i, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) →
    ∀ c st tc ps st' ps', tc.config = cfg → KnI (evalEnvOf view cfg decls) st →
    st.constants[c]? = none →
    (visitMutual (m := PureM) i c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
    KnI (evalEnvOf view cfg decls) st'
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci
  hchk : slotsB P decls view cfg = true
  hchkD : declsOKB decls view cfg = true

/-- **The traversal statement from `NRPremisesO`** (`travMRStatementFN_of_premisesN` with `NatEnvM`
from `MachineSrc.natBinds` and `hNvl`). Counterpart: `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFN_of_premisesO
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesO p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFN :=
  travMRStatementFN_of_premisesN fun p hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H p hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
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
      hphase := h.hphase
      hchk := h.hchk
      hchkD := h.hchkD
      hNv := ⟨hM.natBinds, h.hNvl⟩
    }

/-- **Lean to VeIR from `NRPremisesO`**. Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_of_premisesO
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesO p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN :=
  lean_veir_correct_DCLEAN_of_travFN (travMRStatementFN_of_premisesO H)

/-- **Lean to VeIR over the compiler composed with the η-pass, from `NRPremisesO`**.
Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_pass_of_premisesO
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesO p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN_pass :=
  lean_veir_correct_DCLEAN_pass (lean_veir_correct_DCLEAN_of_premisesO H)

end Middle.ComposeK.Iface8
