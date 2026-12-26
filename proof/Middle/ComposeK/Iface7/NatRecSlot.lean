import Middle.ComposeK.Iface7.NatIndSlot

/-!
# The recursor `Nat.rec` in the closure, from `ProgEnv`, `NatEnvM` and the closure

`hNR_of_src`: the recursor `Nat.rec` of the closure has the block `[Nat]`, its block's types and
constructors are declared, and it stays a constant at machine `Nat`s. The proof uses `natRec_all`,
`natRec_major` (its major inductive is `Nat`, so
`recStaysConstant` holds at `nat := .machine`), `natInd_of` and `ProgEnv.ctors_cidx` (the
constructors), and `DepClosedA` of the closure (`collectDepsMachine_spec`: `Nat` is in the closure
with `Nat.rec`).

Counterpart: none.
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

/-- **The recursor `Nat.rec` of the closure has the block `[Nat]`, the block is declared, and the
recursor stays a constant**, from `ProgEnv`, `NatEnvM`, `SubEnv`, `DepClosedA` and machine `Nat`s.
Counterpart: none. -/
theorem hNR_of_src {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {P decls : List ConstantInfo}
    (hsub : SubEnv decls P) (henv : ProgEnv P ζ E B) (hNv : NatEnvM E B)
    (hdA : DepClosedA decls (axiomatized view cfg)) (hm : cfg.nat = .machine) :
    ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.all = [``Nat] ∧
      ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true := by
  intro rv hrv
  have toP : ∀ {c ci}, findDecl decls c = some ci → findDecl P c = some ci := fun {c ci} h => by
    rw [← Extend.findDecl_agree hsub (by rw [h]; rfl)]; exact h
  have hP := toP hrv
  have hall := natRec_all henv hNv hP
  have hmaj := natRec_major henv hNv hP
  refine ⟨hall, ?_⟩
  have hmemrv := (findDecl_eq_some hrv).1
  have hNatS : (findDecl decls ``Nat).isSome :=
    (hdA _ hmemrv).2.2.2.2 rv rfl ``Nat (by rw [hall]; exact List.mem_singleton_self _)
  obtain ⟨ciN, hciN⟩ := Option.isSome_iff_exists.1 hNatS
  have hciNP := toP hciN
  -- `Nat`'s declaration is an inductive (`ProgEnv`'s block of `NatEnvM`'s head).
  obtain ⟨ηNat, o₀, o₁, hBN, -, -⟩ := hNv.binds
  obtain ⟨lps, Is, Cs, Rs, orders, -, -, hfind, -, hind, -⟩ := CasesWhred.ProgEnv.block henv ηNat
  have hN : ``Nat = (Is 0).name := hind _ 0 hBN
  have hIs := hfind (.inductInfo (Is 0)) (by
    simp only [IndBlock.decls, List.mem_append, List.mem_ofFn]; exact .inr ⟨0, rfl⟩)
  rw [show (ConstantInfo.inductInfo (Is 0)).name = (Is 0).name from rfl, ← hN, hciNP] at hIs
  cases hIs
  obtain ⟨hctors, -, -⟩ := natInd_of henv hNv (Is 0) hciNP
  -- The two constructors are declared in the closure as constructors.
  have hmemN := (findDecl_eq_some hciN).1
  have hcl := (hdA _ hmemN).2.2.1 (Is 0) rfl
  have hctor : ∀ k (hk : k < (Is 0).ctors.length), ∃ cv,
      findDecl decls ((Is 0).ctors[k]) = some (.ctorInfo cv) := by
    intro k hk
    obtain ⟨cv, hcv, -, -⟩ := ProgEnv.ctors_cidx henv hciNP k hk
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (hcl _ (List.getElem_mem hk))
    have := toP hci
    rw [hcv] at this
    cases this
    exact ⟨cv, hci⟩
  have hlen : (Is 0).ctors.length = 2 := by rw [hctors]; rfl
  obtain ⟨cv0, h0⟩ := hctor 0 (by omega)
  obtain ⟨cv1, h1⟩ := hctor 1 (by omega)
  have h0' : findDecl decls ``Nat.zero = some (.ctorInfo cv0) := by
    have e : (Is 0).ctors[0]'(by omega) = ``Nat.zero := by simp [hctors]
    rw [e] at h0; exact h0
  have h1' : findDecl decls ``Nat.succ = some (.ctorInfo cv1) := by
    have e : (Is 0).ctors[1]'(by omega) = ``Nat.succ := by simp [hctors]
    rw [e] at h1; exact h1
  refine ⟨[Is 0], [cv0, cv1], ?_, ?_⟩
  · simp [EvalEnv.recBlock?, hall, EvalEnv.indOf?, evalEnvOf, hciN, hctors, EvalEnv.ctorOf?, h0',
      h1']
  · unfold recStaysConstant
    simp [hm, hmaj]

/-- **The premise bundle without `hax`, `hnx`, `hNEi` and `hNR`**. Counterpart: none. -/
structure NRPremisesJ {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (P decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (e : Lean.Expr) : Prop where
  hM : MutEnvMR E B P decls view cfg (fun _ => False) Q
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
  hmut : ∀ i, (∀ j ≤ i, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) →
    ∀ c st tc ps st' ps', tc.config = cfg → KnI (evalEnvOf view cfg decls) st →
    st.constants[c]? = none →
    (visitMutual (m := PureM) i c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
    KnI (evalEnvOf view cfg decls) st'
  hdeps : EraseProof.Machine.DepClosedA decls (axiomatized view cfg)
  hphase : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci

/-- **`TravMRStatementFN` from `NRPremisesJ`** (`travMRStatementFN_of_premisesI` with `hNR` from
`hNR_of_src` and `DepClosedA` from `collectDepsMachine_spec`). Counterpart: `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFN_of_premisesJ
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesJ p.E p.B p.P decls p.view p.cfg Q p.e) :
    TravMRStatementFN :=
  travMRStatementFN_of_premisesI fun p hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin => by
    obtain ⟨Q, h⟩ := H p hF hnat hext hM hC hS decls hcd hrb hsub hinj hbn har hin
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
      hdeps := h.hdeps
      hphase := h.hphase
      hNR := hNR_of_src hsub hF.henv h.hNv hdA hnat
    }

/-- **Lean to VeIR from `NRPremisesJ`**. Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_of_premisesJ
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesJ p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN :=
  lean_veir_correct_DCLEAN_of_travFN (travMRStatementFN_of_premisesJ H)

/-- **Lean to VeIR over the compiler composed with the η-pass, from `NRPremisesJ`**.
Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_pass_of_premisesJ
    (H : ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
      ∀ (decls : List ConstantInfo), collectDepsMachine p.view p.cfg p.e = .ok decls →
        realisedAxB p.view p.cfg decls = true →
        SubEnv decls p.P → KernameInj decls → BlockNamesInj decls → ArityTypes decls →
        (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
          (findDecl decls n).isSome) →
        ∃ Q, NRPremisesJ p.E p.B p.P decls p.view p.cfg Q p.e) :
    lean_veir_correct_statementDCLEAN_pass :=
  lean_veir_correct_DCLEAN_pass (lean_veir_correct_DCLEAN_of_premisesJ H)

end Middle.ComposeK.Iface7
