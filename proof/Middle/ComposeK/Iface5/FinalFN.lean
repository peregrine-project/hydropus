import Middle.ComposeK.Iface5.Assemble5
import Middle.InstSpec.Redirect
import EraseProof.Machine.Trav.M.NoLimbsT
import EraseProof.Machine.Iface3.SatSubst
import EraseProof.Machine.Iface4.FiveWitness

/-!
# `WfLBN` of the eraser's output without literal bounds

`WfLBN` has a field that excludes λs named `limbs`. The relation `ErasesMR` does not give it: its rule
`litVal` admits `enc k`, a λ named `limbs` when `k` is above `smallMax`. The eraser itself never emits
such a λ (`binderNameOf` avoids the name, and a literal above `machineMaxLiteral` becomes its limb
split). So `noLimbsProg` of the output is a hypothesis here, to be proved of the traversal, and no bound
on the literals is needed.

* `wfLBN_of_entriesMR_noLimbs`: the nine `WfLBN` fields from the traversal's conjuncts,
  `RealisedAxV` and `noLimbsProg`;
* `realisedAxB`: the check of `RealisedAxV`; `SatSideFR p`: it holds on the closure of the program `p`,
  with the check `satSideFRB`.

Counterpart: CertiRocq's `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.EtaOps (OpsDeclP)
open Middle.ComposeK (compileK4E)
open LcnfProof.PassB.N (inputCheck)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface5

open EraseProof.Machine.Iface4

/-- The check of `RealisedAxV`: every collected realised operation with a value is axiomatized. -/
def realisedAxB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decls.all (fun ci => !(LcnfProof.PassB.N.natOpOf (toKername ci.name)).isSome ||
    !(ci.value? (allowOpaque := true)).isSome || axiomatized view cfg ci)

theorem realisedAxV_of_B {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (h : realisedAxB view cfg decls = true) : RealisedAxV view cfg decls := by
  intro ci hci hn hv
  have := List.all_eq_true.mp h ci hci
  rw [hn, hv] at this
  simpa using this

/-- **The open step with `noLimbs` of the output, at the end-to-end premises with `RealisedAxV`**.
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`) with `erases_deps` of the erased
environment (`MR E/ErasureFunction.v:1602`). -/
def TravMRStatementFN : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → SuccLamOK p.P p.e →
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

/-- **`WfLBN` from the traversal's conjuncts, `RealisedAxV` and `noLimbsProg`** (no literal
bound). Counterpart: none; `WfLBN` corresponds to MetaRocq's `wellformed` (`MR E/EWellformed.v`)
without MetaRocq's `isEtaExp`. -/
theorem wfLBN_of_entriesMR_noLimbs {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {lps : List Name} {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {e : Lean.Expr} {tb : LBTerm} {t : Metalean.Expr ζ lps.length 0}
    {lenv : GlobalDeclarations} (hax : RealisedAxV view cfg decls)
    (he : TrM E B lps .nil List.nil e t)
    (h : EraseProof.Machine.ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb)
    (hcl : LenvClosed lenv) (hen : EntriesMR E B (evalEnvOf view cfg decls) lenv)
    (hres : LcnfProof.LBEnv.G0.N.AxResOK lenv) (hrg : Middle.LBoxNat.RGoodS lenv)
    (hnl : Middle.LBoxNat.noLimbsProg (lenv, tb) = true) :
    WfLBN (lenv, tb) := by
  have hclo : closedn 0 tb = true := by simpa using ErasesM.closed he h.toM
  have hin : inputCheck lenv tb = true := by
    rw [EraseProof.Machine.Trav.M.inputCheckN_eq]
    exact LcnfProof.PassB5.inputCheck_of_closed hclo (fun kn cb b h1 h2 => (hcl kn cb b h1 h2).1)
  exact ⟨hclo, fun kn cb b h1 h2 => (hcl kn cb b h1 h2).1,
    EraseProof.Machine.Trav.M.ErasesM.wfix0 h.toM, lenvWfix_of_entriesMR hen,
    axNoBody_of_entriesMRV hax hen, hres, hrg, hnl, hin⟩

/-- `RealisedAxV` on the closure that `collectDepsMachine` computes for a program. -/
def SatSideFR (p : FrontProg) : Prop :=
  ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls → realisedAxB p.view p.cfg decls = true

/-- The check of `SatSideFR`. -/
def satSideFRB (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Bool :=
  match collectDepsMachine view cfg e with
  | .ok decls => realisedAxB view cfg decls
  | .error _ => false

theorem satSideFR_of_B {p : FrontProg} (h : satSideFRB p.view p.cfg p.e = true) : SatSideFR p := by
  intro decls hcd
  unfold satSideFRB at h
  rw [hcd] at h
  exact h

/-- **The goal statement without literal bounds**: `lean_veir_correct_statementDCLEA` with
`SatSideFR p` (`RealisedAxV` on the closure) in place of `SatSideFV p`. -/
def lean_veir_correct_statementDCLEAN : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → SuccLamOK p.P p.e →
    SatSideFR p → ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n

/-- **Lean to VeIR without literal bounds, from `TravMRStatementFN`**. Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_of_travFN (H : TravMRStatementFN) :
    lean_veir_correct_statementDCLEAN := by
  intro p hF hnat hext hM hC hS hL hSS n₀ l ds q hc hq hl hpo n hv rt
  refine veirNum_of_front (fun L hL' => ?_) hc hq hl hpo hv rt
  obtain ⟨⟨hw, hod⟩, hev⟩ := k1_front_of (Q := fun q => WfLBN q ∧ OpsDeclP q) hF hM hC hS
    (fun decls pr inl hcd hep => by
      obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres, hnl⟩ :=
        H p hF hnat hext hM hC hS hL decls pr inl hcd (hSS decls hcd) hep
      have hw := wfLBN_of_entriesMR_noLimbs (realisedAxV_of_B (hSS decls hcd)) hF.he her hcl
        hen hres hml.rgood hnl
      exact ⟨lenv, tb, rfl, her, hdeps, hcl,
        ⟨hw, opsDeclP_of_entriesMR hw.axNoBody hdeps hen⟩, hml⟩) hL'
  exact ⟨hw, hod, hev n⟩

/-! ## Witnesses at the four programs -/

/-- **The premises of `lean_veir_correct_statementDCLEAN` at one program**. -/
def PremisesDCLEAN (p : FrontProg) : Prop :=
  PremisesDCLED p ∧ p.cfg.extern = .preferAxiom ∧ SatSideFR p

/-- `RealisedAxV`'s check at `2 ^ 62 + 1` over the program (kernel). -/
theorem big_satSideFRB : satSideFRB allS.view cfgK eBig = true := by decide +kernel

/-- **The premises at `2 ^ 62 + 1`**: with `SatSideFR` in place of `SatSideFV`, every premise of
the end-to-end statement holds there. -/
theorem big_premisesDCLEAN : ∃ p : FrontProg, p.e = eBig ∧ PremisesDCLEAN p := by
  obtain ⟨p, hP, hv, hc, he, hF, hnat, hS, hH⟩ := k1PreP_allLit (2 ^ 62 + 1)
  refine ⟨p, he, ⟨hF, hnat, hS, hH, hP ▸ casesShapeOK_of_B allShapeB, ?_⟩, by rw [hc]; rfl, ?_⟩
  · rw [hP, he]; exact succLamOK_of_B Middle.ComposeK.bigSuccLamB
  · exact satSideFR_of_B (by rw [hv, hc, he]; exact big_satSideFRB)

/-- **Lean to VeIR at `2 ^ 62 + 1` from `TravMRStatementFN`.** -/
theorem big_veir_of_travFN (H : TravMRStatementFN) : ∃ p : FrontProg, p.e = eBig ∧
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n :=
  let ⟨p, he, ⟨⟨hF, hnat, hS, hH, hC, hL⟩, hext, hSS⟩⟩ := big_premisesDCLEAN
  ⟨p, he, lean_veir_correct_DCLEAN_of_travFN H p hF hnat hext hS hH hC hL hSS⟩

/-- A λ□ environment without bodies has no `limbs` binder in its bodies. -/
theorem envNoLimbsB_of_noBodies {lenv : GlobalDeclarations}
    (h : EraseProof.Machine.Iface2.noBodiesB lenv = true) : Middle.LBoxNat.envNoLimbsB lenv = true := by
  unfold Middle.LBoxNat.envNoLimbsB
  rw [List.all_eq_true]
  intro d hd
  have := List.all_eq_true.mp h d hd
  split
  · rename_i b hb
    rw [hb] at this
    simp at this
  · rfl

section
open LcnfProof.PassB.N EraseProof.Machine.Iface2

/-- **The conclusion of `TravMRStatementFN` at the literal `5`** (`five_travMR_instance`
with `noLimbsProg` of the output): the open step's conjuncts hold together at a program that
satisfies its premises (`five_premisesDCLEAN`). -/
theorem five_travMRFN_conclusion :
    ∃ (p : FrontProg) (decls : List ConstantInfo) (lenv : GlobalDeclarations) (tb : LBTerm),
      K1Pre p ∧ p.e = eFive ∧ collectDepsMachine p.view p.cfg p.e = .ok decls ∧
      frontM p = .ok (lenv, tb) ∧
      ErasesMR p.E p.B p.lps (evalEnvOf p.view p.cfg decls) .nil List.nil p.e tb ∧
      ErasesDepsMR p.E p.B (evalEnvOf p.view p.cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv p.E p.B (evalEnvOf p.view p.cfg decls) lenv ∧
      EntriesMR p.E p.B (evalEnvOf p.view p.cfg decls) lenv ∧
      LcnfProof.LBEnv.G0.N.AxResOK lenv ∧ Middle.LBoxNat.noLimbsProg (lenv, tb) = true := by
  obtain ⟨p, hP, hv, hc, he, hpre⟩ := k1PreP_allLit 5
  obtain ⟨decls, lenv, tb, hcd, hrun, hchk⟩ := runLenv_of_B fiveLenvB
  obtain ⟨decls', lenv', tb', hcd2, hrun2, hax, hbi⟩ := runRes_of_B fiveResB
  obtain ⟨decls'', lenv'', tb'', hcd3, hrun3, hnb, hp5, -⟩ := runInst_of_B fiveInstB
  rw [hcd] at hcd2 hcd3
  cases hcd2
  cases hcd3
  rw [hrun] at hrun2 hrun3
  cases hrun2
  cases hrun3
  obtain ⟨q, hq, hwf⟩ := wfRun_of_B fiveWfRunB
  rw [hrun] at hq
  cases hq
  have hcd' : collectDepsMachine p.view p.cfg p.e = .ok decls := by
    rw [hv, hc, he]; exact hcd
  have hpre' := hpre
  obtain ⟨hH, -, hS, hC⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, -, hS'⟩ :=
    collectMSpec'_of hH.henv hH.hview hH.hpre hH.he hC hS hcd'
  have hEB := erasesInd_bool_of_B (σ := evalEnvOf p.view p.cfg decls) rfl hbi hS'.boolNP
  have htb := prim5_of_B hp5
  subst htb
  refine ⟨p, decls, lenv, primN 5, hpre', he, hcd', by rw [NV.frontM_eq, hv, hc, he]; exact hrun,
    by rw [he]; exact .litSmall (by decide), .prim, lenvClosed_of_noBodies hnb,
    machineLenv_of_check hchk (resDeps_of_B hax hS'.boolDecl hEB), entriesMR_of_noBodies hnb,
    hwf.axRes, ?_⟩
  show Middle.LBoxNat.noLimbs (primN 5) && Middle.LBoxNat.envNoLimbsB lenv = true
  rw [envNoLimbsB_of_noBodies hnb]
  simp [primN, Middle.LBoxNat.noLimbs]

end

end Middle.ComposeK.Iface5
