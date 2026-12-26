import Pipeline.Spec.StatementsL

/-!
# Well-formed λ□ programs without the saturation condition

The fields `sat` and `satL` of `WfLB` ask every realised operation (`natOpOf`) to be applied to its
arity. The eraser leaves under-applied operations in place (`instAddNat := ⟨Nat.add⟩`, `Nat.decEq`
passed to `ite`), so its output does not satisfy them in general. A separate λ□ pass after the
erasure, `Middle.EtaOps.etaOps`, establishes them on the programs that satisfy its side condition
`EtaOKP` (`Middle.EtaOps.etaOps_wfLB`).

* `WfLBN p`: the fields of `WfLB p` other than `sat` and `satL`.
* `WfLB.of_N`: `WfLBN p` with the two saturation fields gives `WfLB p`.

Counterpart: MetaRocq runs its `eta_expand` after erasure (MetaRocq's `EEtaExpand.v`) and states the
well-formedness of the erased program without η-expandedness, which the later pass establishes.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat

namespace Pipeline.Spec

/-- **`WfLB` without the saturation fields** (`sat`, `satL`): the well-formedness of a λ□
program whose realised operations may be under-applied. Counterpart: MetaRocq's `wellformed`
(`E/EWellformed.v`) without MetaRocq's `isEtaExp`. -/
structure WfLBN (p : GlobalDeclarations × LBTerm) : Prop where
  /-- The main term is closed. -/
  closed : closedn 0 p.2 = true
  /-- The stored bodies are closed. -/
  bodies : NaturalModel.LBEvalFuel.BodiesClosed p.1
  /-- The fixpoints of the main term are guarded. -/
  wfix : G0.wfix p.2 = true
  /-- The fixpoints of the stored bodies are guarded. -/
  lenvWfix : G0.LenvWfix p.1
  /-- The realised operations are axioms without body. -/
  axNoBody : G0.N.AxNoBody p.1
  /-- The result types of the realised operations are declared as the realizer needs. -/
  axRes : G0.N.AxResOK p.1
  /-- `Bool` and `Decidable` declared for the realised operations with those results. -/
  rgood : RGoodS p.1
  /-- No binder `limbs`. -/
  noLimbs : noLimbsProg p = true
  /-- Pass B's input condition. -/
  input : LcnfProof.PassB.N.inputCheck p.1 p.2 = true

/-- `WfLB` gives `WfLBN`. -/
theorem WfLB.toN {p : GlobalDeclarations × LBTerm} (h : WfLB p) : WfLBN p :=
  ⟨h.closed, h.bodies, h.wfix, h.lenvWfix, h.axNoBody, h.axRes, h.rgood, h.noLimbs, h.input⟩

/-- `WfLBN` with the saturation fields gives `WfLB`. -/
theorem WfLB.of_N {p : GlobalDeclarations × LBTerm} (h : WfLBN p) (hs : satT p.2 = true)
    (hl : SatL p.1) : WfLB p :=
  ⟨h.closed, h.bodies, h.wfix, h.lenvWfix, hs, hl, h.axNoBody, h.axRes, h.rgood, h.noLimbs,
    h.input⟩

/-- **K1, the erasure, over `erasePureD`, without saturated operations**:
`erasePureD_erasesMR_statementLS` without the premise `OpsSatOK view cfg decls e`, with `WfLBN` in
place of `WfLB` in the conclusion. The saturation fields are established by the pass
`Middle.EtaOps.etaOps` after the erasure. Reference: `erase_correct`, its erasure part
(`MR E/ErasureFunctionProperties.v:172`). -/
def erasePureD_erasesMR_statementLE : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {p : Program}
    {inl : List Kername},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOKC E B view cfg P →
    cfg.nat = .machine → SuccLamOK P e →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      collectDepsMachine view cfg e = .ok decls →
      erasePureD view cfg decls e = .ok (p, inl) →
      ∃ lenv tb, p = .untyped lenv (some tb) ∧
        EraseProof.Machine.ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
        EraseProof.Machine.ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧
        LenvClosed lenv ∧ WfLBN (lenv, tb) ∧
        EraseProof.Machine.MachineLenv E B (evalEnvOf view cfg decls) lenv

/-- **`…LE` gives `…LS`'s conclusion but `WfLB`'s saturation fields** at every program `…LS`
admits (the premise `OpsSatOK` is dropped). -/
theorem erasePureD_erasesMR_statementLE_LS (h : erasePureD_erasesMR_statementLE)
    {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {p : Program}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOKC E B view cfg P) (hnat : cfg.nat = .machine) (hL : SuccLamOK P e)
    {t : Metalean.Expr ζ lps.length 0} (ht : TrM E B lps .nil List.nil e t)
    (hty : ∃ T, E[.nil] ⊢ t : T) (hcd : collectDepsMachine view cfg e = .ok decls)
    (_ : OpsSatOK view cfg decls e) (hep : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      EraseProof.Machine.ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      EraseProof.Machine.ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧
      LenvClosed lenv ∧ WfLBN (lenv, tb) ∧
      EraseProof.Machine.MachineLenv E B (evalEnvOf view cfg decls) lenv :=
  h henv hwf hview hpre hnat hL ht hty hcd hep

/-- `…LS` gives `…LE`'s conclusion at the programs with `OpsSatOK`. -/
theorem erasePureD_erasesMR_statementLS_LE (h : erasePureD_erasesMR_statementLS)
    {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {p : Program}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOKC E B view cfg P) (hnat : cfg.nat = .machine) (hL : SuccLamOK P e)
    {t : Metalean.Expr ζ lps.length 0} (ht : TrM E B lps .nil List.nil e t)
    (hty : ∃ T, E[.nil] ⊢ t : T) (hcd : collectDepsMachine view cfg e = .ok decls)
    (hO : OpsSatOK view cfg decls e) (hep : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      EraseProof.Machine.ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      EraseProof.Machine.ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧
      LenvClosed lenv ∧ WfLBN (lenv, tb) ∧
      EraseProof.Machine.MachineLenv E B (evalEnvOf view cfg decls) lenv := by
  obtain ⟨lenv, tb, hp, her, hd, hlc, hw, hm⟩ := h henv hwf hview hpre hnat hL ht hty hcd hO hep
  exact ⟨lenv, tb, hp, her, hd, hlc, hw.toN, hm⟩

/-- **K1, the front form without saturated operations**: `K1_frontM_statementLS` without
`OpsSatF p`, with `WfLBN` in place of `WfLB`. Reference: `erase_correct`
(`MR E/ErasureFunctionProperties.v:657`). -/
def K1_frontM_statementLE : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → SuccLamOK p.P p.e →
    frontM p = .ok q → WfLBN q ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval q n

end Pipeline.Spec
