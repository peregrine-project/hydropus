import Middle.ComposeK.PipelineD
import EraseProof.Machine.Iota.RestCases
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iface3.RestrictMA

/-!
# `EtaTotal` of the environment restricted to the collected declarations

The simulation of the front (`Pipeline.Spec.erases_correct_MR`) says that λ□ evaluates the erasure of a
term to an erasure of its value. One of its hypotheses is `EtaTotal` of the evaluation environment. The
front erases over the closure `decls` of a program `P`, so the hypothesis is needed for the environment
of `decls`, not of `P`.

`etaTotal_restrict` proves it from `ProgEnv` and `CasesShapeOK` of `P`, for `decls` contained in `P` and
closed under dependencies (`DepClosedA`).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK

/-! ## `EtaTotal` of the restricted environment -/

/-- **`EtaTotal` of the environment restricted to the collected declarations**, from `ProgEnv`
of the program and `CasesShapeOK` of the program's declarations: the constructors, recursors and
quotient heads by `ProgEnv` (`etaTotal_of_progEnv`), the recognized `casesOn` definitions by
`CasesShapeOK` (recognized alike in the dependency-closed restriction, `casesOn?_agreeA`).
Reference: none. -/
theorem etaTotal_restrict {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (henv : ProgEnv P ζ E B) (hsub : SubEnv decls P)
    (hcl : DepClosedA decls (valueUnread view cfg)) (hC : CasesShapeOK P) :
    EtaTotal (evalEnvOf view cfg decls) := by
  refine etaTotal_of_progEnv henv hsub ?_
  intro c ci iv hci hiv _ _ _
  have hP : findDecl P c = some ci := EraseProof.Extend.findDecl_sub hsub hci
  have hiv' : (casesEnvOf P).casesOn? c = some iv := by
    have h := ExtA.casesOn?_agreeA (rp := fun _ => none) hsub hcl (c := c) (by simp [evalEnvOf] at hci; simp [hci])
      (fun _ => false) (fun _ => false)
    unfold casesEnvOf
    rw [← h]
    exact hiv
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hC c ci iv hP hiv')
  exact le_piCount_of_peel _ _ _ hb

/-! ## The bridge between the two source semantics -/

/-- **A source evaluation to a literal under `SrcEvalM` is one under `SrcEvalMA`** (open), at a
typed term of a program environment, in an environment with `EtaTotal` and the source part of the
machine hypotheses (`MachineSrc`). Reference: none (see the module docstring). -/
def srcEvalM_MA_lit_statement : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    {σ : EvalEnv} {lps : List Name} {e : Lean.Expr} {n : Nat},
    ProgEnv P ζ E B → Metalean.EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
    BlockNamesInj σ.decls → ArityTypes σ.decls → EtaTotal σ → MachineSrc E B lps σ →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      SrcEvalM σ (SrcConv E B lps) e (.lit (.natVal n)) →
      SrcEvalMA σ (SrcConv E B lps) e (.lit (.natVal n))

/-- `SrcEvalM` evaluates a literal only to itself. -/
theorem srcEvalM_lit_eq {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {k : Nat} {v : Lean.Expr}
    (h : SrcEvalM σ C (.lit (.natVal k)) v) : v = .lit (.natVal k) := by
  generalize he : Lean.Expr.lit (.natVal k) = e at h
  induction h with
  | lit => cases he; rfl
  | atom _ => subst he; rfl
  | _ =>
    first
    | cases he
    | (have h2 := congrArg Lean.Expr.getAppFn he
       simp [Pipeline.Spec.getAppFn_mkAppN_const', Lean.Expr.getAppFn] at h2)

/-- The bridge holds at a literal term (both relations evaluate a literal only to itself). -/
theorem srcEvalM_MA_lit_at_lit {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {k n : Nat}
    (h : SrcEvalM σ C (.lit (.natVal k)) (.lit (.natVal n))) :
    SrcEvalMA σ C (.lit (.natVal k)) (.lit (.natVal n)) := by
  rw [srcEvalM_lit_eq h]
  exact .lit

/-! ## K1's front statement -/

/-- **K1's front statement over `LeanMNP` (`SrcEvalM`), from the erasure statement and the
bridge** (the form of the pinned statement of the older form): the simulation
`erases_correct_MR` (proved), `EtaTotal` (`etaTotal_restrict`), `MachineEnv` (`MachineEnv.of`),
the literal case `MachineMR.erasesM_case_lit`. Counterpart: `erase_correct`
(`MR E/ErasureFunctionProperties.v:657`); CertiRocq `correct_erase`
(`Compiler/pipeline_correctness.v`). -/
theorem K1_frontM_of_bridge (hE : erasePureD_erasesMR_statement)
    (hB : srcEvalM_MA_lit_statement) : K1_frontM_statementP := by
  intro p q hp hnat hS hH hC hq
  unfold frontM at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · cases hq
    obtain ⟨lenv', tb', hpq, her, hdeps, hlc, hwf, hL⟩ :=
      hE hp.henv hp.hwf hp.hview ⟨hp.hpre, hC⟩ hnat hp.he hp.hty hcd hep
    cases hpq
    obtain ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, hS'⟩ :=
      collectMSpec'_of hp.henv hp.hview hp.hpre hp.he hH hS hcd
    refine ⟨hwf, fun n ⟨v, hev, hnum⟩ => ?_⟩
    obtain ⟨hev', -⟩ := SrcEvalM.restrictA hsub hcl hpcl hscl
      (fun _ _ h => SimInd.ctor_listed hp.henv h) (res_in hsub
        (collectDepsMachine_spec hp.henv hp.hview hp.hpre hp.he hH hS hcd).2.2.2.2.2.2.2.2
        hS.boolDecl) hc hev
    have H := MachineEnv.of hS' hL
    have hET := etaTotal_restrict hp.henv hsub hcl hC
    have hnum' : v = .lit (.natVal n) := hnum
    subst hnum'
    have hevA := hB hp.henv hp.hwf hsub hinj hbinj harity hET hS' hp.he hp.hty hev'
    obtain ⟨vb, hvb, hevb⟩ :=
      erases_correct_MR hp.henv hp.hwf hsub hinj hbinj harity hlc hS'.boolDecl H hET hp.he hp.hty
        her hdeps hevA
    have hvv := Middle.LBoxNat.evalS_idem H.rgood hevb
    have henc := EraseProof.MachineMR.erasesM_case_lit H.table H.natNE H.add H.shl n vb hvb
    have := AsmNat.LBEvalD.deterministic henc.toD hvv.toD
    rw [← this] at hevb
    exact hevb
  · cases hq

/-- `SrcEvalMA` evaluates a literal only to itself. -/
theorem srcEvalMA_lit_eq {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {k : Nat} {v : Lean.Expr}
    (h : SrcEvalMA σ C (.lit (.natVal k)) v) : v = .lit (.natVal k) := by
  generalize he : Lean.Expr.lit (.natVal k) = e at h
  induction h with
  | lit => cases he; rfl
  | atom _ => subst he; rfl
  | _ =>
    first
    | cases he
    | (have h2 := congrArg Lean.Expr.getAppFn he
       simp [Pipeline.Spec.getAppFn_mkAppN_const', Lean.Expr.getAppFn] at h2)

/-- **K1, the pinned front statement, from the erasure statement**: the pinned
source language `LeanMN` evaluates by `SrcEvalMA`, the semantics of the simulation
`erases_correct_MR` (proved); the evaluation is restricted to the collected declarations
(`SrcEvalMA.restrictA`), `EtaTotal` by `etaTotal_restrict`, `MachineEnv` by `MachineEnv.of`, the
literal case by `MachineMR.erasesM_case_lit`. Counterpart: `erase_correct`
(`MR E/ErasureFunctionProperties.v:657`); CertiRocq `correct_erase`
(`Compiler/pipeline_correctness.v`). -/
theorem K1_frontM_of (hE : erasePureD_erasesMR_statement) : K1_frontM_statement := by
  intro p q hp hnat hS hH hC hq
  unfold frontM at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · cases hq
    obtain ⟨lenv', tb', hpq, her, hdeps, hlc, hwf, hL⟩ :=
      hE hp.henv hp.hwf hp.hview ⟨hp.hpre, hC⟩ hnat hp.he hp.hty hcd hep
    cases hpq
    obtain ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, hS'⟩ :=
      collectMSpec'_of hp.henv hp.hview hp.hpre hp.he hH hS hcd
    refine ⟨hwf, fun n ⟨v, hev, hnum⟩ => ?_⟩
    obtain ⟨hev', -⟩ := SrcEvalMA.restrictA hsub hcl hpcl hscl
      (fun _ _ h => SimInd.ctor_listed hp.henv h) (res_in hsub
        (collectDepsMachine_spec hp.henv hp.hview hp.hpre hp.he hH hS hcd).2.2.2.2.2.2.2.2
        hS.boolDecl) hc hev
    have H := MachineEnv.of hS' hL
    have hET := etaTotal_restrict hp.henv hsub hcl hC
    have hnum' : v = .lit (.natVal n) := hnum
    subst hnum'
    obtain ⟨vb, hvb, hevb⟩ :=
      erases_correct_MR hp.henv hp.hwf hsub hinj hbinj harity hlc hS'.boolDecl H hET hp.he hp.hty
        her hdeps hev'
    have hvv := Middle.LBoxNat.evalS_idem H.rgood hevb
    have henc := EraseProof.MachineMR.erasesM_case_lit H.table H.natNE H.add H.shl n vb hvb
    have := AsmNat.LBEvalD.deterministic henc.toD hvv.toD
    rw [← this] at hevb
    exact hevb
  · cases hq

end Middle.ComposeK
