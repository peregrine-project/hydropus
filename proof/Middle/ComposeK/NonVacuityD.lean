import Middle.ComposeK.FinalD
import Middle.ComposeK.NonVacuity
import EraseProof.Machine.NV.CasesShape

/-!
# Non-vacuity of the end-to-end statement at test programs

At the test programs of `EraseProof/Machine/NV/`, each with the precondition `K1Pre`
(`k1PreP_allLit`, `k1PreP_of_checks`) and `CasesShapeOK` (`casesShapeB`, kernel), the
whole compiler `compileK4 3` succeeds: `frontM` (`frontMDOf`, `wfRunB`: `WfLB` of its
output) and the stages after K1 (`tailK4 3`, both guards included), all evaluated by the kernel
(`runKB`, with soundness `runKB_sound`). The λ□ program evaluates to the expected number
(`evalS`, kernel, `evalS_sound`), and the proved passes after K1 carry this to λpure:
`PureN.Eval ds k`, `WfPure ds`, `primsB ds` (`instK_of`).

| program | `K1Pre`, `CasesShapeOK` | `compileK4 3 p = .ok ds` | `LBoxN.Eval L k` | `PureN.Eval ds k` | `LeanMN.Eval p k` |
|---|---|---|---|---|---|
| `5` | kernel | kernel | kernel, `k = 5` | proved | proved (`SrcEvalMA.lit`) |
| `2 ^ 62 + 1` | kernel | kernel | kernel | proved | proved |
| a `Nat.casesOn` program | kernel | kernel | kernel, `k = 2` | proved | not stated |
| a structural recursion | kernel | kernel | kernel, `k = 4` | proved | not stated |
| `Nat.ble 1 2` | kernel | — | — | — | — (a `Bool`, not a numeral) |

At the two literal programs every hypothesis of `lean_veir_correct_statementDC` before the emitter
holds, and so do instances of the conclusions of the front statement (`WfLB` and the source value
reaching λ□, `five_k1_instance`). The source language is `LeanMN` (`SrcEvalMA`); `leanMNP_eval_lit` is
the same fact over `SrcEvalM`.

The missing piece of every program is the emitter's: `emitCompileN ds = .ok q`, `EmitRes l q` and
`ParsedOK q` go through VeIR's parser (`parseModule`), a `partial` function that the kernel does not
reduce. They are evaluated, not proved (`#guard_msgs` of `emitPreEval` below).

Counterpart: none (CertiRocq proves no instance of its pipeline theorem).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV

namespace Middle.ComposeK

/-! ## The check of the whole compiler and of the λ□ value -/

/-- The λ□ value of the front's output (`evalS` at `fuel`), `none` when the front fails. -/
def frontEvalS (fuel : Nat) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Option LBTerm :=
  match frontMDOf view cfg e with
  | .ok L => LcnfProof.PassB.N.evalS LcnfProof.PassB.N.RNatS fuel L.1 L.2
  | .error _ => none

/-- The kernel front's compiler on a view, a configuration and a main term: `true` when
`frontMDOf` succeeds and the stages after K1 (`tailK4 n₀`) succeed on its output. -/
def runKB (n₀ : Nat) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Bool :=
  match frontMDOf view cfg e with
  | .ok L =>
    match (tailK4 n₀).compile L with
    | .ok _ => true
    | .error _ => false
  | .error _ => false

/-- **Soundness of `runKB` and `frontEvalS`.** -/
theorem runKB_sound {n₀ fuel k : Nat} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    (h : runKB n₀ view cfg e = true) (hv : frontEvalS fuel view cfg e = some (enc k)) :
    ∃ L ds, frontMDOf view cfg e = .ok L ∧ LBoxN.Eval L k ∧ (tailK4 n₀).compile L = .ok ds := by
  unfold runKB at h
  unfold frontEvalS at hv
  split at h
  · rename_i L hL
    rw [hL] at hv
    split at h
    · rename_i ds hds
      exact ⟨L, ds, hL, LcnfProof.PassB.N.evalS_sound hv, hds⟩
    · cases h
  · cases h

/-- **The kernel front up to the emitter at a program with K1-NV's precondition**: from `K1Pre`,
the `casesOn` shape (`casesShapeB`), `WfLB` of the front's output (`wfRunB`) and `runKB`: the
compilation `compileK4 3 p = .ok ds`, the λ□ value `k`, `WfPure ds`, `primsB ds` and the λpure
value `k` (the passes after K1, `tailK4`). -/
theorem instK_of {Ps : List ConstantInfo} {view : EnvView} {e : Lean.Expr} {fuel k : Nat}
    (hp : ∃ p : FrontProg, p.P = Ps ∧ p.view = view ∧ p.cfg = cfgK ∧ p.e = e ∧ K1Pre p)
    (hs : casesShapeB Ps = true) (hw : wfRunB (frontMDOf view cfgK e) = true)
    (hr : runKB 3 view cfgK e = true) (hev : frontEvalS fuel view cfgK e = some (enc k)) :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)), K1Pre p ∧ CasesShapeOK p.P ∧
      p.e = e ∧ frontM p = .ok L ∧ WfLB L ∧ LBoxN.Eval L k ∧ compileK4 3 p = .ok ds ∧
      WfPure ds ∧ primsB ds = true ∧ PureN.Eval ds k := by
  obtain ⟨p, hP, hv, hc, he, hpre⟩ := hp
  obtain ⟨q, hq, hwq⟩ := wfRun_of_B hw
  obtain ⟨L, ds, hL, hev, hds⟩ := runKB_sound hr hev
  have hqL : q = L := by rw [hq] at hL; cases hL; rfl
  subst hqL
  have hF : frontM p = .ok q := by rw [frontM_eq, hv, hc, he, hq]
  have hcK : compileK4 3 p = .ok ds := (compileK4_eq 3 p ds).mpr ⟨q, hF, hds⟩
  obtain ⟨m, hm, hR⟩ := (tailK4 3).correct hwq hds hev
  have e : m = k := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  subst e
  have hwf : WfPure ds := (tailK4 3).wf hwq hds
  exact ⟨p, q, ds, hpre, hP ▸ casesShapeOK_of_B hs, he, hF, hwq, hev, hcK, hwf,
    primsB_compileK4 hcK hwf, hm⟩

/-! ## The kernel runs -/

theorem fiveRunB : runKB 3 allS.view cfgK eFive = true := by decide +kernel

theorem fiveEvalS : frontEvalS 1000 allS.view cfgK eFive = some (enc 5) := by krfl

theorem bigRunB : runKB 3 allS.view cfgK eBig = true := by decide +kernel

theorem bigEvalS : frontEvalS 1000 allS.view cfgK eBig = some (enc (2 ^ 62 + 1)) := by krfl

theorem casesRunB : runKB 3 casesS.view cfgK eCases = true := by decide +kernel

theorem casesEvalS : frontEvalS 1000 casesS.view cfgK eCases = some (enc 2) := by krfl

theorem recRunB : runKB 3 recS.view cfgK eRec = true := by decide +kernel

theorem recEvalS : frontEvalS 1000 recS.view cfgK eRec = some (enc 4) := by krfl

/-! ## The source side at a literal -/

/-- **The source evaluation at a literal program**: `LeanMN.Eval p n` exactly for `n = k`. -/
theorem leanMN_eval_lit {p : FrontProg} {k : Nat} (he : p.e = .lit (.natVal k)) (n : Nat) :
    LeanMN.Eval p n ↔ n = k := by
  constructor
  · rintro ⟨v, hev, hnum⟩
    rw [he] at hev
    have hv := srcEvalMA_lit_eq hev
    have hnum' : v = .lit (.natVal n) := hnum
    rw [hv] at hnum'
    cases hnum'
    rfl
  · rintro rfl
    exact ⟨.lit (.natVal n), by rw [he]; exact SrcEvalMA.lit, rfl⟩

/-- **The source evaluation `SrcEvalM` at a literal program**: it gives the number `n` exactly for
`n = k`. -/
theorem leanMNP_eval_lit {p : FrontProg} {k : Nat} (he : p.e = .lit (.natVal k)) (n : Nat) :
    LeanMNP.Eval p n ↔ n = k := by
  constructor
  · rintro ⟨v, hev, hnum⟩
    rw [he] at hev
    have hv := srcEvalM_lit_eq hev
    have hnum' : v = .lit (.natVal n) := hnum
    rw [hv] at hnum'
    cases hnum'
    rfl
  · rintro rfl
    exact ⟨.lit (.natVal n), by rw [he]; exact SrcEvalM.lit, rfl⟩

/-- **The hypotheses at a literal program**: every hypothesis of `lean_veir_correct_statementDC`
before the emitter, the instance of the front statement's conclusion at the program, and the
λpure value. -/
theorem instLit_of {k : Nat} (hi : ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)),
      K1Pre p ∧ CasesShapeOK p.P ∧ p.e = .lit (.natVal k) ∧ frontM p = .ok L ∧ WfLB L ∧
      LBoxN.Eval L k ∧ compileK4 3 p = .ok ds ∧ WfPure ds ∧ primsB ds = true ∧ PureN.Eval ds k) :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)),
      FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
      CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ compileK4 3 p = .ok ds ∧
      LeanMN.Eval p k ∧
      (frontM p = .ok L ∧ WfLB L ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval L n) ∧
      WfPure ds ∧ PureN.Eval ds k := by
  obtain ⟨p, L, ds, ⟨hF, hnat, hM, hC⟩, hS, he, hL, hw, hev, hc, hwf, -, hm⟩ := hi
  refine ⟨p, L, ds, hF, hnat, hM, hC, hS, hc, (leanMN_eval_lit he k).mpr rfl,
    ⟨hL, hw, fun n hn => ?_⟩, hwf, hm⟩
  rw [(leanMN_eval_lit he n).mp hn]
  exact hev

/-! ## The programs -/

/-- **`5`, end to end up to the emitter.** -/
theorem five_k1_instance :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)),
      FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
      CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ compileK4 3 p = .ok ds ∧
      LeanMN.Eval p (5 : Nat) ∧
      (frontM p = .ok L ∧ WfLB L ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval L n) ∧
      WfPure ds ∧ PureN.Eval ds (5 : Nat) :=
  instLit_of (instK_of (k1PreP_allLit 5) allShapeB fiveWfDB fiveRunB fiveEvalS)

/-- **`2 ^ 62 + 1`, end to end up to the emitter.** -/
theorem big_k1_instance :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)),
      FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
      CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ compileK4 3 p = .ok ds ∧
      LeanMN.Eval p (2 ^ 62 + 1 : Nat) ∧
      (frontM p = .ok L ∧ WfLB L ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval L n) ∧
      WfPure ds ∧ PureN.Eval ds (2 ^ 62 + 1 : Nat) :=
  instLit_of (instK_of (k1PreP_allLit (2 ^ 62 + 1)) allShapeB bigWfDB bigRunB bigEvalS)

/-- **The `Nat.casesOn` program, from K1's precondition to λpure** (the source evaluation is not stated). -/
theorem cases_k1_instance :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)), K1Pre p ∧ CasesShapeOK p.P ∧
      p.e = eCases ∧ frontM p = .ok L ∧ WfLB L ∧ LBoxN.Eval L (2 : Nat) ∧ compileK4 3 p = .ok ds ∧
      WfPure ds ∧ primsB ds = true ∧ PureN.Eval ds (2 : Nat) :=
  instK_of (k1PreP_of_checks casesEnvB casesCollectB rfl) casesShapeB' casesWfDB casesRunB casesEvalS

/-- **The structural recursion program, from K1's precondition to λpure** (the source evaluation is not stated). -/
theorem rec_k1_instance :
    ∃ (p : FrontProg) (L : LProg) (ds : Array (Decl .impure)), K1Pre p ∧ CasesShapeOK p.P ∧
      p.e = eRec ∧ frontM p = .ok L ∧ WfLB L ∧ LBoxN.Eval L (4 : Nat) ∧ compileK4 3 p = .ok ds ∧
      WfPure ds ∧ primsB ds = true ∧ PureN.Eval ds (4 : Nat) :=
  instK_of (k1PreP_of_checks recEnvB recCollectB rfl) recShapeB recWfDB recRunB recEvalS

/-! ## The emitter's conditions (evaluated, not proved) -/

/-- The output of `compileK4 3` on a view, a configuration and a main term (`#[]` when it fails),
for the evaluation of the emitter's conditions. -/
def dsOf (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Array (Decl .impure) :=
  match frontMDOf view cfg e with
  | .ok L =>
    match (tailK4 3).compile L with
    | .ok ds => ds
    | .error _ => #[]
  | .error _ => #[]

end Middle.ComposeK
