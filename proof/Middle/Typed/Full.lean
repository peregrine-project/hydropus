import Middle.Typed.End
import Middle.Typed.InferC
import Middle.Typed.EpEnv

/-!
# The compiler theorem whose premise is typing

`typed_front_full`: a front source that passes the checks, in the fragment `CTyped` at any simple type. **If
its Metalean term has the type `Nat`, there is a number `n`** such that (`Outcome`)

* `source`: the Lean program evaluates to `n` and to no other number;
* `front`: the λ□ program of the front evaluates to `n` and to no other number;
* `erased`: the λ□ term of the models, `erS`, evaluates to `n` and to no other value, for every correct
  oracle and every erasure of the heads with `EpOK` (one exists: `epEnv_ok`), in the λ□ environment
  `lamEnv fb` of the models;
* `veir`: the compiled program returns `n`;
* `conv`: `n` is the only numeral the program is convertible to;
* `den`: the program has the value of the numeral `n` in every structural model of the environment.

There is no premise of evaluation, of normalisation or of canonicity.

Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`), with a premise of
evaluation; MetaRocq's `erase_correct_firstorder`, with the axiom `Normalisation`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.EtaOps (OpsDeclP)
open Middle.ComposeK (compileK4E)
open Middle.ComposeK.Iface15 Middle.ComposeK.Iface9 Middle.ComposeK.Iface5
open EraseProof.Machine.Iface15 (natM)
open Metalean (Defeq EnvWF)
open NaturalModel.SetModel.Real (ErParams Ev)
open NaturalModel.Struct3 (ProofOracle OracleOK erS ν0)
open LM.Glue (lbNum lbNum_inj)

namespace Middle.Typed

universe w

/-- **The front at a program that passes the checks**: its λ□ program has the numbers of the source
(from `k1_front_of`). -/
theorem frontEval_at {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P)
    (hv : p.view = s.view) (hcf : p.cfg = s.cfg) (he : p.e = s.e) (hF : FrontHyp p)
    (hM : MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B) (hf : frontEndB s = true)
    (hc : frontChecksCB s = true) {q : LProg} (hq : frontM p = .ok q) :
    ∀ n, LeanMN.Eval p n → LBoxN.Eval q n := by
  simp only [frontEndB, Bool.and_eq_true] at hf
  obtain ⟨⟨g1, g2⟩, g4⟩ := hf
  have hS : SatSideFR p := satSideFR_of_B (by rw [hv, hcf, he]; exact g4)
  have hC : CasesShapeOK p.P := by rw [hP]; exact casesShapeOK_of_B g2
  have hH : CollectMHyp p.P p.view p.cfg := by rw [hP, hv, hcf]; exact collectMHyp_iff.1 g1
  have H : TravMRStatementFNAt p := travMRStatementFNAt_of_checksC p hOp fun D hD => by
    rw [hv, hcf, he] at hD
    unfold frontChecksCB at hc
    rw [hD] at hc
    rw [hP, hv, hcf, he]
    exact hc
  refine (k1_front_of (Q := fun q => WfLBN q ∧ OpsDeclP q) hF hM hH hC
    (fun decls pr inl hcd hep => ?_) hq).2
  obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres, hnl⟩ :=
    H hF (by rw [hcf, hcfg]; rfl) (by rw [hcf, hcfg]; rfl) hM hH hC
      decls pr inl hcd (hS decls hcd) hep
  have hw := wfLBN_of_entriesMR_noLimbs (realisedAxV_of_B (hS decls hcd)) hF.he her hcl
    hen hres hml.rgood hnl
  exact ⟨lenv, tb, rfl, her, hdeps, hcl, ⟨hw, opsDeclP_of_entriesMR hw.axNoBody hdeps hen⟩, hml⟩

/-- The Metalean term of a program without universe parameters, at the type `erS` takes. -/
def term0 (p : FrontProg) (hl : p.lps = List.nil) : Metalean.Expr p.ζ 0 0 :=
  (congrArg (fun l : List Name => Metalean.Expr p.ζ l.length 0) hl) ▸ p.t

open Metalean.StructSemantics in
/-- **The number `n` of a program**, in the source, the λ□ program of the front, the λ□ term of the
models, VeIR, conversion and the structural models. -/
structure Outcome (fb : Bool) (p : FrontProg) (hl : p.lps = List.nil) (ηs : Heads p.ζ) (n : Nat) :
    Prop where
  source : ∀ m, LeanMN.Eval p m ↔ m = n
  front : ∀ q, frontM p = .ok q → ∀ m, LBoxN.Eval q m ↔ m = n
  erased : ∀ (pf : ProofOracle p.ζ) (Ep : ErParams p.ζ), OracleOK p.E pf → EpOK p.E Ep pf ηs →
    ∀ v, Ev (lamEnv fb) (erS Ep pf .nil (term0 p hl)) v ↔ v = lbNum n
  veir : ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
    compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
    ∀ rt, VeirNum rt l ds q n
  conv : ∀ T, Defeq p.E .nil p.t p.t T → ∀ m, Defeq p.E .nil p.t (natLitM ηs.N m) T ↔ m = n
  den : ∀ (M : StructModel.{w}) (Q : QuotModel M) (Ind : IndInterp M) (H : HeadSem p.ζ M),
    Models Q Ind p.E H → ∀ ν, den p.E M H ν .nil p.t Fin.elim0 =
      den p.E M H ν .nil (natLitM ηs.N n) Fin.elim0

/-- **The front's λ□ program and the λ□ term of the models have the same numbers.** -/
theorem Outcome.front_iff_erased {fb : Bool} {p : FrontProg} {hl : p.lps = List.nil} {ηs : Heads p.ζ}
    {n : Nat} (h : Outcome.{w} fb p hl ηs n) {q : LProg} (hq : frontM p = .ok q) {pf : ProofOracle p.ζ}
    {Ep : ErParams p.ζ} (hpf : OracleOK p.E pf) (hEp : EpOK p.E Ep pf ηs) (m : Nat) :
    LBoxN.Eval q m ↔ Ev (lamEnv fb) (erS Ep pf .nil (term0 p hl)) (lbNum m) :=
  (h.front q hq m).trans
    ⟨fun e => (h.erased pf Ep hpf hEp _).2 (e ▸ rfl), fun e => lbNum_inj ((h.erased pf Ep hpf hEp _).1 e)⟩

/-- The level of the block of `Bool` is not zero, from `MachineSrc.boolNP`. -/
theorem boolLev {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    (h : ¬ PropInductive E B ``Bool) {ηB : Metalean.Head ζ (.inductive Metalean.Bool.sig)}
    (hB : B ``Bool = some (.ind ηB 0)) :
    Metalean.Level.eval ν0
      ((E.get ηB).block.level{(![] : Fin 0 → Metalean.Level 0)} : Metalean.Level 0) ≠ 0 := by
  intro h0
  rw [Metalean.Level.eval_inst] at h0
  exact h ⟨_, ηB, 0, hB, (Metalean.Level.eval_eq_zero_iff (fun p => p.elim0) _).1 h0⟩

/-- `connect_nat` at a front program. -/
theorem connect_at {fb : Bool} {p : FrontProg} (hl : p.lps = List.nil) {ηs : Heads p.ζ}
    (hF : FrontHyp p) (hM : MachineSrc p.E p.B p.lps p.σ) (hB : NatB p.B ηs) (hR : NatRecOK p.σ)
    {A : STy} (h : CTyped fb p.σ List.nil p.e A) (hT : Defeq p.E .nil p.t p.t (natM ηs.N))
    {pf : ProofOracle p.ζ} {Ep : ErParams p.ζ} (hpf : OracleOK p.E pf) (hEp : EpOK p.E Ep pf ηs) :
    ∃ n, SrcEvalMA p.σ (SrcConv p.E p.B p.lps) p.e (.lit (.natVal n)) ∧
      ∀ v, Ev (lamEnv fb) (erS Ep pf .nil (term0 p hl)) v ↔ v = lbNum n := by
  obtain ⟨P, ζ, E, B, view, cfg, lps, e, t⟩ := p
  change lps = List.nil at hl
  subst hl
  have hE : EnvWF E := hF.hwf
  have hlev := (Metalean.Level.eval_eq_zero_iff (ν := ν0) (fun p => p.elim0) _).not.2
    (Iface8.natLev_of_src hM (lps' := List.nil) ηs.N hB.ind)
  have hsub : SubEnv (evalEnvOf view cfg P).decls P :=
    fun _ h => CasesWhred.findDecl_of_nodup hF.henv.fresh h
  exact connect_nat (lamEnv_ok fb) hE hB hF.henv hsub hR hM.boolDecl hpf hEp
    ⟨hlev, boolLev hM.boolNP hB.bind⟩ h hF.he hT

/-- **The check of the source for `typed_front_full`** (a kernel evaluation): the declarations of `Nat` have
the shape the ι rule reads, the program is in the fragment `CTyped` (with `Bool` if `fb = true`), `Bool` has
the usual shape. -/
def fragFrontB (fb : Bool) (s : FrontSrc) : Bool :=
  natRecOKB (evalEnvOf s.view s.cfg s.P) &&
    (inferC fb (evalEnvOf s.view s.cfg s.P) 200 List.nil s.e).isSome && Iface2.boolIndB s.P lenvS

/-- **The compiler theorem whose premise is typing, at a generated environment** `r` that passes the checks `k1EnvB`,
`opTypesR` and `bindsB`, whatever generator and fuel gave it. -/
theorem typed_front_full_of_gen (fb : Bool) {s : FrontSrc} (r : FrontOK s) {k' k'' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvB k' r = true) (ho : EraseProof.Machine.Iface2.opTypesR k'' r = true) (hr : bindsB r.1.B = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) (ht : fragFrontB fb s = true) :
    ∃ (p : FrontProg) (hl : p.lps = List.nil) (ηs : Heads p.ζ),
      p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ FrontHyp p ∧
      p.B ``Nat = some (.ind ηs.N 0) ∧ p.B ``Bool = some (.ind ηs.B 0) ∧
      (Defeq p.E .nil p.t p.t (natM ηs.N) ↔
        inferC fb (evalEnvOf s.view s.cfg s.P) 200 List.nil s.e = some .nat) ∧
      (Defeq p.E .nil p.t p.t (natM ηs.N) → ∃ n, Outcome.{w} fb p hl ηs n) := by
  obtain ⟨p, hP, hv, hcf, hl, he, hF, hM, hOp, hrB⟩ : ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧
      p.cfg = s.cfg ∧ p.lps = List.nil ∧ p.e = s.e ∧ FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ ∧
      OpTypes p.E p.B ∧ bindsB p.B = true := by
    obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
    exact ⟨p, hP, hv, hcf, hl, he, hH, machineSrc_of_checks ⟨p, hP, hv, hcf, hl, he, hH⟩ h,
      EraseProof.Machine.Iface2.opTypes_of_B ho, hr⟩
  obtain ⟨ηN, o₀, o₁, hN, h0, h1⟩ := id hM.natBinds
  have hσ : p.σ = evalEnvOf s.view s.cfg s.P := by
    show evalEnvOf p.view p.cfg p.P = _
    rw [hv, hcf, hP]
  simp only [fragFrontB, Bool.and_eq_true] at ht
  obtain ⟨⟨t1, t2⟩, t3⟩ := ht
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 t2
  obtain ⟨ηB, hNB⟩ := natB_of_B hN h0 h1 hrB
  have hCT : CTyped fb p.σ List.nil p.e A := by rw [hσ, he]; exact inferC_sound 200 hA
  have hsub : SubEnv p.σ.decls p.P := fun _ h => CasesWhred.findDecl_of_nodup hF.henv.fresh h
  refine ⟨p, hl, ⟨ηN, ηB⟩, hP, hv, hcf, he, hF, hN, hNB.bind, ⟨fun hT => ?_, fun hi => ?_⟩, fun hT => ?_⟩
  · rw [hA, ctyped_nat hF.hwf hNB hF.henv hsub hCT hF.he hT]
  · obtain ⟨T, hT⟩ := hF.hty
    rw [hi] at hA
    cases hA
    exact ctyped_typed hF.hwf hNB hF.henv hsub hCT .nil .nil hF.he hT
  have key := fun pf Ep => connect_at (pf := pf) (Ep := Ep) hl hF hM hNB
    (by rw [hσ]; exact natRecOK_of_B t1) hCT hT
  obtain ⟨n, hn, -⟩ := key _ _ (NaturalModel.Struct3.canonPf_ok hF.hwf) (epEnv_ok p.E _ ⟨ηN, ηB⟩)
  obtain ⟨v1, v2, v3⟩ := value_at.{w} hF hM
    (by show Iface2.boolIndB p.P lenvS = true; rw [hP]; exact t3) hN hn
  refine ⟨n, v1, fun q hq m => ⟨fun hm => ?_, ?_⟩, fun pf Ep hpf hEp => ?_,
    fun n₀ l ds q h1 h2 h3 h4 =>
      leanVeir_at hcfg hP hv hcf he hF hM hOp hf hc n₀ l ds q h1 h2 h3 h4 n ⟨_, hn, rfl⟩, v2, v3⟩
  · exact enc_injective (evalS_det' hm
      (frontEval_at hcfg hP hv hcf he hF hM hOp hf hc hq n ⟨_, hn, rfl⟩))
  · rintro rfl
    exact frontEval_at hcfg hP hv hcf he hF hM hOp hf hc hq _ ⟨_, hn, rfl⟩
  · obtain ⟨m, hm, h2⟩ := key pf Ep hpf hEp
    obtain rfl := (v1 m).1 ⟨_, hm, rfl⟩
    exact h2

/-- **The compiler theorem whose premise is typing.**

Hypotheses on the front source `s`, all decided by evaluation in the kernel. As in `leanVeir_of_front`: the
configuration is `cfgK` (`hcfg`); the environment type checks and declares `Nat`, `Bool` and the kernel's
operations on `Nat` as in Lean (`h`); `Nat.beq` and `Nat.sub` have their usual types (`ho`); the conditions on
the declarations hold (`hf`); the declarations that the main term uses pass the checks of the correctness
proof of erasure (`hc`). In addition: the names `Nat.rec`, `Bool` and `Bool.rec` are bound to these types and
recursors in the environment (`hr`); `Nat.rec` and `Bool` are declared as in Lean and the main term has some
simple type in the fragment (`ht`). With `fb = false` the constructors and the recursor of `Bool` are not in
the fragment, and the λ□ environment in the clause `erased` declares `Nat` only.

Conclusion: there is a typed program `p` with the data of `s` such that
* the term of `p` has the type `Nat` in the model of Lean's type theory exactly when the checker `inferC`
  answers `Nat`;
* if it has the type `Nat`, there is a number `n` that is the value of `p` in each of the senses of `Outcome`: in
  Lean, for the λ□ program of the front, for the λ□ term of the models, for the VeIR run (when compiler and
  emitter succeed, the start memory lies below `2 ^ 64` and the parsed module is validated, and unless the
  model of the run fails at every fuel), up to conversion, and in every structural model. -/
theorem typed_front_full (fb : Bool) {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hr : k1EnvRun (fun r => bindsB r.1.B) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) (ht : fragFrontB fb s = true) :
    ∃ (p : FrontProg) (hl : p.lps = List.nil) (ηs : Heads p.ζ),
      p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ FrontHyp p ∧
      p.B ``Nat = some (.ind ηs.N 0) ∧ p.B ``Bool = some (.ind ηs.B 0) ∧
      (Defeq p.E .nil p.t p.t (natM ηs.N) ↔
        inferC fb (evalEnvOf s.view s.cfg s.P) 200 List.nil s.e = some .nat) ∧
      (Defeq p.E .nil p.t p.t (natM ηs.N) → ∃ n, Outcome.{w} fb p hl ηs n) := by
  unfold k1EnvCheck at h
  unfold k1EnvRun at ho hr
  split at h
  · rename_i r hgen
    rw [hgen] at ho hr
    exact typed_front_full_of_gen.{w} fb r hcfg h ho hr hf hc ht
  · cases h

end Middle.Typed
