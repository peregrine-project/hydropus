import Middle.Typed.Full
import Middle.Typed.InferO
import Middle.Typed.EpEnvO

/-!
# The compiler theorem whose premise is typing, with operations and numerals

`typed_front_full_ops`: `typed_front_full` (`Full.lean`) for the fragment `OTyped` (`OpFrag.lean`): the fragment
of that theorem with

* operations of the kernel table applied to two arguments: `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`,
  `Nat.pow`, `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, the shifts, and, with `fb = true`, `Nat.beq`, `Nat.ble`;
* `+`, `-`, `*`, `/`, `%`, `==` on `Nat`, when they elaborate to the instances in `ovTab` (`HeadTr.lean`); an
  instance that is a variable or that the program declares is not accepted;
* the numerals `@OfNat.ofNat Nat k (instOfNatNat k)`;
* with `fb = true`, `decide (a < b)`, `decide (a ≤ b)`, `if a < b then t else e` and `if a ≤ b then t else e` on
  `Nat`, with the instances `Nat.decLt` and `Nat.decLe`, at every simple type of the branches.
  Both branches of `if` are evaluated, in the source and in λ□.

An operation with fewer than two arguments is not accepted: write `fun x y => Nat.add x y`.
`fb`: the program may use `Bool`; it also selects the λ□ environment of `erased` (`lamEnv fb`).

**The erasure of the operations.** `erS` erases a constant by the given erasure of the heads, and has no clause
for the operations. The conclusion `erased` holds for every erasure of the heads with `EpOKO`: the constants of
the table `ovS` are erased by the table, every other definition without universe parameters to the erasure of its
body. The table gives an operation a closed λ□ term over the recursor of `Nat` that computes it (`PRec.lean`).
This term is not the erasure of Lean's definition: `Nat.div`, `Nat.mod` and `Nat.gcd`, for example, are defined
in Lean by well-founded recursion. The table gives a class with one field the field, and
`instDecidableEqNat`, `Nat.decLt` and `Nat.decLe` the truth value; the constructors of these classes and of
`Decidable` are not constrained. An erasure with `EpOKO` exists for every program (`epEnvO_ok`).

Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`), with a premise of
evaluation.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Middle.ComposeK.Iface15 Middle.ComposeK.Iface9 Middle.ComposeK.Iface5
open EraseProof.Machine.Iface15 (natM)
open Metalean (Defeq EnvWF)
open NaturalModel.SetModel.Real (ErParams Ev)
open NaturalModel.Struct3 (ProofOracle OracleOK erS ν0)
open LM.Glue (lbNum lbNum_inj)

namespace Middle.Typed

universe w

open Metalean.StructSemantics in
/-- **The number `n` of a program** (`Outcome` of `Full.lean`), with the erasures of the heads that follow the
table of the operations. -/
structure OutcomeO (fb : Bool) (p : FrontProg) (hl : p.lps = List.nil) (ηs : Heads p.ζ) (n : Nat) :
    Prop where
  source : ∀ m, LeanMN.Eval p m ↔ m = n
  front : ∀ q, frontM p = .ok q → ∀ m, LBoxN.Eval q m ↔ m = n
  erased : ∀ (pf : ProofOracle p.ζ) (Ep : ErParams p.ζ), OracleOK p.E pf → EpOKO p.E p.B Ep pf ηs →
    ∀ v, Ev (lamEnv fb) (erS Ep pf .nil (term0 p hl)) v ↔ v = lbNum n
  veir : ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
    compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
    ∀ rt, VeirNum rt l ds q n
  conv : ∀ T, Defeq p.E .nil p.t p.t T → ∀ m, Defeq p.E .nil p.t (natLitM ηs.N m) T ↔ m = n
  den : ∀ (M : StructModel.{w}) (Q : QuotModel M) (Ind : IndInterp M) (H : HeadSem p.ζ M),
    Models Q Ind p.E H → ∀ ν, den p.E M H ν .nil p.t Fin.elim0 =
      den p.E M H ν .nil (natLitM ηs.N n) Fin.elim0

/-- **The front's λ□ program and the λ□ term of the models have the same numbers.** -/
theorem OutcomeO.front_iff_erased {fb : Bool} {p : FrontProg} {hl : p.lps = List.nil} {ηs : Heads p.ζ}
    {n : Nat} (h : OutcomeO.{w} fb p hl ηs n) {q : LProg} (hq : frontM p = .ok q) {pf : ProofOracle p.ζ}
    {Ep : ErParams p.ζ} (hpf : OracleOK p.E pf) (hEp : EpOKO p.E p.B Ep pf ηs) (m : Nat) :
    LBoxN.Eval q m ↔ Ev (lamEnv fb) (erS Ep pf .nil (term0 p hl)) (lbNum m) :=
  (h.front q hq m).trans
    ⟨fun e => (h.erased pf Ep hpf hEp _).2 (e ▸ rfl), fun e => lbNum_inj ((h.erased pf Ep hpf hEp _).1 e)⟩

/-- The type of a program of the fragment, and `connectO_nat` at a front program. -/
theorem connectO_at {fb : Bool} {p : FrontProg} (hl : p.lps = List.nil) {ηs : Heads p.ζ}
    (hF : FrontHyp p) (hM : MachineSrc p.E p.B p.lps p.σ) (hB : NatB p.B ηs) (hR : NatRecOK p.σ)
    {A : STy} (h : OTyped fb p.σ p.E p.B ηs List.nil p.e A) :
    (Defeq p.E .nil p.t p.t (natM ηs.N) ↔ A = .nat) ∧
      (Defeq p.E .nil p.t p.t (natM ηs.N) → ∀ (pf : ProofOracle p.ζ) (Ep : ErParams p.ζ),
        OracleOK p.E pf → EpOKO p.E p.B Ep pf ηs →
        ∃ n, SrcEvalMA p.σ (SrcConv p.E p.B p.lps) p.e (.lit (.natVal n)) ∧
          ∀ v, Ev (lamEnv fb) (erS Ep pf .nil (term0 p hl)) v ↔ v = lbNum n) := by
  obtain ⟨P, ζ, E, B, view, cfg, lps, e, t⟩ := p
  change lps = List.nil at hl
  subst hl
  have hE : EnvWF E := hF.hwf
  have hsub : SubEnv (evalEnvOf view cfg P).decls P :=
    fun _ h => CasesWhred.findDecl_of_nodup hF.henv.fresh h
  refine ⟨⟨fun hT => otyped_nat hE hB hF.henv hsub h hF.he hT, ?_⟩, fun hT pf Ep hpf hEp => ?_⟩
  · rintro rfl
    obtain ⟨T, hT⟩ := hF.hty
    exact otyped_typed hE hB hF.henv hsub h .nil .nil hF.he hT
  · have hlev := (Metalean.Level.eval_eq_zero_iff (ν := ν0) (fun p => p.elim0) _).not.2
      (Iface8.natLev_of_src hM (lps' := List.nil) ηs.N hB.ind)
    exact connectO_nat (lamEnv_ok fb) hE hB hF.henv hsub hR hM.boolDecl hpf hEp
      ⟨hlev, boolLev hM.boolNP hB.bind⟩ h hF.he hT

/-- The check of the source, without the environment of Metalean. -/
def declsOKB (s : FrontSrc) : Bool :=
  natRecOKB (evalEnvOf s.view s.cfg s.P) && Iface2.boolIndB s.P lenvS

/-- **The check of the fragment on the generated environment**: the program has the simple type `A`. -/
def fragR (fb : Bool) (A : STy) {s : FrontSrc} (r : FrontOK s) : Bool :=
  match headsOf r.1.B with
  | some ηs => decide (inferO fb (evalEnvOf s.view s.cfg s.P) r.1.E r.1.B ηs 200 List.nil s.e = some A)
  | none => false

/-- `typed_front_full_ops` with the conditions on the environment as they are used: there is a front program `r` for
`s` that satisfies `MachineSrc`, whichever checks prove it (`RunsM.lean` uses others than `k1EnvCheck` for `Nat.mod`).
The generator gives such an `r`; that it is the generator's is not asked. -/
theorem typed_front_full_ops_src (fb : Bool) {A : STy} {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : ∃ r : FrontOK s, MachineSrc r.1.E r.1.B r.1.lps r.1.σ ∧
      EraseProof.Machine.Iface2.opTypesR 300 r = true ∧ bindsB r.1.B = true ∧ fragR fb A r = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) (ht : declsOKB s = true) :
    ∃ (p : FrontProg) (hl : p.lps = List.nil) (ηs : Heads p.ζ),
      p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ FrontHyp p ∧
      p.B ``Nat = some (.ind ηs.N 0) ∧ p.B ``Bool = some (.ind ηs.B 0) ∧
      (Defeq p.E .nil p.t p.t (natM ηs.N) ↔ A = .nat) ∧
      (Defeq p.E .nil p.t p.t (natM ηs.N) → ∃ n, OutcomeO.{w} fb p hl ηs n) := by
  obtain ⟨p, hP, hv, hcf, hl, he, hF, hM, hOp, hrB, hiB⟩ : ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧
      p.cfg = s.cfg ∧ p.lps = List.nil ∧ p.e = s.e ∧ FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ ∧
      OpTypes p.E p.B ∧ bindsB p.B = true ∧ ∃ ηs, headsOf p.B = some ηs ∧
        inferO fb (evalEnvOf s.view s.cfg s.P) p.E p.B ηs 200 List.nil s.e = some A := by
    obtain ⟨r, hM, ho, hr, hi⟩ := h
    obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
    refine ⟨p, hP, hv, hcf, hl, he, hH, hM, EraseProof.Machine.Iface2.opTypes_of_B ho, hr, ?_⟩
    simp only [fragR] at hi
    split at hi
    · rename_i ηs hηs
      exact ⟨ηs, hηs, of_decide_eq_true hi⟩
    · cases hi
  obtain ⟨ηN, o₀, o₁, hN, h0, h1⟩ := id hM.natBinds
  have hσ : p.σ = evalEnvOf s.view s.cfg s.P := by
    show evalEnvOf p.view p.cfg p.P = _
    rw [hv, hcf, hP]
  simp only [declsOKB, Bool.and_eq_true] at ht
  obtain ⟨t1, t3⟩ := ht
  obtain ⟨ηB, hNB⟩ := natB_of_B hN h0 h1 hrB
  obtain ⟨ηs', hηs, hA⟩ := hiB
  have hOT : OTyped fb p.σ p.E p.B ⟨ηN, ηB⟩ List.nil p.e A := by
    rw [hσ, he, ← headsOf_eq hNB hηs]
    exact inferO_sound 200 hA
  obtain ⟨hiff, key⟩ := connectO_at hl hF hM hNB (by rw [hσ]; exact natRecOK_of_B t1) hOT
  refine ⟨p, hl, ⟨ηN, ηB⟩, hP, hv, hcf, he, hF, hN, hNB.bind, hiff, fun hT => ?_⟩
  obtain ⟨n, hn, -⟩ := key hT _ _ (NaturalModel.Struct3.canonPf_ok hF.hwf) (epEnvO_ok hF.henv _ ⟨ηN, ηB⟩)
  obtain ⟨v1, v2, v3⟩ := value_at.{w} hF hM
    (by show Iface2.boolIndB p.P lenvS = true; rw [hP]; exact t3) hN hn
  refine ⟨n, v1, fun q hq m => ⟨fun hm => ?_, ?_⟩, fun pf Ep hpf hEp => ?_,
    fun n₀ l ds q h1 h2 h3 h4 =>
      leanVeir_at hcfg hP hv hcf he hF hM hOp hf hc n₀ l ds q h1 h2 h3 h4 n ⟨_, hn, rfl⟩, v2, v3⟩
  · exact enc_injective (evalS_det' hm
      (frontEval_at hcfg hP hv hcf he hF hM hOp hf hc hq n ⟨_, hn, rfl⟩))
  · rintro rfl
    exact frontEval_at hcfg hP hv hcf he hF hM hOp hf hc hq _ ⟨_, hn, rfl⟩
  · obtain ⟨m, hm, h2⟩ := key hT pf Ep hpf hEp
    obtain rfl := (v1 m).1 ⟨_, hm, rfl⟩
    exact h2

/-- **The compiler theorem whose premise is typing, with operations and numerals.** Every premise is a check on
the source `s`. `hf`, `hc` and `ht` read the source; `h`, `ho`, `hr` and `hi` run on the Metalean environment that
the front's generator builds from it (`hi`, the fragment, reads there the types of the operations and of the
instances). The numbers are fuel: too little makes a check fail, never succeed wrongly.

The program must declare `Nat.beq` and `Nat.sub`, also if it does not use them (`ho`), and `Bool` in its usual
form, also at `fb = false` (`hr`, `ht`). In `OutcomeO`, `front` and `veir` speak about the results of the front and
of the compiler if there are any, `veir` with its conditions on the emitted program, and `den` about the
structural models of the environment if there are any. -/
theorem typed_front_full_ops (fb : Bool) {A : STy} {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hr : k1EnvRun (fun r => bindsB r.1.B) 300 300 s = true)
    (hi : k1EnvRun (fun r => fragR fb A r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) (ht : declsOKB s = true) :
    ∃ (p : FrontProg) (hl : p.lps = List.nil) (ηs : Heads p.ζ),
      p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ FrontHyp p ∧
      p.B ``Nat = some (.ind ηs.N 0) ∧ p.B ``Bool = some (.ind ηs.B 0) ∧
      (Defeq p.E .nil p.t p.t (natM ηs.N) ↔ A = .nat) ∧
      (Defeq p.E .nil p.t p.t (natM ηs.N) → ∃ n, OutcomeO.{w} fb p hl ηs n) := by
  refine typed_front_full_ops_src fb hcfg ?_ hf hc ht
  unfold k1EnvCheck at h
  unfold k1EnvRun at ho hr hi
  split at h
  · rename_i r hgen
    rw [hgen] at ho hr hi
    exact ⟨r, machineSrc_of_checks r h, ho, hr, hi⟩
  · cases h

end Middle.Typed
