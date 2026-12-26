import Middle.ComposeK.Iface15.ChainC
import Middle.Typed.Infer
import EraseProof.Machine.Iface2.MachineEnvNV
import EraseProof.Machine.Iface8.NatLev
import EraseProof.Machine.Iface15.BranchLevel
import EraseProof.BErase.CtorInv
import MetaleanExt.StructSemantics.EnvModel

/-!
# The compiler theorem without the premise of evaluation

`leanVeir_of_front` asks an evaluation of the source, `LeanMN.Eval p n`. For a front source in the
fragment of `Frag.lean` the value exists:

* `subjRed_of_src`: subject reduction of `SrcEvalMA` from the source-side bundle `MachineSrc`. The proof in
  the tree goes through `MachineEnv`, whose λ□ part is supplied by a fixed small environment (`lenvS`);
* `defeq_of_evalN`: a term that evaluates to the literal `n` is convertible to the numeral `n`;
* `natLitM_inj`: convertible numerals are equal;
* `typed_front`: **the value `n` exists and is unique, the compiled program returns `n`, the term is
  convertible to the numeral `n`, and has its value in every structural model of the environment**.

Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`), which has a premise of
evaluation too; MetaRocq's `erase_correct_firstorder` takes typing and normalisation.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)
open Middle.ComposeK.Iface15
open Middle.ComposeK.Iface9 (frontEndB)
open EraseProof.Machine.Iface15 (natM)
open Metalean (Defeq EnvWF)

namespace Middle.Typed

universe w

/-! ## Subject reduction from the source side -/

/-- A λ□ environment with the block of `Bool` and the axioms that `MachineLenv` asks. -/
def lenvS : GlobalDeclarations :=
  [(toKername ``Nat.add, .constantDecl ⟨none⟩), (toKername ``Nat.shiftLeft, .constantDecl ⟨none⟩),
   (toKername ``Nat.beq, .constantDecl ⟨none⟩), (toKername ``Nat.sub, .constantDecl ⟨none⟩),
   (boolInd.mutualBlockName, .inductiveDecl { npars := 0, bodies :=
      [{ name := "Bool", propositional := false, ctors := [⟨"false", 0⟩, ⟨"true", 0⟩], projs := [] }] })]

theorem lenvS_check : Iface2.lenvCheckB lenvS = true := by decide +kernel
theorem lenvS_ax : Iface2.axOkB lenvS = true := by decide +kernel

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv}

/-- **Subject reduction from `MachineSrc`**, for environments whose `Bool` has the usual shape. -/
theorem subjRed_of_src (S : MachineSrc E B lps σ) (hB : Iface2.boolIndB σ.decls lenvS = true)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) : SubjRedMA E B lps σ :=
  subjRedMA_holds (MachineEnv.of S (Iface2.machineLenv_of_check lenvS_check
    (Iface2.resDeps_of_B lenvS_ax S.boolDecl (Iface2.erasesInd_bool_of_B rfl hB S.boolNP))))
    (natLitSound_of S.natBinds) henv hE hsub

/-! ## Numerals -/

/-- The translation of a literal is a numeral of the block bound to `Nat`. -/
theorem trM_lit_nat {k : Nat} {t : Metalean.Expr ζ lps.length 0} {ηN : Metalean.Head ζ (.inductive natSig)}
    (hN : B ``Nat = some (.ind ηN 0)) (h : TrM E B lps .nil List.nil (.lit (.natVal k)) t) :
    t = natLitM ηN k := by
  generalize hx : Lean.Expr.lit (.natVal k) = x at h
  cases h with
  | lit h0 _ _ => cases hx; rw [hN] at h0; cases h0; rfl
  | special =>
    have h := congrArg Lean.Expr.getAppFn hx
    rw [EraseProof.Nest.getAppFn_mkAppN_const'] at h
    cases h
  | _ => cases hx

/-- **Evaluation to a literal implies conversion to the numeral.** -/
theorem defeq_of_evalN (sr : SubjRedMA E B lps σ) {ηN : Metalean.Head ζ (.inductive natSig)}
    (hN : B ``Nat = some (.ind ηN 0)) {e : Lean.Expr} {t T : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil e t) (ht : Defeq E .nil t t T) {n : Nat}
    (h : SrcEvalMA σ (SrcConv E B lps) e (.lit (.natVal n))) :
    Defeq E .nil t (natLitM ηN n) T := by
  obtain ⟨t', ht', hd⟩ := sr he ht h
  rwa [trM_lit_nat hN ht'] at hd

/-- **Convertible numerals are equal.** -/
theorem natLitM_inj {ℓ : Nat} (hE : EnvWF E) {ηN : Metalean.Head ζ (.inductive natSig)}
    (hl : (E.get ηN).block.level{(![] : Fin natSig.nlevels → Metalean.Level ℓ)} ≠ .zero) :
    ∀ {k m : Nat} {T : Metalean.Expr ζ ℓ 0}, Defeq E .nil (natLitM ηN k) (natLitM ηN m) T → k = m := by
  have hr : Metalean.Level.rel
      (E.get ηN).block.level{(![] : Fin natSig.nlevels → Metalean.Level ℓ)} = true := by
    simpa using hl
  have hs : ∀ d, ¬ (E.get ηN).block.IsStructure 0 d := fun d h =>
    absurd ((h.ctor_unique 0).trans (h.ctor_unique 1).symm) (by decide)
  intro k
  induction k with
  | zero =>
    intro m T h
    cases m with
    | zero => rfl
    | succ m => exact absurd (EraseProof.CtorInv.Defeq.ctor_model_idx_eq hE .nil hr (hs _) h) (by decide)
  | succ k ih =>
    intro m T h
    cases m with
    | zero => exact absurd (EraseProof.CtorInv.Defeq.ctor_model_idx_eq hE .nil hr (hs _) h) (by decide)
    | succ m =>
      obtain ⟨T', hT⟩ := (EraseProof.CtorInv.Defeq.ctor_model_inv hE .nil hr (hs _) h).2 (0 : Fin 1)
      exact congrArg Nat.succ (ih hT)

/-! ## The theorem -/

/-- **The fragment check of a front source** (a kernel evaluation): `Nat.rec` is declared as in Lean, the
program has the simple type `Nat`, `Bool` has the usual shape. -/
def typedFrontB (s : FrontSrc) : Bool :=
  typedB (evalEnvOf s.view s.cfg s.P) s.e && Iface2.boolIndB s.P lenvS

open Metalean.StructSemantics in
/-- **A front program that evaluates to `n`**: `n` is its only value, the only numeral it is convertible
to, and its value in every structural model of the environment. -/
theorem value_at {p : FrontProg} {ηN : Metalean.Head p.ζ (.inductive natSig)} (hF : FrontHyp p)
    (hM : MachineSrc p.E p.B p.lps p.σ) (hB : Iface2.boolIndB p.σ.decls lenvS = true)
    (hN : p.B ``Nat = some (.ind ηN 0)) {n : Nat}
    (hn : SrcEvalMA p.σ (SrcConv p.E p.B p.lps) p.e (.lit (.natVal n))) :
    (∀ m, LeanMN.Eval p m ↔ m = n) ∧
      (∀ T, Defeq p.E .nil p.t p.t T → ∀ m, Defeq p.E .nil p.t (natLitM ηN m) T ↔ m = n) ∧
      ∀ (M : StructModel.{w}) (Q : QuotModel M) (Ind : IndInterp M) (H : HeadSem p.ζ M),
        Models Q Ind p.E H → ∀ ν, den p.E M H ν .nil p.t Fin.elim0 =
          den p.E M H ν .nil (natLitM ηN n) Fin.elim0 := by
  have sr : SubjRedMA p.E p.B p.lps p.σ :=
    subjRed_of_src hM hB hF.henv hF.hwf (fun _ h => CasesWhred.findDecl_of_nodup (hF.henv.fresh) h)
  have hlev := Iface8.natLev_of_src hM (lps' := p.lps) ηN hN
  have hE := hF.hwf
  obtain ⟨T, hT⟩ := hF.hty
  have hconv : ∀ T, Defeq p.E .nil p.t p.t T → Defeq p.E .nil p.t (natLitM ηN n) T :=
    fun T hT => defeq_of_evalN sr hN hF.he hT hn
  refine ⟨fun m => ⟨?_, ?_⟩, fun T hT m => ⟨fun h => ?_, ?_⟩, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    exact natLitM_inj hE hlev ((defeq_of_evalN sr hN hF.he hT hv).symm.trans (hconv T hT))
  · rintro rfl
    exact ⟨_, hn, rfl⟩
  · exact natLitM_inj hE hlev (h.symm.trans (hconv T hT))
  · rintro rfl
    exact hconv T hT
  · intro M Q Ind H hMod ν
    exact (hMod.soundness hE ν (hconv T hT) .nil Fin.elim0 trivial).1

open Metalean.StructSemantics in
/-- **From Lean to VeIR for a program of a simply typed fragment, without a premise of evaluation.**

Hypotheses on the front source `s`, all decided by evaluation in the kernel. The first five are those of
`leanVeir_of_front`: the configuration is `cfgK` (`hcfg`); the environment type checks and declares `Nat`, `Bool`
and the kernel's operations on `Nat` as in Lean (`h`); `Nat.beq` and `Nat.sub` have their usual types (`ho`);
the conditions on the declarations hold (`hf`); the declarations that the main term uses pass the checks of
the correctness proof of erasure (`hc`). The last one, `ht`: `Nat.rec` is declared as in Lean, `Bool` has its usual
shape, and the main term is in the fragment, with the simple type `Nat`.

Conclusion: there are a typed program `p` with the data of `s` and a number `n` such that
* Lean evaluates `p` to `n` and to no other number;
* whenever compiler and emitter succeed on `p`, the start memory lies below `2 ^ 64` and the parsed module is
  validated, then for every runtime the VeIR run returns a representation of `n`, or the model of the run
  fails at every fuel;
* `n` is the only numeral to which the term of `p` is convertible;
* in every structural model of the environment the term of `p` has the value of the numeral `n`. -/
theorem typed_front {s : FrontSrc} (hcfg : s.cfg = cfgK) (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) (ht : typedFrontB s = true) :
    ∃ (p : FrontProg) (ηN : Metalean.Head p.ζ (.inductive natSig)) (n : Nat),
      p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧ FrontHyp p ∧
      p.B ``Nat = some (.ind ηN 0) ∧
      (∀ m, LeanMN.Eval p m ↔ m = n) ∧
      (∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
        compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
        ∀ rt, VeirNum rt l ds q n) ∧
      (∀ T, Defeq p.E .nil p.t p.t T → ∀ m, Defeq p.E .nil p.t (natLitM ηN m) T ↔ m = n) ∧
      ∀ (M : StructModel.{w})(Q : QuotModel M) (Ind : IndInterp M) (H : HeadSem p.ζ M),
        Models Q Ind p.E H → ∀ ν, den p.E M H ν .nil p.t Fin.elim0 =
          den p.E M H ν .nil (natLitM ηN n) Fin.elim0 := by
  obtain ⟨p, hP, hv, hcf, hl, he, hF, hM, hOp⟩ := frontHyp_machineSrc_op_of_check h ho
  simp only [typedFrontB, Bool.and_eq_true] at ht
  obtain ⟨ηN, o₀, o₁, hN, -, -⟩ := id hM.natBinds
  have hσ : p.σ = evalEnvOf s.view s.cfg s.P := by
    show evalEnvOf p.view p.cfg p.P = _
    rw [hv, hcf, hP]
  have hB : Iface2.boolIndB p.σ.decls lenvS = true := by
    show Iface2.boolIndB p.P lenvS = true
    rw [hP]; exact ht.2
  obtain ⟨n, hn⟩ := eval_of_typedB (σ := p.σ) (e := p.e) hM.boolDecl (by rw [hσ, he]; exact ht.1)
    (SrcConv p.E p.B p.lps)
  obtain ⟨h1, h2, h3⟩ := value_at.{w} hF hM hB hN hn
  exact ⟨p, ηN, n, hP, hv, hcf, hl, he, hF, hN, h1, fun n₀ l ds q h1 h2 h3 h4 =>
    leanVeir_at hcfg hP hv hcf he hF hM hOp hf hc n₀ l ds q h1 h2 h3 h4 n ⟨_, hn, rfl⟩, h2, h3⟩

end Middle.Typed
