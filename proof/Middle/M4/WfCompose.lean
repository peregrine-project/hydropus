import Middle.M4.WfChain

/-!
# The kernel front's pipeline with the corrected P1–P5

The statement that each of P1–P5 preserves `WfPure` is false (`Middle.M4.WfCex.not_P_statement`).
`pipelineKC` composes `K1 ≫ M1–M9 ≫ B` with the corrected P1–P5 (precondition: `WfPure` and the
decidable conditions `PureChainConds` of the passes). Pass B's postcondition is `WfPure` only,
so `passCompOn` carries the conditions on the intermediate program in the precondition of the
composite: the source satisfies `FrontHyp`, the front's configuration is `.machine`, and every
λpure program that `K1 ≫ M1–M9 ≫ B` produces from it satisfies `PureChainConds`.
`lean_veir_correct_ofC` gives the correctness of the pipeline to VeIR from the statements of `K1`,
`M`, `B`, `E` and that condition.

Counterpart: CertiRocq composes its passes by `correct_rel_compose`
(`LambdaANF/toplevel_theorems.v:901`), each pass's precondition implied by the previous pass's
postcondition; MetaRocq's `Transform.compose` takes the same implication as an argument.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof E2E.NatW E2E.NatE2E
open Pipeline Pipeline.Spec

namespace Middle.M4

open Middle.Known.Wf Middle.Uncurry.Wf Middle.Dead.Wf Middle.Glob.Wf

universe u₁ v₁ u₂ v₂ u₃ v₃

/-- `A` with the condition `C` on its successful outputs added to its pre- and postcondition. -/
def passWithOut {L₁ : Lang.{u₁, v₁}} {L₂ : Lang.{u₂, v₂}} (A : PassI L₁ L₂)
    (C : L₂.Prog → Prop) : PassI L₁ L₂ where
  Err := A.Err
  compile := A.compile
  pre p := A.pre p ∧ ∀ q, A.compile p = .ok q → C q
  post q := A.post q ∧ C q
  Rel := A.Rel
  wf := fun hp hq => ⟨A.wf hp.1 hq, hp.2 _ hq⟩
  correct := fun hp hq hv => A.correct hp.1 hq hv

/-- **The composite with a condition on the intermediate program** (`correct_rel_compose`): the
postcondition of `A` and `C` imply the precondition of `B`. -/
def passCompOn {L₁ : Lang.{u₁, v₁}} {L₂ : Lang.{u₂, v₂}} {L₃ : Lang.{u₃, v₃}}
    (A : PassI L₁ L₂) (B : PassI L₂ L₃) (C : L₂.Prog → Prop)
    (h : ∀ q, A.post q → C q → B.pre q) : PassI L₁ L₃ :=
  (passWithOut A C).comp B fun q hq => h q hq.1 hq.2

/-- The conditions of the passes besides `WfPure`. -/
def PureChainConds (ds : Array (Decl .impure)) : Prop :=
  noSelfCallDs ds = true ∧ noStoreDs ds = true ∧
  noBadCallDs (d1 ds) = true ∧ noStoreDs (d1 ds) = true ∧
  Uncurry.stabOfP PB true (d2 ds) = List.nil ∧ noBadCallDs (d2 ds) = true ∧
    noStoreDs (d2 ds) = true ∧
  deadOKDs (d3 ds) = true ∧ noStoreDs (d3 ds) = true ∧
  constObjDs (d4 ds) = true ∧ arityGDs (d4 ds) = true ∧ noIncDs (d4 ds) = true ∧
    noStoreDs (d4 ds) = true

theorem pureChainPre_iff (ds : Array (Decl .impure)) :
    PureChainPre ds ↔ WfPure ds ∧ PureChainConds ds := Iff.rfl

/-- `K1 ≫ M1–M9 ≫ B` (the passes before P1–P5). -/
def pipelineKB (hK : K1_statement) (hM : M_statement) (hB : B_statement) (n₀ : Nat) :
    PassI LeanMN PureN :=
  ((k1Pass hK).comp (lboxPass hM n₀) fun _ h => h).comp (passBPass hB) fun _ h => h

/-- **The kernel front's pipeline up to λpure with the corrected P1–P5.** -/
def pipelineKC (hK : K1_statement) (hM : M_statement) (hB : B_statement) (n₀ : Nat) :
    PassI LeanMN PureN :=
  passCompOn (pipelineKB hK hM hB n₀) purePassC PureChainConds fun _ h hc => ⟨h, hc⟩

theorem pipelineKC_compile (hK : K1_statement) (hM : M_statement) (hB : B_statement)
    (n₀ : Nat) (p : FrontProg) : (pipelineKC hK hM hB n₀).compile p = compileKD n₀ p := rfl

/-- The λpure program of the passes before P1–P5. -/
def compileKB (n : Nat) (p : FrontProg) :
    Except ((EraseError ⊕ Unit) ⊕ LcnfProof.PassB.PassBError) (Array (Decl .impure)) :=
  compileComp (compileComp frontM (lboxCompile n)) passBCompile p

theorem pipelineKB_compile (hK : K1_statement) (hM : M_statement) (hB : B_statement)
    (n₀ : Nat) (p : FrontProg) : (pipelineKB hK hM hB n₀).compile p = compileKB n₀ p := rfl

/-- **Lean to VeIR, kernel front, with the corrected P1–P5**: correctness for the programs whose
λpure program after pass B satisfies the conditions of P1–P5, from the statements of K1, M, B
and E. -/
theorem lean_veir_correct_ofC (hK : K1_statement) (hM : M_statement) (hB : B_statement)
    (hE : E_statement) (p : FrontProg) (hF : FrontHyp p) (hnat : p.cfg.nat = .machine)
    (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN)
    (hcond : ∀ ds', compileKB n₀ p = .ok ds' → PureChainConds ds')
    (hc : compileKD n₀ p = .ok ds) (hq : emitCompileN ds = .ok q) (hl : EmitRes l q)
    (n : Nat) (hv : LeanMN.Eval p n) (rt : LeanRt) :
    VeirNum rt l ds q n := by
  have hpre : (pipelineKC hK hM hB n₀).pre p := ⟨⟨hF, hnat⟩, hcond⟩
  obtain ⟨m, hm, hR⟩ := (pipelineKC hK hM hB n₀).correct hpre hc hv
  have hwf : WfPure ds := (pipelineKC hK hM hB n₀).wf hpre hc
  have e : m = n := by
    obtain ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩ := hR
    exact e₄.trans (e₃.trans (e₂.trans e₁))
  subst e
  have hchk : emitCheckN l ds = true := hE l ds q hwf hq hl
  rcases (emitNR rt l).correct (p := ds) (q := q) (v := .num m) hchk hq hm with
    ⟨r, hr, hER⟩ | hF'
  · obtain ⟨d, rty, hs, rv, h1, h2⟩ := hER
    exact .inl ⟨r, hr, d, rty, hs, rv, h1, by simpa [tv] using h2⟩
  · exact .inr hF'

end Middle.M4
