import Pipeline.Spec.Statements

/-!
# λ□ stages compose

A λ□ stage (`LBoxStage_statement f`) preserves the well-formedness `WfLB` and the strict evaluation
to number encodings. `lboxStage_comp`: when two partial functions on λ□ programs are stages, so is
their composite.

Counterpart: CertiRocq's `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) is
composed in the same way from CertiRocq's `correct_rel` theorems of the passes.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof E2E.NatW E2E.NatE2E

namespace Pipeline.Spec

/-! ## λ□ stages compose -/

theorem lboxStage_comp {f g : LProg → Option LProg} (hf : LBoxStage_statement f)
    (hg : LBoxStage_statement g) : LBoxStage_statement fun p => (f p).bind g := by
  refine ⟨fun p r hp h => ?_, fun p r w hp h hw => ?_⟩
  · obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp h
    exact hg.1 q r (hf.1 p q hp hq) hr
  · obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w₁, hw₁, e₁⟩ := hf.2 p q w hp hq hw
    obtain ⟨w₂, hw₂, e₂⟩ := hg.2 q r w₁ (hf.1 p q hp hq) hr hw₁
    exact ⟨w₂, hw₂, fun n hn => e₂ n (e₁ n hn)⟩

/-- **The λ□ passes of `m4Prog` from the statements M1–M9.** -/
theorem m4Prog_stage (H : M_statement) (n : Nat) : LBoxStage_statement (Middle.M4.m4Prog n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := H
  have S := lboxStage_comp (lboxStage_comp (lboxStage_comp (lboxStage_comp (lboxStage_comp
    (lboxStage_comp (lboxStage_comp (lboxStage_comp (lboxStage_comp (lboxStage_comp
      h1 (h2 n)) h3) h4) (h2 n)) h5) h6) h7) h8) h9) (h2 n)
  have e : Middle.M4.m4Prog n = fun p =>
      ((((((((((((fun p => some (Middle.PG.recProg p)) p).bind fun p => some (Middle.shrIter {} n p)).bind
        fun p => some (Middle.PG.alProg p)).bind fun p => some (Middle.PG.cfProg p)).bind
        fun p => some (Middle.shrIter {} n p)).bind fun p => some (Middle.PG.cseProg p)).bind
        fun p => some (Middle.PG.deargProg p)).bind fun p => some (Middle.PG.cidProg p)).bind
        fun p => some (Middle.PG.liftProg p)).bind
        (Middle.LBoxNat.dpProgK Middle.LBoxNat.natKeep)).bind
        fun p => some (Middle.shrIter {} n p)) := by
    funext p
    simp only [Middle.M4.m4Prog, Middle.PG.pgProg, Option.bind_some]
    cases Middle.LBoxNat.dpProgK Middle.LBoxNat.natKeep _ <;> rfl
  rw [e]
  exact S

/-! ## The passes -/

/-- **K1** as a pass with invariants. -/
def k1Pass (H : K1_statement) : PassI LeanMN LBoxN where
  Err := EraseError
  compile := frontM
  pre p := FrontHyp p ∧ p.cfg.nat = .machine
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq => (H.2.2.2 _ _ hp.1 hp.2 hq).1
  correct := fun {p q n} hp hq hv => ⟨n, (H.2.2.2 p q hp.1 hp.2 hq).2 n hv, rfl⟩

/-- **M1–M9** as a pass with invariants. -/
def lboxPass (H : M_statement) (n₀ : Nat) : PassI LBoxN LBoxN where
  Err := Unit
  compile := lboxCompile n₀
  pre := WfLB
  post := WfLB
  Rel _ n m := m = n
  wf := by
    intro p q hp hq
    unfold lboxCompile at hq
    cases hr : Middle.M4.m4Prog n₀ p with
    | none => simp [hr] at hq
    | some r =>
      simp only [hr] at hq
      have e₀ := Except.ok.inj hq
      subst e₀
      exact (m4Prog_stage H n₀).1 p r hp hr
  correct := by
    intro p q n hp hq hv
    unfold lboxCompile at hq
    cases hr : Middle.M4.m4Prog n₀ p with
    | none => simp [hr] at hq
    | some r =>
      simp only [hr] at hq
      have e₀ := Except.ok.inj hq
      subst e₀
      obtain ⟨w, hw, e⟩ := (m4Prog_stage H n₀).2 p r (enc n) hp hr hv
      have e' := e n rfl
      subst e'
      exact ⟨n, hw, rfl⟩

/-- **B** as a pass with invariants. -/
def passBPass (H : B_statement) : PassI LBoxN PureN where
  Err := LcnfProof.PassB.PassBError
  compile := passBCompile
  pre := WfLB
  post := WfPure
  Rel _ n m := m = n
  wf := by
    intro p ds hp hq
    unfold passBCompile at hq
    rcases ho : LcnfProof.PassB.N.passBOut p.1 p.2 with e | out
    · simp [ho, Except.map] at hq
    · rw [ho] at hq
      cases hq
      exact H.1 p out hp ho
  correct := by
    intro p ds n hp hq hv
    unfold passBCompile at hq
    rcases ho : LcnfProof.PassB.N.passBOut p.1 p.2 with e | out
    · simp [ho, Except.map] at hq
    · rw [ho] at hq
      cases hq
      exact ⟨n, H.2 p out n hp ho hv, rfl⟩

/-- **P1–P5** as a pass with invariants (correctness: `Middle.M4.pureM4`). -/
def purePass (H : P_statement) : PassI PureN PureN where
  Err := Empty
  compile := pureCompile
  pre := WfPure
  post := WfPure
  Rel _ n m := m = n
  wf := by
    intro ds ds' hp hq
    cases hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := H
    exact h5 _ (h4 _ (h3 _ (h2 _ (h1 _ hp))))
  correct := by
    intro ds ds' n _ hq hv
    cases hq
    obtain ⟨w, hw, hR⟩ := Middle.M4.pureM4.correct (Middle.M4.pureM4_check ds)
      (Middle.M4.pureM4_compile ds) (show PureNL.Eval ds (.num n) from hv)
    have e := (Middle.M4.pureM4_rel hR).num
    subst e
    exact ⟨n, hw, rfl⟩

/-- **The kernel front's pipeline up to λpure**, `K1 ≫ M1–M9 ≫ B ≫ P1–P5`, by `PassI.comp`. -/
def pipelineK (hK : K1_statement) (hM : M_statement) (hB : B_statement) (hP : P_statement)
    (n₀ : Nat) : PassI LeanMN PureN :=
  (((k1Pass hK).comp (lboxPass hM n₀) fun _ h => h).comp (passBPass hB) fun _ h => h).comp
    (purePass hP) fun _ h => h

theorem pipelineK_compile (hK : K1_statement) (hM : M_statement) (hB : B_statement)
    (hP : P_statement) (n₀ : Nat) (p : FrontProg) :
    (pipelineK hK hM hB hP n₀).compile p = compileKD n₀ p := rfl

/-! ## The composed theorem -/

/-- **Lean to VeIR, kernel front, from the pass statements** (`correct_rel_compose`, then the
emitter). -/
theorem lean_veir_correct_of (hK : K1_statement) (hM : M_statement) (hB : B_statement)
    (hP : P_statement) (hE : E_statement) : lean_veir_correct_statement := by
  intro p hF hnat n₀ l ds q hc hq hl n hv rt
  have hpre : (pipelineK hK hM hB hP n₀).pre p := ⟨hF, hnat⟩
  obtain ⟨m, hm, hR⟩ := (pipelineK hK hM hB hP n₀).correct hpre hc hv
  have hwf : WfPure ds := (pipelineK hK hM hB hP n₀).wf hpre hc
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

end Pipeline.Spec
