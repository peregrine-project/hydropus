import Middle.LBoxWf.M9
import Middle.LBoxWf.NatChecks
import PureVeirTest.RtWitness
import PureVeirTest.MainBNonVacuity
import Asm.Nat.MachineInst
import Pipeline.NonVacuity
import Pipeline.Spec.Compose

/-!
# M1–M9 composed: `m4Pass` with `pre = post = WfLB`

Each of the nine λ□ passes M1–M9 preserves the well-formedness `WfLB` and simulates the strict
evaluation; this is its `LBoxStage_statement`.

* `m19` proves the conjunction `M19_statement` of the nine statements `M1_statement` …
  `M9_statement`.
* `m4Prog_stage19`: the composite `m4Prog n` satisfies `LBoxStage_statement`, by
  `lboxStage_comp`.
* `m4Pass n₀ : PassI LBoxN LBoxN` is the composite as a pass: compiler `lboxCompile n₀`,
  `pre = post = WfLB`, no Boolean check.

Counterpart: CertiRocq's `correct_rel_compose`, here over the λ□ passes; MetaRocq's
`Transform.compose`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof E2E.NatW E2E.NatE2E
open Pipeline Pipeline.Spec

namespace Middle.LBoxWf

/-- **The statements of M1–M9**: the conjunction of the nine pass statements. -/
def M19_statement : Prop :=
  M1_statement ∧ M2_statement ∧ M3_statement ∧ M4_statement ∧ M5_statement ∧ M6_statement ∧
    M7_statement ∧ M8_statement ∧ M9_statement

/-- **The nine λ□ passes satisfy their statements.** -/
theorem m19 : M19_statement := ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩

/-- `M_statement` as pinned is false (its last conjunct is). -/
theorem not_M_statement : ¬ M_statement := fun H => not_natChecks_of_wfLB H.2.2.2.2.2.2.2.2.2

/-- **The λ□ passes of `m4Prog` from M1–M9.** -/
theorem m4Prog_stage19 (H : M19_statement) (n : Nat) :
    LBoxStage_statement (Middle.M4.m4Prog n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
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

/-- **M1–M9 as a pass**: `lboxCompile n₀` (`m4Prog n₀`), `pre = post = WfLB`, no
Boolean check, the value relation the identity on numbers. -/
def m4Pass (n₀ : Nat) : PassI LBoxN LBoxN where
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
      exact (m4Prog_stage19 m19 n₀).1 p r hp hr
  correct := by
    intro p q n hp hq hv
    unfold lboxCompile at hq
    cases hr : Middle.M4.m4Prog n₀ p with
    | none => simp [hr] at hq
    | some r =>
      simp only [hr] at hq
      have e₀ := Except.ok.inj hq
      subst e₀
      obtain ⟨w, hw, e⟩ := (m4Prog_stage19 m19 n₀).2 p r (enc n) hp hr hv
      have e' := e n rfl
      subst e'
      exact ⟨n, hw, rfl⟩

/-- **The kernel front's pipeline up to λpure** with `m4Pass`. -/
def pipelineK19 (hK : K1_statement) (hB : B_statement) (hP : P_statement) (n₀ : Nat) :
    PassI LeanMN PureN :=
  (((k1Pass hK).comp (m4Pass n₀) fun _ h => h).comp (passBPass hB) fun _ h => h).comp
    (purePass hP) fun _ h => h

theorem pipelineK19_compile (hK : K1_statement) (hB : B_statement) (hP : P_statement) (n₀ : Nat)
    (p : FrontProg) : (pipelineK19 hK hB hP n₀).compile p = compileKD n₀ p := rfl

/-- **Lean to VeIR, kernel front, from K1, B, P and E**: IFACE's `lean_veir_correct_of` with the
λ□ passes proved (`m4Pass`). -/
theorem lean_veir_correct_of19 (hK : K1_statement) (hB : B_statement) (hP : P_statement)
    (hE : E_statement) : lean_veir_correct_statement := by
  intro p hF hnat n₀ l ds q hc hq hl n hv rt
  have hpre : (pipelineK19 hK hB hP n₀).pre p := ⟨hF, hnat⟩
  obtain ⟨m, hm, hR⟩ := (pipelineK19 hK hB hP n₀).correct hpre hc hv
  have hwf : WfPure ds := (pipelineK19 hK hB hP n₀).wf hpre hc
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

/-! ## Non-vacuity -/

end Middle.LBoxWf
