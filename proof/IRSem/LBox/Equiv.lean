import IRSem.LBox.Ref
import LcnfProof.LBEnv.BackApp
import LcnfProof.LBEnv.Fuel
import LcnfProof.LBEnv.Det
import LcnfProof.Sim.TargetP
import NaturalModel.LBEvalFuel.Complete
import NaturalModel.LBEvalFuel.MachineComplete
import NaturalModel.EraseSim2.StepEval
import LBBoundary.FullEval
import EraseProof.FirstOrder

/-!
# The relations between the semantics of λ□

Every proved relation between the reference semantics `Ref = LBEval defaultFlags`
(`IRSem/LBox/Ref.lean`) and the other λ□ semantics in use, each as a theorem that applies the
existing proof, with its direction, its flags and its side conditions. Names: `ref_to_X` (a
reference derivation gives an `X` result), `X_to_ref` (the converse), `X_iff_ref` (both).

| semantics | file | relation to `Ref` |
|---|---|---|
| `EEval defaultFlags` (all of `EWcbvEval.eval`) | `LBBoundary/FullEval.lean` | equivalence on the image of `emb` |
| `LBEvalP R defaultFlags` (axioms realized by `R`) | `LcnfProof/Sim/TargetP.lean` | `Ref ⊆ LBEvalP R` |
| `LBEvalN defaultFlags` (step-indexed) | `NaturalModel/EraseSim2/StepEval.lean` | equivalence (`∃ n`) |
| fuel evaluator | `NaturalModel/LBEvalFuel/Basic.lean` | equivalence (`∃ n`) |
| checked environment machine | `NaturalModel/LBEvalFuel/Machine.lean` | sound; complete on closed terms with closed bodies |
| `lbEvalM` (unchecked machine) | `NaturalModel/LBEvalFuel/Machine.lean` | sound on closed terms with closed bodies |
| `EvalEnv` (λ□env) | `LcnfProof/LBEnv/Semantics.lean` | `Ref → EvalEnv` up to `ReprG`, under closedness and `wfix` |
| `ApplyV` (λ□env application) | `LcnfProof/LBEnv/Semantics.lean` | `Ref` of an application → `ApplyV` up to `ReprG` |
| `LBEval` with unguarded fixpoints | `EraseProof/Target.lean` | none proved (a field of `LBoxSemGaps`) |
| `lbEvalFuelU` (unguarded fuel) | `LcnfProof/LBEnv/Fuel.lean` | sound for unguarded `LBEval` |
| `evalF`, `applyF` (λ□env fuel) | `LcnfProof/LBEnv/Fuel.lean` | sound for `EvalEnv`, `ApplyV` |

`LBEval` with unguarded fixpoints is related to `EvalEnv` (`unguarded_to_evalEnv`), not to `Ref`. The step
from `Ref` to `EvalEnv` on the eraser's output, without the Boolean conditions of
`ref_to_evalEnv`, is proved in `LcnfProof/PassB5/Bridge.lean` and is a field of `LBoxSemGaps`
here (`erasedToEnv`); `erasedToEnv_of_check` derives it from the Boolean conditions on the eraser's
output.
-/

open Lean Erasure EraseProof LcnfProof.LBEnv
open Metalean (Defeq)

namespace IRSem.LBox

variable {lenv : GlobalDeclarations}

/-! ## `EEval`: the full transcription of `EWcbvEval.eval` -/

/-- `Ref` and `EEval defaultFlags` agree on the image of `emb` (equivalence; no side condition). -/
theorem eeval_iff_ref {t : LBTerm} {w : Boundary.ETerm} :
    Boundary.EEval defaultFlags (Boundary.embEnv lenv) (Boundary.emb t) w ↔
      ∃ v, w = Boundary.emb v ∧ Ref lenv t v :=
  Boundary.eeval_emb_iff

/-- The direction used by the Rocq route. -/
theorem ref_to_eeval {t v : LBTerm} (h : Ref lenv t v) :
    Boundary.EEval defaultFlags (Boundary.embEnv lenv) (Boundary.emb t) (Boundary.emb v) :=
  Boundary.eeval_of_lbeval h

/-! ## `LBEvalP`: λ□ with realized axioms -/

/-- `Ref` is included in `LBEvalP R defaultFlags` for every realizer `R` (one direction; the
converse fails when a realized axiom is evaluated). -/
theorem ref_to_lbevalP (R : LcnfProof.Sim.Realizer) {t v : LBTerm} (h : Ref lenv t v) :
    LcnfProof.Sim.LBEvalP R defaultFlags lenv t v :=
  LcnfProof.Sim.LBEval.toP h

/-! ## `LBEvalN`: step-indexed evaluation -/

/-- `Ref` and the step-indexed relation agree (equivalence; `with_constructor_as_block = false`). -/
theorem lbevalN_iff_ref {t v : LBTerm} :
    (∃ n, NaturalModel.EraseSim2.LBEvalN defaultFlags lenv t v n) ↔ Ref lenv t v :=
  ⟨fun ⟨_, h⟩ => h.toEval, fun h => NaturalModel.EraseSim2.lbevalN_of_lbeval rfl h⟩

/-! ## Fuel interpreters at `defaultFlags` -/

/-- The fuel evaluator is sound and complete for `Ref` (equivalence; no side condition). -/
theorem lbEvalFuel_iff_ref {t v : LBTerm} :
    (∃ n, NaturalModel.LBEvalFuel.lbEvalFuel n lenv t = some v) ↔ Ref lenv t v :=
  ⟨fun ⟨_, h⟩ => NaturalModel.LBEvalFuel.lbEvalFuel_sound h,
    NaturalModel.LBEvalFuel.lbEvalFuel_complete⟩

/-- The checked environment machine is sound for `Ref` (no side condition: the machine checks
closedness itself). -/
theorem lbEvalEnv_to_ref {n : Nat} {t v : LBTerm}
    (h : NaturalModel.LBEvalFuel.lbEvalEnv n lenv t = some v) : Ref lenv t v :=
  NaturalModel.LBEvalFuel.lbEvalEnv_sound h

/-- The checked environment machine is complete for `Ref` on closed terms in an environment of
closed bodies. -/
theorem ref_to_lbEvalEnv {t v : LBTerm} (ht : closedn 0 t = true)
    (hb : NaturalModel.LBEvalFuel.bodiesClosedB lenv = true) (h : Ref lenv t v) :
    ∃ n, NaturalModel.LBEvalFuel.lbEvalEnv n lenv t = some v :=
  NaturalModel.LBEvalFuel.lbEvalEnv_complete ht hb h

/-- Equivalence of the checked machine and `Ref` on closed terms with closed bodies. -/
theorem lbEvalEnv_iff_ref {t v : LBTerm} (ht : closedn 0 t = true)
    (hb : NaturalModel.LBEvalFuel.bodiesClosedB lenv = true) :
    (∃ n, NaturalModel.LBEvalFuel.lbEvalEnv n lenv t = some v) ↔ Ref lenv t v :=
  ⟨fun ⟨_, h⟩ => lbEvalEnv_to_ref h, ref_to_lbEvalEnv ht hb⟩

/-- The unchecked machine is sound for `Ref` on closed terms with closed bodies. -/
theorem lbEvalM_to_ref {n : Nat} {t v : LBTerm}
    (hcl : NaturalModel.LBEvalFuel.BodiesClosed lenv) (ht : closedn 0 t = true)
    (h : NaturalModel.LBEvalFuel.lbEvalM n lenv t = some v) : Ref lenv t v :=
  NaturalModel.LBEvalFuel.lbEvalM_sound hcl ht h

/-! ## λ□env (`EvalEnv`, `ApplyV`) -/

/-- The Boolean conditions of `ref_to_evalEnv`: the term is closed and its fixpoints have enough
λs, the stored bodies are closed and their fixpoints have enough λs. -/
def envCheck (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  closedn 0 t && wfix t && NaturalModel.LBEvalFuel.bodiesClosedB lenv && lenvWfixB lenv

theorem bodiesClosedL_of_B (h : NaturalModel.LBEvalFuel.bodiesClosedB lenv = true) :
    BodiesClosedL lenv :=
  NaturalModel.LBEvalFuel.bodiesClosed_of_B h

theorem envCheck_spec {t : LBTerm} (h : envCheck lenv t = true) :
    closedn 0 t = true ∧ wfix t = true ∧ BodiesClosedL lenv ∧ LenvWfix lenv := by
  simp only [envCheck, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, bodiesClosedL_of_B h.1.2, lenvWfix_of_B h.2⟩

/-- `Ref` to λ□env (simulation, one direction): the result is represented (`ReprG`) by the λ□env
value. Side conditions: closed bodies, `LenvWfix`, closed term, `wfix`. -/
theorem ref_to_evalEnv (hcl : BodiesClosedL lenv) (hwl : LenvWfix lenv) {t v : LBTerm}
    (h : Ref lenv t v) (hc : closedn 0 t = true) (hw : wfix t = true) :
    ∃ rv, EvalEnv lenv [] t rv ∧ ReprG rv v :=
  lbox_env_correct_guarded hcl hwl h hc hw

/-- `Ref` to λ□env on first-order results: the λ□env value is first order, its read-back is the
result, and it is the only value representing the result. -/
theorem ref_to_evalEnv_fo (hcl : BodiesClosedL lenv) (hwl : LenvWfix lenv) {t v : LBTerm}
    (h : Ref lenv t v) (hc : closedn 0 t = true) (hw : wfix t = true) (hv : FOTerm v) :
    ∃ rv, EvalEnv lenv [] t rv ∧ FOVal rv ∧ rbE rv = v ∧ ∀ rv', Repr rv' v → rv' = rv :=
  lbox_env_correct_guarded_fo hcl hwl h hc hw hv

/-- `ref_to_evalEnv_fo` under `envCheck`. -/
theorem ref_to_evalEnv_checked {t v : LBTerm} (hk : envCheck lenv t = true) (h : Ref lenv t v)
    (hv : FOTerm v) : ∃ rv, EvalEnv lenv [] t rv ∧ FOVal rv ∧ rbE rv = v := by
  obtain ⟨hc, hw, hcl, hwl⟩ := envCheck_spec hk
  obtain ⟨rv, d, hf, hr, -⟩ := ref_to_evalEnv_fo hcl hwl h hc hw hv
  exact ⟨rv, d, hf, hr⟩

/-- `Ref` of an application to `ApplyV` (adequacy of application, `back_app_guarded`). -/
theorem ref_app_to_applyV (hcl : BodiesClosedL lenv) (hwl : LenvWfix lenv) {wf wx : EVal}
    {f x v : LBTerm} (hf : ReprG wf f) (hx : ReprG wx x) (h : Ref lenv (.app f x) v) :
    ∃ rv, ApplyV lenv wf wx rv ∧ ReprG rv v :=
  back_app_guarded hcl hwl hf hx h

/-- λ□env is deterministic. -/
theorem evalEnv_det {ρ : List EVal} {t : LBTerm} {v₁ v₂ : EVal} (h₁ : EvalEnv lenv ρ t v₁)
    (h₂ : EvalEnv lenv ρ t v₂) : v₁ = v₂ :=
  EvalEnv.det h₁ h₂

/-! ## The unguarded semantics and its interpreters (related to λ□env, not to `Ref`) -/

/-- `LBEval` with unguarded fixpoints to λ□env (pass A; one direction): closed bodies, closed term. -/
theorem unguarded_to_evalEnv (hcl : BodiesClosedL lenv) {t v : LBTerm}
    (h : LBEval unguardedFlags lenv t v) (hc : closedn 0 t = true) :
    ∃ rv, EvalEnv lenv [] t rv ∧ Repr rv v :=
  lbox_env_correct hcl h hc

/-- The same on first-order results. -/
theorem unguarded_to_evalEnv_fo (hcl : BodiesClosedL lenv) {t v : LBTerm}
    (h : LBEval unguardedFlags lenv t v) (hc : closedn 0 t = true) (hv : FOTerm v) :
    ∃ rv, EvalEnv lenv [] t rv ∧ FOVal rv ∧ rbE rv = v ∧ ∀ rv', Repr rv' v → rv' = rv :=
  lbox_env_correct_fo hcl h hc hv

/-- The unguarded fuel interpreter is sound for `LBEval` with unguarded fixpoints. -/
theorem lbEvalFuelU_to_unguarded {n : Nat} {t v : LBTerm} (h : lbEvalFuelU n lenv t = some v) :
    LBEval unguardedFlags lenv t v :=
  lbEvalFuelU_sound h

/-- The λ□env fuel interpreter is sound for `EvalEnv`. -/
theorem evalF_to_evalEnv {n : Nat} {ρ : List EVal} {t : LBTerm} {v : EVal}
    (h : evalF n lenv ρ t = some v) : EvalEnv lenv ρ t v :=
  evalF_sound h

/-- The λ□env application interpreter is sound for `ApplyV`. -/
theorem applyF_to_applyV {n : Nat} {vf va v : EVal} (h : applyF n lenv vf va = some v) :
    ApplyV lenv vf va v :=
  applyF_sound h

/-! ## The relations not proved here -/

/-- The step from `Ref` to λ□env on the output of the eraser, under the hypotheses of
`erase_correct` and nothing about the emitted program: a first-order result of `Ref` is the
read-back of a first-order λ□env value of the main term. Proved in
`proof/LcnfProof/PassB5/Bridge.lean` (`lbeval_to_evalEnv`); not proved here. -/
def ErasedToEnv : Prop :=
  ∀ {P decls : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {view : EnvView} {cfg : ErasureConfig} {lps : List Name} {e : Expr}
    {t : Metalean.Expr ζ lps.length 0} {lenv : GlobalDeclarations} {tb : LBTerm}
    {inl : List Kername} {w : LBTerm},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOK E B view cfg P →
    TrM E B lps .nil [] e t → (∃ T, E[.nil] ⊢ t : T) → collectDeps view cfg e = .ok decls →
    eraseEntry view cfg e = pure (.untyped lenv (some tb), inl) →
    Ref lenv tb w → FOTerm w → ∃ v, EvalEnv lenv [] tb v ∧ FOVal v ∧ rbE v = w

/-- **The open relations between λ□ semantics**: the guarded-to-unguarded lemma and the step from
`Ref` to λ□env on the eraser's output. -/
structure LBoxSemGaps : Prop where
  /-- `Ref` to `LBEval unguardedFlags` on first-order results. -/
  guardedToUnguarded : GuardedToUnguarded
  /-- `Ref` to λ□env on the eraser's output (`lbeval_to_evalEnv`). -/
  erasedToEnv : ErasedToEnv

/-- `ErasedToEnv` follows from `envCheck` on every output of the eraser (a statement about the
eraser alone). -/
theorem erasedToEnv_of_check
    (h : ∀ {P decls : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
      {view : EnvView} {cfg : ErasureConfig} {lps : List Name} {e : Expr}
      {t : Metalean.Expr ζ lps.length 0} {lenv : GlobalDeclarations} {tb : LBTerm}
      {inl : List Kername},
      ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOK E B view cfg P →
      TrM E B lps .nil [] e t → (∃ T, E[.nil] ⊢ t : T) → collectDeps view cfg e = .ok decls →
      eraseEntry view cfg e = pure (.untyped lenv (some tb), inl) → envCheck lenv tb = true) :
    ErasedToEnv := by
  intro P decls ζ E B view cfg lps e t lenv tb inl w henv hwf hview hpre he hty hfrag hrun hw hfo
  exact ref_to_evalEnv_checked (h henv hwf hview hpre he hty hfrag hrun) hw hfo

end IRSem.LBox
