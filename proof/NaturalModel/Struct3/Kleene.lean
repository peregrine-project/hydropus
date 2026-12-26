import NaturalModel.Struct3.AsmStruct
import NaturalModel.RealFund

/-!
# Kleene realizability over λ□

`kleene ρ : RealizerAlg LBTerm` for MetaRocq's weak call-by-value evaluation of λ□ at the flags
and global environment of `ρ` (`Real.Ev ρ`): an element of a universe is realised by `□`; a
dependent function `g` is realised by a closed final value `v` such that, for every closed final
`vx` realising an argument `x`, the application `v vx` evaluates and every result is a closed
final value realising `g x` (`CompR`).
-/

namespace NaturalModel.Struct3

open EraseProof NaturalModel.SetModel.Real

universe u

variable (ρ : RParams)

/-- A closed final value. -/
def Val (v : LBTerm) : Prop := Final ρ v ∧ closedn 0 v = true

/-- `t` evaluates, and every result is a closed final value satisfying `R`. -/
def CompR (R : LBTerm → Prop) (t : LBTerm) : Prop :=
  (∃ w, Ev ρ t w) ∧ ∀ w, Ev ρ t w → Val ρ w ∧ R w

/-- **Kleene realizability** for weak call-by-value λ□. -/
def kleene : RealizerAlg.{u} LBTerm where
  univR v := v = .box
  piR RA RB g v := Val ρ v ∧ ∀ x vx, Val ρ vx → RA x vx → CompR ρ (RB x (g x)) (.app v vx)

theorem val_box : Val ρ .box := ⟨final_box ρ, rfl⟩

theorem compR_val {R : LBTerm → Prop} {v : LBTerm} (hv : Val ρ v) (h : R v) : CompR ρ R v :=
  ⟨⟨v, hv.1.1⟩, fun w hw => (hv.1.2 w hw) ▸ ⟨hv, h⟩⟩

theorem compR_mono {R R' : LBTerm → Prop} {t : LBTerm} (h : ∀ w, R w → R' w) (c : CompR ρ R t) :
    CompR ρ R' t :=
  ⟨c.1, fun w hw => ⟨(c.2 w hw).1, h w (c.2 w hw).2⟩⟩

/-- Application: if `F` and `A` evaluate, every pair of results gives a computation of `R`, then
`F A` computes `R`. -/
theorem compR_app {F A : LBTerm} {R : LBTerm → Prop} (hF : ∃ w, Ev ρ F w) (hA : ∃ w, Ev ρ A w)
    (h : ∀ wf wa, Ev ρ F wf → Ev ρ A wa → CompR ρ R (.app wf wa)) : CompR ρ R (.app F A) := by
  have H : EvalHyps ρ := evalHyps_holds (ρ := ρ)
  obtain ⟨wf, hf⟩ := hF
  obtain ⟨wa, ha⟩ := hA
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := (h wf wa hf ha).1
    exact ⟨r, (H.appSplit _ _ _).2 ⟨wf, wa, hf, ha, hr⟩⟩
  · obtain ⟨wf', wa', hf', ha', hr'⟩ := (H.appSplit _ _ _).1 hr
    exact (h wf' wa' hf' ha').2 r hr'

end NaturalModel.Struct3
