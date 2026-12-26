import LeanToLambdaBox.Nested.Sound
import LeanToLambdaBox.Nested.Convert

/-!
# The validated pass

`elimBlockChecked` runs `elimBlock` and then decides the open steps `ElimSpec` and the input
conditions `InputOK` on the result (translation validation); it fails when either does not hold.
Its soundness theorem `elimBlockChecked_sound` therefore has no hypothesis besides success: the
correspondence `BlockCorr` follows from `blockCorr_of_spec`, i.e. the constructor and recursor
components are derived from `restore_sigma`, not checked by a restore computation. The same for
`nestElimChecked`, the pass on the exported environment.
-/

namespace LeanToLambdaBox.Nested

open Lean (Name)

/-- `elimBlock` followed by the decision of `ElimSpec` and `InputOK`. -/
def elimBlockChecked (env : XEnv) (main : Name) : Except String NestOut := do
  let out ← elimBlock env main
  if decide (ElimSpec env main out) then
    if decide (InputOK env main out) then pure out
    else throw "nested elimination: input conditions (InputOK) fail"
  else throw "nested elimination: validation of the algorithm (ElimSpec) fails"

theorem elimBlockChecked_spec {env : XEnv} {main : Name} {out : NestOut}
    (h : elimBlockChecked env main = .ok out) :
    elimBlock env main = .ok out ∧ ElimSpec env main out ∧ InputOK env main out := by
  unfold elimBlockChecked at h
  rcases he : elimBlock env main with e | o
  · rw [he] at h; cases h
  · rw [he] at h
    simp only [bind, Except.bind] at h
    by_cases h1 : ElimSpec env main o
    · by_cases h2 : InputOK env main o
      · simp only [h1, h2, decide_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        subst h; exact ⟨rfl, h1, h2⟩
      · simp [h1, h2, throw, throwThe, MonadExceptOf.throw] at h
    · simp [h1, throw, throwThe, MonadExceptOf.throw] at h

/-- **Soundness of the validated σ on blocks**: no open hypothesis. -/
theorem elimBlockChecked_sound {env : XEnv} {main : Name} {out : NestOut}
    (h : elimBlockChecked env main = .ok out) : BlockCorr env main out :=
  let ⟨_, hs, hi⟩ := elimBlockChecked_spec h
  blockCorr_of_spec env main out hs hi

/-- The validated pass on the exported environment. -/
def nestElimChecked (view : Erasure.EnvView) (main : Name) :
    Except Erasure.EraseError (XEnv × NestOut) :=
  match gather view main >>= fun env => (elimBlockChecked env main).map (env, ·) with
  | .ok r => .ok r
  | .error msg => .error (.failed s!"nestElim: {msg}")

/-- **`nestElim_sound` restricted to blocks**, for the validated pass: the gathered environment
`env` and the output satisfy the block correspondence. -/
theorem nestElimChecked_sound {view : Erasure.EnvView} {main : Name} {env : XEnv}
    {out : NestOut} (h : nestElimChecked view main = .ok (env, out)) :
    gather view main = .ok env ∧ BlockCorr env main out := by
  unfold nestElimChecked at h
  rcases hg : gather view main with e | env0
  · rw [hg] at h; cases h
  · rw [hg] at h
    simp only [bind, Except.bind] at h
    rcases hc : elimBlockChecked env0 main with e | o
    · rw [hc] at h; cases h
    · rw [hc] at h
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, elimBlockChecked_sound hc⟩

end LeanToLambdaBox.Nested
