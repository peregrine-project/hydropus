import Hydropus.CompleteRun

/-!
# Runs of `compileOwn`

The compiler reads a prepared source (`Middle.Inline.Hyd.Prep`): some definitions have another value there. `compileOwn` (`Hydropus/Guaranteed.lean`) takes
the declarations of the model from Lean's environment as they are: where a prepared value has another λ□ program, the class refuses.
-/

set_option autoImplicit false

open Lean Erasure EraseProof
open Middle.FrontProg.Closed NaturalModel.E4.Gen.Mach

namespace Hydropus

/-- Runs `compileOwn` on the constant `x`. The answer is the refusal, or none. -/
def runOwn (x : Name) : Elab.TermElabM (Option String) := do
  try discard <| GenMachTest.progM x GenMachTest.cfgM catch _ => pure ()
  let u := (← sourceOf {} (.const x .nil)).toUserSource
  let base := EnvView.ofEnvironment (← getEnv)
  let t₀ ← IO.monoMsNow
  let ans := match compileOwn base {} x u.src with
    | .ok _ => none
    | .error r => some (toString r)
  let t₁ ← IO.monoMsNow
  IO.eprintln s!"{x} | own: {ans.getD "ok"}, {t₁ - t₀} ms | prepared values: {u.changed}"
  return ans

/-- `runOwn` at the programs `ns` of `env`. `want`: they are accepted (`some true`), refused (`some false`), or either. -/
def ownIn (env : Environment) (ns : String) (want : Option Bool) : Elab.Command.CommandElabM Unit := verdictsIn runOwn env ns want

end Hydropus
