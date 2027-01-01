import EraseProof.Machine.NV.FrontDef
import Middle.ComposeK.EtaOps.Pass

/-!
# The front part of the compilation, for separate kernel evaluations

K1 and the expansion of the operations, on a front source. They are apart from `RunSplit.lean`, so that the evaluation of
K1 on a program does not import the λ□ and λpure passes.

Counterpart: none.
-/

open Lean Erasure EraseProof
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.Machine.NV
open Middle.EtaOps
open Middle.FrontProg.Closed

namespace Middle.Feat.TypOnce

/-- K1 and the expansion of the operations. -/
def runFront (s : FrontSrc) : Option LProg :=
  match frontMDOf s.view s.cfg s.e with
  | .ok L => some (etaOps L)
  | .error _ => none

/-- K1 alone. -/
def runK1 (s : FrontSrc) : Option LProg :=
  match frontMDOf s.view s.cfg s.e with
  | .ok L => some L
  | .error _ => none

/-- `runFront` from K1 and the expansion, apart. -/
theorem runFront_of {s : FrontSrc} {L₀ L₁ : LProg} (h : runK1 s = some L₀) (h' : etaOps L₀ = L₁) :
    runFront s = some L₁ := by
  unfold runK1 at h
  unfold runFront
  rcases hL : frontMDOf s.view s.cfg s.e with e | L
  · rw [hL] at h; cases h
  · rw [hL] at h
    cases h
    exact congrArg some h'

end Middle.Feat.TypOnce
