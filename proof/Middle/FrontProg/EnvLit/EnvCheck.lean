import EraseProof.MachineEnv.Assembly
import Middle.FrontProg.EnvLit.Basic

/-!
# The checks of `MachineSrc` on a literal

* `k1EnvL`: `k1EnvB` on a literal of a generated environment;
* `k1EnvCheck_of_lit`: `k1EnvCheck` from the run of the generator and the run of `k1EnvL`.

Apart from `Basic.lean`, so that a module with a run of the generator does not import the checks of the operations.

Counterpart: none.
-/

open Lean Metalean
open EraseProof EraseProof.Machine EraseProof.MachineEnv
open Middle.FrontProg.Closed

namespace Middle.FrontProg.EnvLit

/-- **`k1EnvB` on a literal.** -/
def k1EnvL (k : Nat) (s : FrontSrc) (L : Lit) (B : Binds L.ζ) (hwf : EnvWF L.E) : Bool :=
  machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B && boolNPB L.E B &&
    kernelOpsB k L.E hwf B && foChecksB k L.E hwf B

/-- **The split run**: `k1EnvCheck` from the run of `litGen` and the run of `k1EnvL` on its
literal. -/
theorem k1EnvCheck_of_lit {k tk k' : Nat} {s : FrontSrc} {L : Lit}
    (h1 : litGen k tk s = some L) (h2 : k1EnvL k' s L (L.B k tk s) (hwfOf h1) = true) :
    k1EnvCheck k tk k' s = true := by
  obtain ⟨r, hr, rfl⟩ := litGen_ok h1
  rw [litOf_B hr] at h2
  unfold k1EnvCheck
  rw [hr]
  show k1EnvB k' r = true
  obtain ⟨hP, hv, hc, -⟩ := r.2
  unfold k1EnvL at h2
  unfold k1EnvB
  rw [hP, hv, hc]
  exact h2

end Middle.FrontProg.EnvLit
