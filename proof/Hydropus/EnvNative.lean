import Hydropus.NativeCopy

/-!
# The checker of the typed environment as machine code

`#hydropus` and `guarantee` run in Lean's interpreter, and so does the checker of the typed environment. `envTimes` is `EraseProof.MachineEnv.Lazy.envTimes` as machine code, to measure what that
costs. From `proof/Middle`: `lb build EraseProof.MachineEnv.EnvTimes`, then `lb build Hydropus.EnvNative:dynlib`; a script loads the library with `lean --load-dynlib=…`.
Lake does not see that this module reads `EnvTimes`: after a change of the checker the number here has to change. Copy 19.

This is a tool for measurements: no theorem and no command uses it.
-/

namespace Hydropus

/-- Stands for `Erasure.valueOverrides`: no value is replaced. -/
initialize noOverridesT : IO.Ref (Std.HashMap Lean.Name Lean.Expr) ← IO.mkRef {}

native_code envTimes : List Nat → Nat → (String → IO Unit) → List Lean.ConstantInfo → List Lean.ConstantInfo → IO Unit :=
  EraseProof.MachineEnv.Lazy.envTimes from EraseProof.MachineEnv.EnvTimes with

end Hydropus
