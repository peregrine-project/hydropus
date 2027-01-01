import Hydropus.NativeCopy

/-!
# The tracer of one declaration as machine code

`traceDecl` is `EraseProof.MachineEnv.Trace.traceDecl` as machine code, in the way of `EnvNative.lean`. From `proof/Middle`: `lb build EraseProof.MachineEnv.TraceTimes`, then
`lb build Hydropus.TraceNative:dynlib`. After a change of the checker the number here has to change. Copy 4.

This is a tool for measurements: no theorem and no command uses it.
-/

namespace Hydropus.TraceNative

/-- As in `StatementNative.lean`. -/
initialize noOverrides : IO.Ref (Std.HashMap Lean.Name Lean.Expr) ← IO.mkRef {}

native_code traceDecl : (String → IO Unit) → Nat → List Lean.ConstantInfo → List (Lean.Name × Lean.Expr) → Lean.Name → List (Bool × Nat) → IO Unit :=
  EraseProof.MachineEnv.Trace.traceDecl from EraseProof.MachineEnv.TraceTimes with

end Hydropus.TraceNative
