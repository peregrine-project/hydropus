import NativeCopy

/-!
# The checks of `compiled_decide` as machine code

`checks` is `Hydropus.IO.Word.runChecks` (`Middle/E2E/DecRun.lean`) as machine code. The code of all functions that it reaches outside of Lean is copied from
the compiled modules (`NativeCopy.lean`). This module does not import the functions: with an import Lake would build the libraries of all imported modules
for the shared library, and these have the end theorems.

`lake build Middle.E2E.DecTac` builds the shared library too (`precompileModules` in the lakefile). The name of the machine code has a hash of the copied code, so
the tactic does not use a library that was made from other code (`tests/usage/DecUse.lean`).
-/

set_option autoImplicit false

namespace DecNative

/-- Stands for `Middle.Inline.Hyd.Prep.UserSource`, which is behind the proofs. The tactic casts to it; only `checks` reads it. -/
structure Source where
  (user new : NonScalar)

native_checks checks : DecNative.Source → List Lean.ConstantInfo → List Bool × Option String := Hydropus.IO.Word.runChecks from Middle.E2E.DecRun

end DecNative
