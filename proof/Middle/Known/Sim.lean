import Middle.Known.Rel
import Middle.M4.KnownSim

/-!
# Known-function calls: simulation (programs without builtins)

The simulation of `knownDs` is proved once, for the programs `progP pr ds` with builtins that
read and return numbers (`Middle/M4/KnownSim.lean`); pass B's programs without builtins
(`LcnfProof.PassB.progOfDecls ds = progP (fun _ => none) ds`) are its instance at the empty
builtin set, which satisfies the condition on builtins trivially.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Known

open LcnfProof.Impure

abbrev PS (ds : Array (Decl .impure)) : IProg := LcnfProof.PassB.progOfDecls ds
abbrev PT (ds : Array (Decl .impure)) : IProg := LcnfProof.PassB.progOfDecls (knownDs ds)

/-- **Known-function calls preserve the result of the entry** (at the same fuel, up to `VR`). -/
theorem knownDs_evalDecl {ds : Array (Decl .impure)} {n : Nat} {c : Name} {w : IVal}
    (h : evalDecl (PS ds) n c = .ok w) :
    ∃ w', evalDecl (PT ds) n c = .ok w' ∧ VR (arOf ds) w w' :=
  M4.Known.knownDs_evalDecl (pr := fun _ => none) M4.noPrims_num h

end Middle.Known
