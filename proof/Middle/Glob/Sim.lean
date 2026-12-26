import Middle.Glob.Rel
import Middle.M4.GlobSim

/-!
# Constants as shared values: simulation (programs without builtins)

The simulation of the pass is proved once, for `globDsP pr` over the programs `progP pr ds` with
builtins that read and return numbers (`Middle/M4/GlobSim.lean`). The theorem for `globDs` here
is the instance of `M4.Glob.globDs_evalDecl` at the empty builtin set, which satisfies the
condition on builtins trivially.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Glob

open LcnfProof.Impure

abbrev PS (ds : Array (Decl .impure)) : IProg := LcnfProof.PassB.progOfDecls ds

/-- The relation of the pass: `R` at the selected constants when the check `okB` holds, else
equality. -/
abbrev GRel (ds : Array (Decl .impure)) (w w' : IVal) : Prop := M4.Glob.GRel (fun _ => none) ds w w'

theorem eOf_closed (ds : Array (Decl .impure)) : eClosed ds (kOf ds) (eOf ds) = true :=
  M4.Glob.eOf_closed (pr := fun _ => none) ds

/-- **Constants as shared values preserve the result of the entry** (at some fuel, up to
`GRel`). -/
theorem globDs_evalDecl {ds : Array (Decl .impure)} {n : Nat} {w : IVal}
    (h : evalDecl (PS ds) n LcnfProof.PassB.mainName = .ok w) :
    ∃ m w', evalDecl (LcnfProof.PassB.progOfDecls (globDs ds)) m LcnfProof.PassB.mainName = .ok w' ∧
      GRel ds w w' :=
  M4.Glob.globDs_evalDecl (pr := fun _ => none) M4.noPrims_num h

end Middle.Glob
