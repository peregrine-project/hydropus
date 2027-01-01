import NaturalModel.Er.Gen.InClassR
import NaturalModel.Er.Gen.InClassVTestB

/-! The checks for the tests of the class with a condition on recursive definitions (`InClassR`), the premise of
`value_of_erase_rec`. The tests are in `InClassRTest`, `InClassRTestB` and `InClassRTestK`, which can run at the same time. -/

set_option autoImplicit false

namespace InClassRTest

open Lean Erasure EraseProof NaturalModel.E4.Gen GenWalkBuildTest InClassTest InClassTest.Rv GenWalkEtaTest InClassVTestB

/-- `m`: the beginning of the expected reason, or `""` for a program in the class; such a program has a run with a numeral as
value. -/
def checkR (cfg : ErasureConfig) (ps : List (Name × String)) : Elab.TermElabM Unit := do
  let mut bad := #[]
  for (n, m) in ps do
    let (view, P) ← progOf n cfg
    let P := P.map modelDecl
    let r := match inClassR 300 P view cfg (.const n .nil) with | .ok _ => "" | .error r => r
    unless (if m == "" then r == "" else r.startsWith m) do bad := bad.push s!"{n}: {r}"
    if r == "" && (valueOf view cfg (.const n .nil)).isNone then bad := bad.push s!"{n}: COUNTEREXAMPLE: no value"
  unless bad.isEmpty do throwError "{bad}"

/-- `inClassRec` accepts the programs. This is the class without the types of the source, the premise of `value_of_erase_env`; the
types of programs with blocks of several inductive types are in the tests `MutEnvTest*`. -/
def checkRec (cfg : ErasureConfig) (ns : List Name) : Elab.TermElabM Unit := do
  for n in ns do
    let (view, P) ← progOf n cfg
    if let .error m := inClassRec (P.map modelDecl) view cfg (.const n .nil) then throwError "{n}: {m}"

end InClassRTest
