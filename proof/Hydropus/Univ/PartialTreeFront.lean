import Hydropus.Univ.PartialTreeKernel
import Hydropus.IO.CodeRight

/-! The front for `keep 2`, checked by the kernel. `keep_all` has the class as its only premise, and says something for each module that `emit` gives.
The kernel cannot evaluate `emit`. It accepts the class, in more than a minute, so that is not proved here. -/

set_option autoImplicit false

open Lean Elab Command Lean.Compiler.LCNF Hydropus Hydropus.IO NaturalModel.E4.Gen.Mach GenMachTest

namespace Hydropus.Univ.TreeKernel

run_cmd liftTermElabM do
  discard <| Hydropus.Steps.addTheorem `Hydropus.Univ.TreeKernel.pureOK (mkApp3 (mkConst ``Eq (.cons 1 .nil)) (mkConst ``Bool)
    (mkApp (mkConst ``pureB) (mkConst ``s)) (mkConst ``true)) (mkApp2 (mkConst ``Eq.refl (.cons 1 .nil)) (mkConst ``Bool) (mkConst ``true))

/-- **`keep 2` with the front**: it gives a program, and each module that `emit` builds from it is correct. -/
theorem keep_all (hcl : inClass 300 ns v s = true) (c : Hydropus.Config) : ∃ ds, kernelPure c.route.box s = .ok ds ∧
    ∀ o, emit c ds = .ok o → ∃ n : ℕ, o.Correct c n ∧ KernelNatB 7 (classP v ns) s.e n :=
  have ⟨ds, h⟩ := pure_of_B pureOK c.route.box
  ⟨ds, h, fun _ ho => keep_correct hcl h ho⟩

end Hydropus.Univ.TreeKernel

/-- info: 'Hydropus.Univ.TreeKernel.keep_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.TreeKernel.keep_all
