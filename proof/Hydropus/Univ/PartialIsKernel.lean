import Hydropus.Univ.PartialIs
import Hydropus.Univ.PartialTreeFront

/-! **`keep 2` is 2, checked by the kernel**: the certificate for the conversion has 12 rule instances. `keep_two` has the class as its only premise, and
says that each module that `emit` gives returns 2. -/

set_option autoImplicit false
set_option Elab.async false

open Lean Elab Command Lean.Compiler.LCNF Middle.FrontProg.Closed NaturalModel.E4.Gen.Mach GenMachTest Hydropus Hydropus.IO Hydropus.Univ

namespace Hydropus.Univ.TreeKernel

/-- The certificate for `keep 2 ≡ 2`: by the definition of `keep`, and β. `Nat` is at the position 7 and `keep` at the position 43. -/
def twoCert {ζ : Metalean.Sigs} (E : Metalean.Env ζ) : Pm.Metalean.StructSemantics.Cert.ProgCert E :=
  Pm.NaturalModel.E4.Gen.Raw.prog TreeTest.keepCert.L TreeTest.keepCert.env
    ([[0, 3, 7, 0], [1, 3, 7, 0], [0, 4, 7, 0, 0], [0, 4, 7, 0, 1, 2], [1, 0, 0], [0, 2, 43], [0, 6, 0, 4], [0, 4, 7, 0, 1, 3], [0, 5, 5, 7],
        [0, 5, 6, 7]],
      [([], [5, 7, 0], []), ([0], [5, 7, 0], []), ([], [9, 1, 1, 0, 0, 1, 1], [0, 1, 1]), ([], [6, 7, 0, 0], [0]),
        ([], [6, 7, 0, 1, 2, 1], [0, 3, 0]), ([], [6, 7, 0, 1, 3, 1], [0, 4, 0]), ([0], [0, 0, 1], [1]),
        ([], [8, 1, 1, 0, 0, 4, 4, 1], [0, 1, 1, 6, 6]), ([], [12, 43, 129], [2, 7]), ([], [7, 1, 1, 5, 6, 7, 7, 0, 1], [0, 1, 8, 5, 0]),
        ([], [11, 1, 1, 7, 0, 4, 1], [0, 1, 6, 5, 0, 5]), ([], [2, 8, 9, 7, 0], [9, 10])]) E

run_cmd liftTermElabM do
  let t ← Term.elabTerm (← `(isNatB (fun E _ _ _ _ => .ok (twoCert E)) 7 300 2 (classP v ns) s.e = true)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  discard <| Hydropus.Steps.addTheorem `Hydropus.Univ.TreeKernel.two (← instantiateMVars t)
    (mkApp2 (mkConst ``Eq.refl (.cons 1 .nil)) (mkConst ``Bool) (mkConst ``Bool.true))

/-- **The program `keep 2` is convertible to 2**, by a derivation with levels up to 7. No premise. -/
theorem keep_is : IsNatB 7 300 (classP v ns) s.e 2 := isNatB_ok two

/-- **`keep 2` is 2 in Lean's theory, and its module returns 2**: the front gives a program, and each module that `emit` builds from it is correct
for 2. -/
theorem keep_two (hcl : inClass 300 ns v s = true) (c : Hydropus.Config) : ∃ ds, kernelPure c.route.box s = .ok ds ∧
    ∀ o, emit c ds = .ok o → o.Correct c 2 ∧ KernelIs (classP v ns) s.e 2 ∧ KernelNatB 7 (classP v ns) s.e 2 :=
  have ⟨ds, h⟩ := pure_of_B pureOK c.route.box
  ⟨ds, h, fun _ ho => given_is box hcl derived keep_is h ho⟩

end Hydropus.Univ.TreeKernel

/-- info: 'Hydropus.Univ.TreeKernel.keep_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.TreeKernel.keep_two
