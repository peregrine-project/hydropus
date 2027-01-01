import Hydropus.IO.InstanceData
import Hydropus.Univ.PartialTreeTest

/-! The certificate of `keep 2`, checked by the kernel. The source of the program, its declarations and the view over them are data. In `keep_correct`
the premises on the class, on the front and on the emitter remain. The one on the front is in `PartialTreeFront.lean`. -/

set_option autoImplicit false
set_option Elab.async false

open Lean Elab Command Lean.Compiler.LCNF Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
open NaturalModel.E4.Gen.Mach GenMachTest Hydropus Hydropus.Univ

namespace Hydropus.Univ.TreeKernel

run_cmd liftTermElabM do
  let u := (← Hydropus.sourceOf {} (.app (.const ``TreeTest.keep .nil) (.lit (.natVal 2)))).toUserSource
  Hydropus.IO.Instance.addSource `Hydropus.Univ.TreeKernel.src u
  let v := classView (EnvView.ofEnvironment (← getEnv)) u.src
  let ns := classNames v u.src.cfg u.src.e
  let add {α : Type} [ToExpr α] (n : Name) (x : List α) := Hydropus.Steps.addData n (toTypeExpr (List α)) (toExpr x)
  discard <| add `Hydropus.Univ.TreeKernel.ns ns
  discard <| add `Hydropus.Univ.TreeKernel.D (ns.filterMap v.find?)
  discard <| add `Hydropus.Univ.TreeKernel.ext (ns.filter v.isExtern)

/-- The source of `keep 2`. -/
noncomputable def s : FrontSrc := src.source
/-- The view over its declarations. -/
noncomputable def v : EnvView := viewOf D ext .nil

theorem box : boxB s = true := by decide +kernel

-- The proof goes to the kernel as a term, without a tactic.
run_cmd liftTermElabM do
  let t ← Term.elabTerm (← `(derivedJB (fun E _ _ _ _ _ _ _ => .ok (TreeTest.keepCert.toCert E)) 7 300 (classP v ns) s = true)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  discard <| Hydropus.Steps.addTheorem `Hydropus.Univ.TreeKernel.cert (← instantiateMVars t)
    (mkApp2 (mkConst ``Eq.refl (.cons 1 .nil)) (mkConst ``Bool) (mkConst ``Bool.true))

/-- **All judgements for `keep 2` have derivations with levels up to 7.** -/
theorem derived : DerivedJ 7 300 (classP v ns) s := derivedJ_of_B cert

theorem keep_correct {c : Hydropus.Config} {ds : Array (Decl .impure)} {o : Output} (hcl : inClass 300 ns v s = true)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) : ∃ n : ℕ, o.Correct c n ∧ KernelNatB 7 (classP v ns) s.e n :=
  cert_correct box hcl cert hp ho

end Hydropus.Univ.TreeKernel

/-- info: 'Hydropus.Univ.TreeKernel.keep_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.TreeKernel.keep_correct
