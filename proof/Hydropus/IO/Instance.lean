import Hydropus.IO.InstanceEnv
import Hydropus.IO.InstanceEnv2

/-!
# An instance of `input_correct`: `addTwo` at 5

The premises about the source are evaluated by the kernel (`InstanceData.lean`). The premises `hp`, `ho` and `hb` say which output the theorem is about.
-/

open Lean.Compiler.LCNF

namespace Hydropus.IO.Instance

theorem two_rest : restB twoU twoL = true := genB_of_run twoG.run (by decide +kernel)
theorem two_checks : checksB none twoU = true := checksB_of_parts rfl two_decls (opsB_of_parts two_ops1 two_ops2) two_rest two_end two_front
theorem two_num : numsB none 300 twoU twoL = true := numsB_of_parts two_rest two_runs

/-- **`input_correct` for `addTwo` at 5**: the user's `addTwo 5` is 7 by definition and no other number, and the module that is compiled from `addTwo` gives 7
to the driver that passes 5, or an operation of the model fails. -/
theorem two_correct {c : Config} {ds : Array (Decl .impure)} {o : Output} (hp : kernelPure c.route.box twoU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) :
    ∃ p p', Programs none twoU p p' ∧ OnlyNum p (.app .main (.num 5)) 7 ∧ o.Runs c (fun call => runObs call (.app .main (.num 5))) (NumFreed 7) := by
  obtain ⟨p, p', hP, H⟩ := input_correct rfl two_fun two_checks two_plain hp ho hb
  exact ⟨p, p', hP, H 5 (by decide) 7 (hP.2.2.2.1 _ _ two_num _ List.mem_cons_self)⟩

end Hydropus.IO.Instance
