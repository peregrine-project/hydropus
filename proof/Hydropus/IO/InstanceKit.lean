import Hydropus.IO.InstanceKitOps
import Hydropus.IO.InstanceKitOps2
import Hydropus.IO.InstanceKitTypes

/-!
# An instance of `tree_correct`: `echoKit` at the responses `3, 0`

`echoKit` reads a number, writes it and returns it. The premises about the source are evaluated by the kernel (`InstanceData.lean`). The program of the
template, `progKit`, has 116 declarations instead of about 70, since it uses `Monad`; its environment takes the kernel 44 s and 3 GB, in steps
(`InstanceKitGen.lean`). `TestTree.lean` runs it.

No default build reaches this module: `lake build Hydropus.IO.InstanceKit`.
-/

open Lean.Compiler.LCNF

namespace Hydropus.IO.Instance

/-- The responses, and the operations: read, write 3. -/
def echoRs : List Nat := List.cons 3 (List.cons 0 List.nil)
def echoOps : List (Nat × Nat) := List.cons (1, 0) (List.cons (0, 3) List.nil)

theorem echo_checks : checksB none echoU = true := checksB_of_parts rfl echo_decls (opsB_of_parts echo_ops1 echo_ops2) echo_rest echo_end echo_front
theorem echo_num : numsB none 300 echoU echoL = true := numsB_of_parts echo_rest echo_runs

/-- The trace of `echoKit` in the source. -/
theorem echo_trace {N : Obs → Nat → Prop} (h : ∀ a ∈ echoL, N a.1 a.2) : Trace N .start echoRs echoOps (some 3) := by
  simp only [echoL, List.forall_mem_cons] at h
  obtain ⟨a0, b0, a1, b1, a2, b2, -⟩ := h
  exact .step a0 b0 (.step a1 b1 (.done a2 b2))

/-- **`tree_correct` for `echoKit` at the responses `3, 0`**: the user's program reads a number, writes 3 and returns 3, by definition, and the driver gets
these operations and this result from the module that is compiled from `echoKit`, or an operation of the model fails. -/
theorem echo_correct {c : Config} {ds : Array (Decl .impure)} {o : Output} (hp : kernelPure c.route.box echoU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) :
    ∃ p p', Programs none echoU p p' ∧ Trace (OnlyNum p) .start echoRs echoOps (some 3) ∧
      o.Runs c (fun call => drive call echoRs) (KitFreed echoOps (some 3)) := by
  obtain ⟨t, ht⟩ := echo_kit
  obtain ⟨p, p', hP, H⟩ := tree_correct rfl ht echo_checks echo_plain hp ho hb
  exact ⟨p, p', hP, H _ _ _ (echo_trace (hP.2.2.2.1 _ _ echo_num)) (by simp [SmallTrace, echoRs, echoOps])⟩

end Hydropus.IO.Instance
