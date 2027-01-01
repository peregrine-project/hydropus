import Hydropus.ArrOption
import Middle.Inline.Accept.RefsFin
import Middle.Inline.Hyd.LoopKnot

/-!
# The simple module and the two kernels without a definition

`Route.Correct` is the conclusion for the module that calls Lean's number functions. Its second case is "the model fails at every fuel and level".

* **`small_fails`**: the model fails at each name that is not one of the reference counts, not in the table and not the linked multiplication. So the conclusion says
  nothing about a run that calls `prim_sub_shift` or `prim_sub_mul_add_shift`, and the command does not say that the theorem applies to such a program
  (`Hydropus.modelOK`).
* The names of `Hydropus.kernelSyms` are those that the two kernels of `Accept.kernels` call.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.Loop PureVeir.Proof.Ren PureVeir.Proof.RcFront PureVeir.Proof.RcBlink
open Middle.Inline.Big Middle.Inline.Hyd

namespace Middle.Inline.Accept

/-- **At a name that it does not have the model of the simple module fails**, with every fuel and at every level. -/
theorem small_fails {R : OvfRt} {T : MTy → TypeAttr} {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}
    (hc : ∀ x ∈ countNames, s ≠ sym x) (ht : fns.find? (fun q => q.1 == s) = none) (hm : s ≠ sym "lean_nat_overflow_mul") (n : Nat)
    (a : Array RuntimeValue) (m : MemoryState) : ∃ op, @knotRCN R T fi fns n s a m = .fail op := by
  have h1 := hc _ (by simp [countNames] : "pg_inc" ∈ countNames)
  have h2 := hc _ (by simp [countNames] : "pg_dec" ∈ countNames)
  have h3 := hc _ (by simp [countNames] : "pg_free" ∈ countNames)
  have h4 := hc _ (by simp [countNames] : "pg_alloc" ∈ countNames)
  refine ⟨none, ?_⟩
  cases n with
  | zero =>
    refine (limF_fix rcFN_mono rcFN_cont s a m).symm.trans ?_
    simp only [rcFN, PureVeir.Proof.rcF, List.find?_nil, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  | succ n =>
    rw [knotRCN_succ]
    refine (limF_fix rcFN_mono rcFN_cont s a m).symm.trans ?_
    simp only [rcFN, PureVeir.Proof.rcF, List.find?_nil, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, extN_none ht,
      ite_eq_right hm]

/-- Neither name is one that the model has by itself. -/
theorem kernelSyms_new : ∀ s ∈ Hydropus.kernelSyms, (∀ x ∈ countNames, sym s ≠ sym x) ∧ sym s ≠ sym "lean_nat_overflow_mul" := by decide +kernel

/-- `kernelSyms` has a name that each kernel calls and that no model of a correctness theorem has. -/
theorem kernelSyms_all : (kernels.all fun f => ((primLit f).getD default).refs.any fun s => !rtNB s && Hydropus.kernelSyms.contains s) = true := by
  decide +kernel

end Middle.Inline.Accept
