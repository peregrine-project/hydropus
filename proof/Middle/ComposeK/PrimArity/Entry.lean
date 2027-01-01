import Middle.ComposeK.PrimP1.ShrStop
import Middle.ComposeK.PrimP1.Log2.Entry
import Middle.ComposeK.PrimBits.Entry

/-!
# The linked kernels as entries

`compE op e`: the entry of a kernel `op` of any arity whose definition is the term `e` over operations of the table; its
check is `compEqB`. `kernTable`: the table of `Log2/Entry.lean` with the kernels of `natOpsK` and with `shrSplitE` for
`Nat.shiftRight`. It covers every operation of the kernel table, so there is no premise on the program
(`covers_kernTable`). No theorem of `OpTable.lean` changes.

Counterpart: none.
-/

open AsmNat Pipeline.Spec EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim

open Comp

/-- **A kernel of any arity** whose definition is the term `e`. -/
def compE (op : NatOp) (e : KExp) (hbin : ∀ o ∈ e.ops, Bin o)
    (hf : ∀ xs, xs.length = op.ar → op.f xs = .nat (e.eval xs)) : OpEntry :=
  ⟨op, e.ops, fun E hE B => compEqB 300 E hE B op e = true, fun h hd => opEqAt_comp h hbin hf hd⟩

/-- `Prim.subShift`, with three arguments. -/
def subShiftE : OpEntry := compE opSubShift eSubShift
  (fun o h => bin_ops o (by have := eSubShift_ops h; simp only [List.mem_cons] at this ⊢; tauto)) subShift_f

/-- `Prim.subMulAddShift`, with five arguments. -/
def subMulAddShiftE : OpEntry := compE opSubMulAddShift eSubMulAddShift
  (fun o h => bin_ops o (eSubMulAddShift_ops h)) subMulAddShift_f

/-- The operations of `Nat`. -/
def natSplitTable : List OpEntry :=
  [log2E, xorE, lorE, landE, gcdSplitE, modSplitE, shrSplitE, divSplitE, powE, shlE, mulE, subE, beqE, addE, bleE]

/-- The table with the kernels. The check of the block step of SHA-256 is its equation: it holds in a program that does not
declare it, and is a premise on a program that does. -/
def kernTable : List OpEntry := subShiftE :: subMulAddShiftE :: eqE opSha256Absorb :: natSplitTable

theorem natSplitTable_ok : TableOK natSplitTable := by
  simp only [natSplitTable, TableOK, log2E, xorE, lorE, landE, gcdSplitE, modSplitE, shrSplitE, divSplitE, powE,
    shlE, mulE, subE, beqE, addE, bleE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, true_or, or_true, and_true, true_and, false_implies, implies_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ops_natSplitTable : ∀ o ∈ [opShiftRight, opAdd, opMul, opSub], ∃ e ∈ natSplitTable, e.op = o := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨shrSplitE, by simp [natSplitTable], rfl⟩, ⟨addE, by simp [natSplitTable], rfl⟩,
    ⟨mulE, by simp [natSplitTable], rfl⟩, ⟨subE, by simp [natSplitTable], rfl⟩⟩

theorem kernTable_ok : TableOK kernTable := by
  have key : ∀ d ∈ [opShiftRight, opAdd, opMul, opSub], ∃ e ∈ eqE opSha256Absorb :: natSplitTable, e.op = d := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := ops_natSplitTable d hd
    exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
  refine ⟨rfl, fun d hd => ?_, rfl, fun d hd => key d (eSubMulAddShift_ops hd), rfl, by simp [eqE], natSplitTable_ok⟩
  have := eSubShift_ops hd
  obtain ⟨e, he, rfl⟩ := key d (by simp only [List.mem_cons] at this ⊢; tauto)
  exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩

/-- Every operation of the kernel table is an entry of `kernTable` or a comparison: no premise on the program. -/
theorem covers_kernTable {ζ : Metalean.Sigs} {B : Binds ζ} : Covers B kernTable := by
  have key : ∀ op ∈ kernelOps, (kernTable.any fun e => e.op.name == op.name) = true ∨
      (decOp? op.name).isSome = true := by decide
  exact fun op hm => (key op hm).imp_right .inl

end Middle.Prim
