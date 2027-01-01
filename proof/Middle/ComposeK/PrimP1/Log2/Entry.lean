import Middle.ComposeK.PrimP1.GcdEntry
import Middle.ComposeK.PrimP1.Log2Eq

/-!
# `Nat.log2` as an entry

`log2E` is the entry, `log2Table` the table of `GcdEntry.lean` with it. No theorem of `OpTable.lean` changes.

Counterpart: none.
-/

open AsmNat Pipeline.Spec EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim

/-- **`Nat.log2`**, with its equation. -/
def log2E : OpEntry := ⟨opLog2, [opDiv, opBle],
  fun E hE B => ∀ i < 7, Log2.log2EqOn (Log2.log2J 300 hE B i) E B = true,
  fun h hd => Log2.opEqAt_log2_of_J h (hd opDiv (by simp)) (hd opBle (by simp))⟩

/-- The table with `Nat.log2`. -/
def log2Table : List OpEntry := log2E :: gcdTable

theorem log2Table_ok : TableOK log2Table := by
  refine ⟨rfl, fun d hd => ?_, gcdTable_ok⟩
  simp only [log2E, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨divSplitE, by simp [gcdTable], rfl⟩
  · exact ⟨bleE, by simp [gcdTable], rfl⟩

/-- Every operation of the kernel table is an entry of `log2Table`, a comparison or a linked primitive
(`natOpsK`): the premise is that the program declares no linked primitive. `bitsTable` has entries for
these too. -/
theorem covers_log2Table {ζ : Metalean.Sigs} {B : Binds ζ}
    (h : (natOpsK.all fun op => (B op.name).isNone) = true) : Covers B log2Table := by
  have key : ∀ op ∈ kernelOps, (log2Table.any fun e => e.op.name == op.name) = true ∨
      (decOp? op.name).isSome = true ∨ (natOpsK.any fun o => o.name == op.name) = true := by decide
  refine fun op hm => (key op hm).imp_right fun h1 => h1.imp_right fun h2 => ?_
  obtain ⟨o, ho, hn⟩ := List.any_eq_true.1 h2
  rw [← beq_iff_eq.1 hn]
  exact Option.isNone_iff_eq_none.1 (List.all_eq_true.1 h o ho)

end Middle.Prim
