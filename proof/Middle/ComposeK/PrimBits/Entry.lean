import Middle.ComposeK.PrimP1.OpTable

/-!
# The table whose checks are the equations

`eqE op`: the entry of the operation `op` whose check is the equation itself, `OpEqAt`. So a program may prove it by any
checker, and an operation that the program does not declare needs nothing (`OpEqAt` speaks of the constant that `B` binds).
`bitsTable`: every operation of `kernelOps` except the comparisons `Nat.decEq`, `Nat.decLt`, `Nat.decLe`, among them `Nat.land`,
`Nat.lor`, `Nat.xor`. No theorem of `OpTable.lean` changes.

Counterpart: none.
-/

open Lean AsmNat Pipeline.Spec EraseProof EraseProof.Machine EraseProof.MachineEnv
open Metalean (EnvWF Env Sigs)

namespace Middle.Prim

/-- The entry of `op` with the equation as its check. -/
def eqE (op : NatOp) : OpEntry := ⟨op, [], fun E _ B => OpEqAt E B op.name op, fun h _ => h⟩

/-- The operations of the kernel table that are not comparisons with a proof: the linked primitives
`natOpsK`, of any arity, and the operations of Lean's kernel. -/
def bitsOps : List NatOp :=
  natOpsK ++
  [opXor, opLor, opLand, opLog2, opGcd, opMod, opShiftRight, opDiv, opPow, opShiftLeft, opMul, opSub, opBeq, opAdd, opBle]

/-- The table with the bitwise operations and the linked primitives. -/
def bitsTable : List OpEntry := bitsOps.map eqE

theorem tableOK_eqE : ∀ {l : List NatOp}, (∀ op ∈ l, kernelOp? op.name = some op) → TableOK (l.map eqE)
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, by simp [eqE], tableOK_eqE fun op ho => h op (List.mem_cons_of_mem _ ho)⟩

theorem bitsTable_ok : TableOK bitsTable := by
  refine tableOK_eqE fun op h => ?_
  simp only [bitsOps, natOpsK, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every operation of the kernel table is an entry of `bitsTable` or a comparison: no premise on the program. -/
theorem covers_bitsTable {ζ : Sigs} {B : Binds ζ} : Covers B bitsTable := by
  have key : ∀ op ∈ kernelOps, (bitsTable.any fun e => e.op.name == op.name) = true ∨
      (decOp? op.name).isSome = true := by decide
  exact fun op hm => (key op hm).imp_right .inl

/-- The checks of `bitsTable` are the equations. -/
theorem checked_bitsTable {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}
    (h : ∀ op ∈ bitsOps, OpEqAt E B op.name op) : Checked E hE B bitsTable := by
  intro e he
  obtain ⟨op, ho, rfl⟩ := List.mem_map.1 he
  exact h op ho

end Middle.Prim
