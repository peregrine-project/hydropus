import LcnfProof.PassBN.Semantics
import LcnfProof.Impure.Builtins

/-!
# The name table of the `Nat` axioms

Pass B with `Nat` primitives (`PassB.N.compileTerm`) compiles a saturated application of a
realised axiom `c` of `AsmNat.natOps` to the direct call `fap op.name xs`, and any other occurrence
to `pap op.name []`, of the builtin `op.name` of its programs (`natPrimsB`): the table is
`op ↦ op.name`, the Lean name of the operation.

λpure's builtins (`LcnfProof.Impure.impurePrims`, the semantics of λpure) contain 20 of the 21
operations, all but `Nat.succ` (`impurePrims_succ`). Their meaning on numbers (`impurePrims_natOp`)
is `impureRes (op.f xs)`: the number, or for the six operations with a `Bool` or `Decidable`
result (`Nat.beq`, `Nat.ble`, `Nat.blt`, `Nat.decEq`, `Nat.decLt`, `Nat.decLe`) the number `0` or
`1` of the enumeration `Bool`. `natPrimsB` is `impurePrims` on these 20 operations
(`natPrimsB_eq_impure`): both return the number, or the scalar of a `Bool`/`Decidable` result. `Nat.succ` has no λpure builtin;
`natPrimsB` has it, with meaning `x + 1`.
-/

open Lean LcnfProof.Impure AsmNat

namespace LcnfProof.PassB.N

/-- The value of a result in λpure's builtins: `Bool`/`Decidable` as the scalar `0`/`1`. -/
abbrev impureRes : NatRes → IVal := builtinRes

theorem builtinRes_bool (b : Bool) : builtinRes (.bool b) = boolI b := rfl

theorem builtinRes_dec (b : Bool) : builtinRes (.dec b) = boolI b := rfl

theorem impurePrims_succ : impurePrims false ``Nat.succ = none := by decide

/-- **λpure's builtin of each operation other than `Nat.succ`** (arity and meaning on numbers). -/
theorem impurePrims_natOp :
    ∀ op ∈ natOpsN, op.name ≠ ``Nat.succ → ∀ xs : List Nat, xs.length = op.ar →
      ∃ g, impurePrims false op.name = some (op.ar, g) ∧ g (xs.map .num) = some (impureRes (op.f xs)) := by
  intro op hop hs xs hl
  simp only [natOpsN, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exact absurd rfl hs)
    | (rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;>
        simp [op1, op2, opAdd, opSub, opMul, opDiv, opMod, opPow, opGcd, opLand, opLor, opXor,
          opShiftLeft, opShiftRight, opPred, opLog2, opBeq, opBle, opBlt, opDecEq, opDecLt,
          opDecLe] at hl <;>
        exact ⟨_, rfl, by
          simp [impurePrims, arrayPrimsI, miscPrimsI, Mono.monoPrims, Mono.monoNatPrims,
            LcnfProof.natPrims, LcnfProof.nat2, LcnfProof.nat1, ofMono, ofMono?, toMono?, impureRes, builtinRes, op1, op2,
            opAdd, opSub, opMul, opDiv, opMod, opPow, opGcd, opLand, opLor, opXor, opShiftLeft,
            opShiftRight, opPred, opLog2, opBeq, opBle, opBlt, opDecEq, opDecLt, opDecLe,
            LcnfProof.boolV, LcnfProof.decV, NatRes.toLB, boolI]
          all_goals (split <;> simp_all)⟩)

/-- **On the operations other than `Nat.succ`, `natPrimsB` is λpure's builtin.** -/
theorem natPrimsB_eq_impure {op : NatOp} (hop : op ∈ natOpsN) (hs : op.name ≠ ``Nat.succ)
    {xs : List Nat} (hl : xs.length = op.ar) :
    ∃ g, impurePrims false op.name = some (op.ar, g) ∧ g (xs.map .num) = gI op (xs.map .num) := by
  obtain ⟨g, hg, hgx⟩ := impurePrims_natOp op hop hs xs hl
  exact ⟨g, hg, by rw [hgx, gI_num op xs hl]⟩

end LcnfProof.PassB.N
