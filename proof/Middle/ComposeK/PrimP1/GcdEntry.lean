import Middle.ComposeK.PrimP1.OpTable
import Middle.ComposeK.PrimP1.GcdSplit
import Middle.ComposeK.PrimP1.DivModStop

/-!
# `Nat.gcd` as an entry with its own equation

`gcdSplitE` is `Nat.gcd` with the check `gcdJ` (one run per judgement, some constants opaque) in place of `gcdEqB`, and
`modSplitE`, `divSplitE` are `Nat.mod` and `Nat.div` with the same kind of check; `gcdTable` is today's table with these
entries. No theorem of `OpTable.lean` changes.

Counterpart: none.
-/

open AsmNat Pipeline.Spec EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim

/-- `Nat.div`, with the equation from one run per judgement. -/
def divSplitE : OpEntry := ⟨opDiv, [opSub, opBle],
  fun _ hE B => ∀ i < 13, ∃ st, divEqOn (divJS st 300 hE i) B = true,
  fun h hd => opEqAt_div_of_JS h (hd opSub (by simp)) (hd opBle (by simp))⟩

/-- `Nat.mod`, with the equation from one run per judgement. -/
def modSplitE : OpEntry := ⟨opMod, [opSub, opBle],
  fun _ hE B => ∀ i < 18, ∃ st, Middle.ComposeK.Iface19.modEqOn (modJS st 300 hE i) B = true,
  fun h hd => opEqAt_mod_of_JS h (hd opSub (by simp)) (hd opBle (by simp))⟩

/-- `Nat.gcd`, with the equation from one run per judgement. -/
def gcdSplitE : OpEntry := ⟨opGcd, [opMod, opBeq],
  fun E hE B => ∀ i < 18, ∃ st, gcdEqOn (gcdJ st 300 hE i) E B = true,
  fun h hd => opEqAt_gcd_of_J h (hd opMod (by simp)) (hd opBeq (by simp))⟩

/-- Today's table with `gcdSplitE`, `modSplitE` and `divSplitE` for `Nat.gcd`, `Nat.mod` and `Nat.div`. -/
def gcdTable : List OpEntry :=
  [xorE, lorE, landE, gcdSplitE, modSplitE, shrE, divSplitE, powE, shlE, mulE, subE, beqE, addE, bleE]

theorem gcdTable_ok : TableOK gcdTable := by
  simp only [gcdTable, TableOK, xorE, lorE, landE, gcdSplitE, modSplitE, shrE, divSplitE, powE, shlE, mulE,
    subE, beqE, addE, bleE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, true_or, or_true, and_true, true_and, false_implies, implies_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The coverage test of `kernelOpsB` gives the coverage of `gcdTable`. -/
theorem covers_gcdTable {ζ : Metalean.Sigs} {B : Binds ζ}
    (h : (kernelOps.all fun op =>
      op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq || moreOps.contains op.name ||
        (decOp? op.name).isSome || (B op.name).isNone) = true) : Covers B gcdTable := by
  intro op hm
  have h1 := List.all_eq_true.1 h op hm
  simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at h1
  have key : ∀ op ∈ kernelOps, op.name = ``Nat.ble ∨ op.name = ``Nat.add ∨ op.name = ``Nat.beq ∨
      op.name ∈ moreOps → (gcdTable.any fun e => e.op.name == op.name) = true := by decide
  rcases h1 with ((((h1 | h1) | h1) | h1) | h1) | h1
  · exact .inl (key op hm (.inl (beq_iff_eq.1 h1)))
  · exact .inl (key op hm (.inr (.inl (beq_iff_eq.1 h1))))
  · exact .inl (key op hm (.inr (.inr (.inl (beq_iff_eq.1 h1)))))
  · exact .inl (key op hm (.inr (.inr (.inr (List.contains_iff_mem.1 h1)))))
  · exact .inr (.inl h1)
  · exact .inr (.inr h1)

end Middle.Prim
