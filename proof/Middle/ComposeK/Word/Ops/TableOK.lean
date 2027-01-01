import Middle.ComposeK.Word.Ops.Table
import Middle.Feat.UInt.Family

/-!
# The entries of the table satisfy their equations

**`wTable_ok`**. The equation of a form (`wForms`) is proved once, for every width `w ≤ 64`. A type is an instance: `TableIn` says that
the kernel table has the operations of the family `uintOpsAt` under its names.

Counterpart: none.
-/

open Lean EraseProof
open LcnfProof.PassB.N (natOpOf)
open AsmNat
open Middle.Feat.UInt

namespace Middle.Word

/-! ## The expressions -/

/-- The result of an operation on two expressions with numbers. -/
theorem res_nat2 {xs : List Nat} {n : Name} {op : NatOp} (ho : natOpOf (toKername n) = some op) (har : op.ar = 2) {a b : SExp} {x y : Nat}
    (ha : a.res xs = some (.nat x)) (hb : b.res xs = some (.nat y)) : (nat2 n a b).res xs = some (op.f (x :: y :: .nil)) := by
  simp only [nat2, SExp.res, ha, hb, Option.bind_some, resNat?, opRes, ho]
  rw [ite_eq_left (by rw [har]; rfl)]

theorem nat_op {op : NatOp} (h : op ∈ natOps) : natOpOf (toKername op.name) = some op := natOpOf_of_mem h

section
variable {xs : List Nat} {a b : SExp} {x y : Nat} (ha : a.res xs = some (.nat x)) (hb : b.res xs = some (.nat y))
include ha hb
theorem res_add : (nat2 ``Nat.add a b).res xs = some (.nat (x + y)) := res_nat2 (nat_op (op := opAdd) (by simp [natOps, natOpsN])) rfl ha hb
theorem res_sub : (nat2 ``Nat.sub a b).res xs = some (.nat (x - y)) := res_nat2 (nat_op (op := opSub) (by simp [natOps, natOpsN])) rfl ha hb
theorem res_mul : (nat2 ``Nat.mul a b).res xs = some (.nat (x * y)) := res_nat2 (nat_op (op := opMul) (by simp [natOps, natOpsN])) rfl ha hb
theorem res_div : (nat2 ``Nat.div a b).res xs = some (.nat (x / y)) := res_nat2 (nat_op (op := opDiv) (by simp [natOps, natOpsN])) rfl ha hb
theorem res_mod : (nat2 ``Nat.mod a b).res xs = some (.nat (x % y)) := res_nat2 (nat_op (op := opMod) (by simp [natOps, natOpsN])) rfl ha hb
theorem res_land : (nat2 ``Nat.land a b).res xs = some (.nat (x &&& y)) := res_nat2 (nat_op (op := opLand) (by simp [natOps, natOpsN])) rfl ha hb
theorem res_lor : (nat2 ``Nat.lor a b).res xs = some (.nat (x ||| y)) := res_nat2 (nat_op (op := opLor) (by simp [natOps, natOpsN])) rfl ha hb
theorem res_xor : (nat2 ``Nat.xor a b).res xs = some (.nat (x ^^^ y)) := res_nat2 (nat_op (op := opXor) (by simp [natOps, natOpsN])) rfl ha hb
theorem res_shl : (nat2 ``Nat.shiftLeft a b).res xs = some (.nat (x <<< y)) :=
  res_nat2 (nat_op (op := opShiftLeft) (by simp [natOps, natOpsN])) rfl ha hb
theorem res_shr : (nat2 ``Nat.shiftRight a b).res xs = some (.nat (x >>> y)) :=
  res_nat2 (nat_op (op := opShiftRight) (by simp [natOps, natOpsN])) rfl ha hb
theorem res_ble : (nat2 ``Nat.ble a b).res xs = some (.bool (Nat.ble x y)) := res_nat2 (nat_op (op := opBle) (by simp [natOps, natOpsN])) rfl ha hb
theorem res_decEq : (nat2 ``Nat.decEq a b).res xs = some (.dec (x == y)) := res_nat2 (nat_op (op := opDecEq) (by simp [natOps, natOpsN])) rfl ha hb
end

theorem res_lit (xs : List Nat) (n : Nat) : (SExp.lit n).res xs = some (.nat n) := rfl
theorem res_arg0 (x : Nat) (xs : List Nat) : (SExp.arg 0).res (x :: xs) = some (.nat x) := rfl
theorem res_arg1 (x y : Nat) (xs : List Nat) : (SExp.arg 1).res (x :: y :: xs) = some (.nat y) := rfl

/-! ## Arithmetic -/

theorem mod_w64 {w x : Nat} (hw : w ≤ 64) (h : x < 2 ^ w) : x % w64 = x :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw))

theorem mod_w64_w {w : Nat} (hw : w ≤ 64) (x : Nat) : x % w64 % 2 ^ w = x % 2 ^ w :=
  Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hw)

theorem ones_xor {w x : Nat} (h : x < 2 ^ w) : (2 ^ w - 1) ^^^ x = 2 ^ w - 1 - x := by
  have e := BitVec.toNat_not (x := BitVec.ofNat w x)
  rw [← BitVec.allOnes_xor, BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at e
  exact e

theorem ble_succ (a b : Nat) : Nat.ble (a + 1) b = decide (a < b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]; rfl

theorem ble_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

/-! ## An entry from the operation of the family -/

/-- The operation that the kernel table has under a name is that of the family. -/
theorem entry_ok {t : WTy} (hT : TableIn t.name t.w) {s : String} {fn : Name} {ks : List WK} {r : WK} {e : SExp} {op op₀ : NatOp}
    (h₀ : op₀ ∈ uintOpsAt t.name t.w) (hn : op₀.name = .str t.name s) (hf : (natOps.find? fun op => op.name == t.name.str s) = some op)
    (har : op₀.ar = ks.length) (heq : ∀ xs, ArgsIn ks xs → ResIn r (e.res xs) (op₀.f xs)) : (⟨fn, ks, r, e, op⟩ : WEntry).OK := by
  obtain ⟨op', hm, hn', ha', hf'⟩ := hT op₀ h₀
  have := find?_name_of_nodup natOps_nodup hm
  rw [hn', hn] at this
  obtain rfl := Option.some.inj (hf.symm.trans this)
  exact ⟨natOpOf_of_mem hm, ha'.trans har, fun xs h => by show ResIn r (e.res xs) (op.f xs); rw [hf']; exact heq xs h⟩

/-- The numbers of one word, and of two. -/
theorem args1 {t : WTy} {P : List Nat → Prop} (h : ∀ x, x < 2 ^ t.w → P (x :: .nil)) : ∀ xs, ArgsIn (.word t :: .nil) xs → P xs
  | [x], hx => h x hx.1
  | [], hx => hx.elim
  | _ :: _ :: _, hx => hx.2.elim

theorem args2 {t : WTy} {P : List Nat → Prop} (h : ∀ x y, x < 2 ^ t.w → y < 2 ^ t.w → P (x :: y :: .nil)) :
    ∀ xs, ArgsIn (.word t :: .word t :: .nil) xs → P xs
  | [x, y], hx => h x y hx.1 hx.2.1
  | [], hx => hx.elim
  | [_], hx => hx.2.elim
  | _ :: _ :: _ :: _, hx => hx.2.2.elim

theorem argsN {P : List Nat → Prop} (h : ∀ x, P (x :: .nil)) : ∀ xs, ArgsIn (.nat :: .nil) xs → P xs
  | [x], _ => h x
  | [], hx => hx.elim
  | _ :: _ :: _, hx => hx.elim

/-! ## The forms -/

/-- **The entries of a type of at most 64 bits satisfy their equations.** -/
theorem wEntries_ok {t : WTy} (hw : t.w ≤ 64) (hT : TableIn t.name t.w) : ∀ E ∈ wEntries t, E.OK := by
  intro E hE
  simp only [wEntries, List.mem_filterMap, Option.map_eq_some_iff] at hE
  obtain ⟨⟨s, ks, r, e⟩, hm, op, hf, rfl⟩ := hE
  have h2 : 0 < 2 ^ t.w := Nat.two_pow_pos _
  simp only [wForms, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine entry_ok hT (op₀ := opU1 _ _) (by simp only [uintOpsAt]; exact .head _) rfl hf rfl (argsN fun x => ?_)
    rw [res_mod (res_arg0 x _) (res_lit _ _)]
    exact ⟨(mod_w64_w hw x).symm, Nat.mod_lt _ h2⟩
  · refine entry_ok hT (op₀ := opU1 _ _) (by simp only [uintOpsAt]; exact .tail _ (.head _)) rfl hf rfl (args1 fun x hx => ?_)
    rw [res_arg0]
    show x = x % w64 % 2 ^ t.w
    rw [mod_w64 hw hx, Nat.mod_eq_of_lt hx]
  · refine entry_ok hT (op₀ := opU2 _ _) (by simp only [uintOpsAt]; iterate 2 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_mod (res_add (res_arg0 x _) (res_arg1 x y _)) (res_lit _ _)]
    refine ⟨?_, Nat.mod_lt _ h2⟩
    show _ = (x % w64 % 2 ^ t.w + y % w64 % 2 ^ t.w) % 2 ^ t.w
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine entry_ok hT (op₀ := opU2 _ _) (by simp only [uintOpsAt]; iterate 3 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_mod (res_add (res_sub (res_lit _ _) (res_arg1 x y _)) (res_arg0 x _)) (res_lit _ _)]
    refine ⟨?_, Nat.mod_lt _ h2⟩
    show _ = (2 ^ t.w - y % w64 % 2 ^ t.w + x % w64 % 2 ^ t.w) % 2 ^ t.w
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine entry_ok hT (op₀ := opU2 _ _) (by simp only [uintOpsAt]; iterate 4 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_mod (res_mul (res_arg0 x _) (res_arg1 x y _)) (res_lit _ _)]
    refine ⟨?_, Nat.mod_lt _ h2⟩
    show _ = x % w64 % 2 ^ t.w * (y % w64 % 2 ^ t.w) % 2 ^ t.w
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine entry_ok hT (op₀ := opU2 _ _) (by simp only [uintOpsAt]; iterate 5 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_div (res_arg0 x _) (res_arg1 x y _)]
    refine ⟨?_, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx⟩
    show _ = x % w64 % 2 ^ t.w / (y % w64 % 2 ^ t.w)
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine entry_ok hT (op₀ := opU2 _ _) (by simp only [uintOpsAt]; iterate 6 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_mod (res_arg0 x _) (res_arg1 x y _)]
    refine ⟨?_, Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx⟩
    show _ = x % w64 % 2 ^ t.w % (y % w64 % 2 ^ t.w)
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine entry_ok hT (op₀ := opU2 _ _) (by simp only [uintOpsAt]; iterate 7 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_land (res_arg0 x _) (res_arg1 x y _)]
    refine ⟨?_, Nat.and_lt_two_pow _ hy⟩
    show _ = x % w64 % 2 ^ t.w &&& y % w64 % 2 ^ t.w
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine entry_ok hT (op₀ := opU2 _ _) (by simp only [uintOpsAt]; iterate 8 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_lor (res_arg0 x _) (res_arg1 x y _)]
    refine ⟨?_, Nat.or_lt_two_pow hx hy⟩
    show _ = x % w64 % 2 ^ t.w ||| y % w64 % 2 ^ t.w
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine entry_ok hT (op₀ := opU2 _ _) (by simp only [uintOpsAt]; iterate 9 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_xor (res_arg0 x _) (res_arg1 x y _)]
    refine ⟨?_, Nat.xor_lt_two_pow hx hy⟩
    show _ = x % w64 % 2 ^ t.w ^^^ y % w64 % 2 ^ t.w
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine entry_ok hT (op₀ := opU2 _ _) (by simp only [uintOpsAt]; iterate 10 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_mod (res_shl (res_arg0 x _) (res_mod (res_arg1 x y _) (res_lit _ _))) (res_lit _ _)]
    refine ⟨?_, Nat.mod_lt _ h2⟩
    show _ = (x % w64 % 2 ^ t.w) <<< (y % w64 % 2 ^ t.w % t.w) % 2 ^ t.w
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine entry_ok hT (op₀ := opU2 _ _) (by simp only [uintOpsAt]; iterate 11 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_shr (res_arg0 x _) (res_mod (res_arg1 x y _) (res_lit _ _))]
    refine ⟨?_, Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx⟩
    show _ = (x % w64 % 2 ^ t.w) >>> (y % w64 % 2 ^ t.w % t.w)
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine entry_ok hT (op₀ := opU1 _ _) (by simp only [uintOpsAt]; iterate 12 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args1 fun x hx => ?_)
    rw [res_xor (res_lit _ _) (res_arg0 x _), ones_xor hx]
    refine ⟨?_, by omega⟩
    show _ = 2 ^ t.w - 1 - x % w64 % 2 ^ t.w
    rw [mod_w64 hw hx, Nat.mod_eq_of_lt hx]
  · refine entry_ok hT (op₀ := opU1 _ _) (by simp only [uintOpsAt]; iterate 13 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args1 fun x hx => ?_)
    rw [res_mod (res_sub (res_lit _ _) (res_arg0 x _)) (res_lit _ _)]
    refine ⟨?_, Nat.mod_lt _ h2⟩
    show _ = (2 ^ t.w - x % w64 % 2 ^ t.w) % 2 ^ t.w
    rw [mod_w64 hw hx, Nat.mod_eq_of_lt hx]
  · refine entry_ok hT (op₀ := opUD _ _) (by simp only [uintOpsAt]; iterate 14 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_decEq (res_arg0 x _) (res_arg1 x y _)]
    show some _ = some (x % w64 % 2 ^ t.w == y % w64 % 2 ^ t.w)
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine entry_ok hT (op₀ := opUD _ _) (by simp only [uintOpsAt]; iterate 15 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_ble (res_add (res_arg0 x _) (res_lit _ _)) (res_arg1 x y _)]
    show some _ = some (decide (x % w64 % 2 ^ t.w < y % w64 % 2 ^ t.w))
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, ble_succ]
  · refine entry_ok hT (op₀ := opUD _ _) (by simp only [uintOpsAt]; iterate 16 apply List.Mem.tail
                                             exact .head _) rfl hf rfl (args2 fun x y hx hy => ?_)
    rw [res_ble (res_arg0 x _) (res_arg1 x y _)]
    show some _ = some (decide (x % w64 % 2 ^ t.w ≤ y % w64 % 2 ^ t.w))
    rw [mod_w64 hw hx, mod_w64 hw hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, ble_dec]

/-- **A conversion to a type of at most 64 bits satisfies its equation.** -/
theorem wConv_ok {t t' : WTy} (hw : t'.w ≤ 64) (hT : TableIn t'.name t'.w) {E : WEntry} (hE : wConv t t' = some E) : E.OK := by
  simp only [wConv, Option.map_eq_some_iff] at hE
  obtain ⟨op, hf, rfl⟩ := hE
  refine entry_ok hT (op₀ := opU1 _ _) (by simp only [uintOpsAt]; exact .head _) rfl hf rfl (args1 fun x hx => ?_)
  split
  · rename_i h
    have hx' : x < 2 ^ t'.w := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h)
    rw [res_arg0]
    refine ⟨?_, hx'⟩
    show x = x % w64 % 2 ^ t'.w
    rw [mod_w64 hw hx', Nat.mod_eq_of_lt hx']
  · rw [res_mod (res_arg0 x _) (res_lit _ _)]
    exact ⟨(mod_w64_w hw x).symm, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The types of the table: the width, and the operations in the kernel table. -/
theorem wTys_in : ∀ t ∈ wTys, t.w ≤ 64 ∧ TableIn t.name t.w := by
  simp only [wTys, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨by decide, tableIn_u64⟩, ⟨by decide, tableIn_u32⟩, ⟨by decide, tableIn_u16⟩, by decide, tableIn_u8⟩

/-- **The table satisfies its equations.** -/
theorem wTable_ok : ∀ E ∈ wTable, E.OK := by
  intro E hE
  rcases List.mem_append.mp hE with hE | hE
  · obtain ⟨t, ht, hE⟩ := List.mem_flatMap.mp hE
    exact wEntries_ok (wTys_in t ht).1 (wTys_in t ht).2 E hE
  · obtain ⟨t, -, hE⟩ := List.mem_flatMap.mp hE
    obtain ⟨t', ht', hE⟩ := List.mem_filterMap.mp hE
    have ht' := wTys_in t' (List.mem_filter.mp ht').1
    exact wConv_ok ht'.1 ht'.2 hE

end Middle.Word
