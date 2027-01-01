import Middle.ComposeK.PrimP1.FrontTable
import Middle.ComposeK.PrimBits.Ops
import Middle.ComposeK.PrimBits.ChkA
import Middle.ComposeK.PrimBits.ChkB
import Middle.ComposeK.PrimBits.ChkC
import Middle.ComposeK.PrimBits.ChkD
import Middle.ComposeK.PrimBits.ChkE
import Middle.ComposeK.PrimBits.ChkF
import Middle.ComposeK.PrimBits.ChkG
import Middle.ComposeK.PrimBits.ChkH
import Middle.ComposeK.PrimBits.ChkI
import Middle.ComposeK.PrimBits.ChkJ
import Middle.ComposeK.PrimBits.ChkK
import Middle.ComposeK.PrimBits.Shr

/-! # The front part of the compiler theorem at `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftRight`

`front_land`, `front_lor`, `front_xor`, `front_shiftRight`: `Nat.land 6 3`, `Nat.lor 6 3`, `Nat.xor 6 3`,
`Nat.shiftRight 6 1` have the values `2`, `7`, `5`, `3` in the machine, through the front part. The four programs share one
environment and one set of checks.

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

/-- An operation that the program does not declare has its equation. -/
theorem opEqAt_of_none {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {c : Name} {op : AsmNat.NatOp}
    (h : (B c).isNone = true) : OpEqAt E B c op := fun bc hb => by simp [hb] at h

theorem bits_checked : Checked L0.E hE0 L0.B bitsTable := by
  have h := bits_none
  simp only [Bool.and_eq_true] at h
  refine checked_bitsTable fun op ho => ?_
  rcases List.mem_append.1 ho with ho | ho
  · exact opEqAt_of_none (List.all_eq_true.1 bits_noK op ho)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [eq_xor, eq_lor, eq_land, opEqAt_of_none h.1, opEqAt_of_none h.2, natOps0.mod, natOps0.shr, natOps0.div,
    natOps0.pow, natOps0.shl, natOps0.mul, natOps0.sub, natOps0.beq, natOps0.add, natOps0.ble]

/-- The conditions of the front part, for any main term: the sources differ in it only. -/
theorem bits_env (e : Lean.Expr) : EnvOkT bitsTable (bitsS e) L0 where
  gen := gen_bits e
  names := bits_names
  pre := bits_pre
  sigma := bits_sigma
  covers := covers_bitsTable
  checked := bits_checked
  dec := fun o ho => by
    simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact ⟨decEq_prop, decEq_pf, decEq_eqn⟩
    · exact ⟨decLt_prop, decLt_pf, decLt_eqn⟩
    · exact ⟨decLe_prop, decLe_pf, decLe_eqn⟩
  fo := bits_fo
  types := bits_types

/-- **The front part of the compiler theorem at `Nat.land 6 3`, with the value `2`.** Counterpart: none. -/
theorem front_land : FrontValue landA 2 := frontValue_of_table bitsTable_ok (fuel := 400) (bits_env _) land_main land_value

/-- **The front part of the compiler theorem at `Nat.lor 6 3`, with the value `7`.** Counterpart: none. -/
theorem front_lor : FrontValue lorA 7 := frontValue_of_table bitsTable_ok (fuel := 400) (bits_env _) lor_main lor_value

/-- **The front part of the compiler theorem at `Nat.xor 6 3`, with the value `5`.** Counterpart: none. -/
theorem front_xor : FrontValue xorA 5 := frontValue_of_table bitsTable_ok (fuel := 400) (bits_env _) xor_main xor_value

/-- **The front part of the compiler theorem at `Nat.shiftRight 6 1`, with the value `3`.** Counterpart: none. -/
theorem front_shiftRight : FrontValue shrA 3 :=
  frontValue_of_table bitsTable_ok (fuel := 400) (bits_env _) shr_main shr_value

end Middle.Prim.Bits
