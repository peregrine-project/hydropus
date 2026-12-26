import Middle.ComposeK.PrimBits.End
import Middle.ComposeK.PrimBits.Hook
import Middle.ComposeK.PrimBits.Front
import Middle.ComposeK.PrimBits.Run
import Middle.ComposeK.PrimBits.ShrRun

/-! # The compiler theorem at `Nat.land 6 3`, `Nat.lor 6 3`, `Nat.xor 6 3`, `Nat.shiftRight 6 1`

`lean_veir_land`, `lean_veir_lor`, `lean_veir_xor`, `lean_veir_shiftRight`: the theorem with the values `2`, `7`, `5`,
`3`. The four share the environment and its checks (`bits_env`); each has its own main term, hook, front check and run.

What `LeanVeirValue` says of VeIR is under its conditions on the emitted module (`EmitRes`, `ParsedOK`), which are not proved here for
these programs, and it allows that the model of the run fails at every fuel. The runtime is the one that never frees. The operands are
boxes, so the runs do not reach the runtime's functions on limbs.

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

/-- **The compiler theorem at `Nat.land 6 3`, with the value `2`.** Counterpart: none. -/
theorem lean_veir_land : LeanVeirValue landA 3 2 :=
  value_of_table bitsTable_ok (fuel := 400) rfl (bits_env _) land_main land_hook land_value land_front land_run

/-- **The compiler theorem at `Nat.lor 6 3`, with the value `7`.** Counterpart: none. -/
theorem lean_veir_lor : LeanVeirValue lorA 3 7 :=
  value_of_table bitsTable_ok (fuel := 400) rfl (bits_env _) lor_main lor_hook lor_value lor_front lor_run

/-- **The compiler theorem at `Nat.xor 6 3`, with the value `5`.** Counterpart: none. -/
theorem lean_veir_xor : LeanVeirValue xorA 3 5 :=
  value_of_table bitsTable_ok (fuel := 400) rfl (bits_env _) xor_main xor_hook xor_value xor_front xor_run

/-- **The compiler theorem at `Nat.shiftRight 6 1`, with the value `3`.** Counterpart: none. -/
theorem lean_veir_shiftRight : LeanVeirValue shrA 3 3 :=
  value_of_table bitsTable_ok (fuel := 400) rfl (bits_env _) shr_main shr_hook shr_value shr_front shr_run

end Middle.Prim.Bits
