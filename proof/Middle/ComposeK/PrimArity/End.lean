import Middle.ComposeK.PrimP1.FrontTable
import Middle.ComposeK.PrimArity.ChkA
import Middle.ComposeK.PrimArity.ChkB
import Middle.ComposeK.PrimArity.ChkC
import Middle.ComposeK.PrimArity.ChkD
import Middle.ComposeK.PrimArity.ChkE
import Middle.ComposeK.PrimArity.ChkF
import Middle.ComposeK.PrimArity.ChkK
import Middle.ComposeK.PrimArity.ChkS
import Middle.ComposeK.PrimArity.DivA
import Middle.ComposeK.PrimArity.DivB
import Middle.ComposeK.PrimArity.DivC
import Middle.ComposeK.PrimArity.Front

/-! # The compiler theorem at a program with kernels of three and five arguments

`lean_veir_arity`: **the theorem at `arityMain 20`, with the value `59`.** The program calls a kernel with three arguments
and one with five, applies the second partially and passes it as a value. The equations of the two kernels are proved from
their Lean definitions (`arity_subShift`, `arity_subMulAddShift`), and no premise is left. `front_arity`: the front part.

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Arity

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

/-- The check of the entry `divSplitE`. -/
theorem arity_div : ∀ i < 13, ∃ st, divEqOn (divJS st 300 gen_arityA.props.2 i) L0.B = true := fun
    | 0, _ => ⟨_, div0⟩
    | 1, _ => ⟨_, div1⟩
    | 2, _ => ⟨_, div2⟩
    | 3, _ => ⟨_, div3⟩
    | 4, _ => ⟨_, div4⟩
    | 5, _ => ⟨_, div5⟩
    | 6, _ => ⟨_, div6⟩
    | 7, _ => ⟨_, div7⟩
    | 8, _ => ⟨_, div8⟩
    | 9, _ => ⟨_, div9⟩
    | 10, _ => ⟨_, div10⟩
    | 11, _ => ⟨_, div11⟩
    | 12, _ => ⟨_, div12⟩
    | n + 13, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 13 n))

theorem isNone_of {n : Name} (h : n ∈ [``Nat.log2, ``Nat.gcd, ``Nat.mod, ``Nat.pow, ``Nat.land, ``Nat.lor, ``Nat.xor]) :
    L0.B n = none := Option.isNone_iff_eq_none.1 (List.all_eq_true.1 arity_none n h)

theorem arity_checked : Checked L0.E gen_arityA.props.2 L0.B kernTable := by
  intro e he
  simp only [kernTable, natSplitTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact arity_subShift
  · exact arity_subMulAddShift
  · intro bc hb
    rw [Option.isNone_iff_eq_none.1 arity_noSha] at hb
    cases hb
  · intro i _
    unfold Log2.log2EqOn
    rw [isNone_of (by simp)]
  · show BitFix.bitEqB 300 L0.E _ L0.B ``Nat.xor bne = true
    unfold BitFix.bitEqB
    rw [isNone_of (by simp)]
  · show BitFix.bitEqB 300 L0.E _ L0.B ``Nat.lor or = true
    unfold BitFix.bitEqB
    rw [isNone_of (by simp)]
  · show BitFix.bitEqB 300 L0.E _ L0.B ``Nat.land and = true
    unfold BitFix.bitEqB
    rw [isNone_of (by simp)]
  · intro _ _
    refine ⟨.nil, ?_⟩
    unfold gcdEqOn
    rw [isNone_of (by simp)]
  · exact fun _ _ => ⟨.nil, modEqOn_of_none (Option.isNone_iff_eq_none.2 (isNone_of (by simp)))⟩
  · exact ⟨_, arity_shr⟩
  · exact arity_div
  · show powEqB 300 L0.E _ L0.B = true
    unfold powEqB
    rw [isNone_of (by simp)]
  · exact arity_shl
  · exact arity_mul
  · exact arity_sub
  · exact arity_beq
  · exact arity_add
  · exact arity_ble

theorem arity_env : EnvOkT kernTable arityA L0 where
  gen := litAt_of_okAt gen_arityA
  names := arity_names
  pre := arity_pre
  sigma := arity_sigma
  covers := covers_kernTable
  checked := arity_checked
  dec := fun o ho => by
    simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact arity_decEq
    · exact arity_decLt
    · exact arity_decLe
  fo := arity_fo
  types := arity_types

/-- **The front part of the compiler theorem at `arityMain 20`, with the value `59`.** Counterpart: none. -/
theorem front_arity : FrontValue arityA 59 :=
  frontValue_of_table kernTable_ok (fuel := 400) arity_env arity_main arity_value

/-- **The compiler theorem at `arityMain 20`, with the value `59`.** Counterpart: none. -/
theorem lean_veir_arity : LeanVeirValue arityA 3 59 :=
  value_of_table kernTable_ok (fuel := 400) rfl arity_env arity_main arity_hook arity_value arity_front arity_run

end Middle.Prim.Arity
