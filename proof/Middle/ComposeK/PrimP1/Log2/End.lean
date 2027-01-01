import Middle.ComposeK.PrimP1.FrontTable
import Middle.ComposeK.PrimP1.Log2.Entry
import Middle.ComposeK.PrimP1.Log2.ChkA
import Middle.ComposeK.PrimP1.Log2.ChkB
import Middle.ComposeK.PrimP1.Log2.ChkC
import Middle.ComposeK.PrimP1.Log2.ChkD
import Middle.ComposeK.PrimP1.Log2.ChkE
import Middle.ComposeK.PrimP1.Log2.ChkF
import Middle.ComposeK.PrimP1.Log2.ChkG
import Middle.ComposeK.PrimP1.Log2.ChkH
import Middle.ComposeK.PrimP1.Log2.ChkI
import Middle.ComposeK.PrimP1.Log2.ChkJ
import Middle.ComposeK.PrimP1.Log2.ChkK
import Middle.ComposeK.PrimP1.Log2.ChkL
import Middle.ComposeK.PrimP1.Log2.ChkM
import Middle.ComposeK.PrimP1.Log2.ChkN
import Middle.ComposeK.PrimP1.Log2.Front

/-! # The compiler theorem at a program with `Nat.log2`

`lean_veir_log2`: the theorem at `log2Main 6`, that is `Nat.log2 6`, with the value `2`. The equation of `Nat.log2` is the
field of the entry `log2E`; its wrapper in `goodW` has one parameter (`E2E.NatW.war`). `front_log2`: the front part,
which does not use the wrapper.

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Log2

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

/-- The check of the entry `log2E`. -/
theorem log2_log2 : ∀ i < 7, log2EqOn (log2J 300 gen_log2A.props.2 L0.B i) L0.E L0.B = true := fun
  | 0, _ => log2_0
  | 1, _ => log2_1
  | 2, _ => log2_2
  | 3, _ => log2_3
  | 4, _ => log2_4
  | 5, _ => log2_5
  | 6, _ => log2_6
  | n + 7, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 7 n))

/-- The check of the entry `divSplitE`. -/
theorem log2_div : ∀ i < 13, ∃ st, divEqOn (divJS st 300 gen_log2A.props.2 i) L0.B = true := fun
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

/-- The check of an entry for `Nat.gcd` at a program without it. -/
theorem gcdEqOn_of_none {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {chk : GcdFix.GAtoms ζ → Bool} (h : (B ``Nat.gcd).isNone = true) : gcdEqOn chk E B = true := by
  unfold gcdEqOn
  rw [Option.isNone_iff_eq_none.1 h]

theorem log2_checked : Checked L0.E gen_log2A.props.2 L0.B log2Table := by
  have h := log2_none
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hpow, hshr⟩, hmod⟩, hland⟩, hlor⟩, hxor⟩ := h
  intro e he
  simp only [log2Table, gcdTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [log2_log2, hxor, hlor, hland, fun _ _ => ⟨.nil, gcdEqOn_of_none log2_nogcd⟩,
    fun _ _ => ⟨.nil, modEqOn_of_none hmod⟩, hshr,
    log2_div, hpow, log2_shl, log2_mul, log2_sub, log2_beq, log2_add, log2_ble]

theorem log2_env : EnvOkT log2Table log2A L0 where
  gen := litAt_of_okAt gen_log2A
  names := log2_names
  pre := log2_pre
  sigma := log2_sigma
  covers := covers_log2Table log2_noK
  checked := log2_checked
  dec := fun o ho => by
    simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact log2_decEq
    · exact log2_decLt
    · exact log2_decLe
  fo := log2_fo
  types := log2_types

/-- **The front part of the compiler theorem at `Nat.log2 6`, with the value `2`.** Counterpart: none. -/
theorem front_log2 : FrontValue log2A 2 :=
  frontValue_of_table log2Table_ok (fuel := 400) log2_env log2_main log2_value

/-- **The compiler theorem at `Nat.log2 6`, with the value `2`.** Counterpart: none. -/
theorem lean_veir_log2 : LeanVeirValue log2A 3 2 :=
  value_of_table log2Table_ok (fuel := 400) rfl log2_env log2_main log2_hook log2_value log2_front log2_run

end Middle.Prim.Log2
