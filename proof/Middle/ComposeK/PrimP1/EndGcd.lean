import Middle.ComposeK.PrimP1.GcdEntry
import Middle.ComposeK.PrimP1.Gcd.ModA
import Middle.ComposeK.PrimP1.Gcd.ModB
import Middle.ComposeK.PrimP1.Gcd.ModC
import Middle.ComposeK.PrimP1.Gcd.ModD
import Middle.ComposeK.PrimP1.Gcd.ModE
import Middle.ComposeK.PrimP1.Gcd.ModF
import Middle.ComposeK.PrimP1.Gcd.ModG
import Middle.ComposeK.PrimP1.Gcd.GcdA
import Middle.ComposeK.PrimP1.Gcd.GcdB
import Middle.ComposeK.PrimP1.Gcd.GcdC
import Middle.ComposeK.PrimP1.Gcd.GcdD
import Middle.ComposeK.PrimP1.Gcd.GcdE
import Middle.ComposeK.PrimP1.Gcd.GcdF
import Middle.ComposeK.PrimP1.Gcd.GcdG
import Middle.ComposeK.PrimP1.Gcd.GcdH
import Middle.ComposeK.PrimP1.Gcd.GcdJ
import Middle.ComposeK.PrimP1.Gcd.Ops
import Middle.ComposeK.PrimP1.Gcd.OpsB
import Middle.ComposeK.PrimP1.Gcd.OpsC
import Middle.ComposeK.PrimP1.Gcd.DecEq
import Middle.ComposeK.PrimP1.Gcd.DecLt
import Middle.ComposeK.PrimP1.Gcd.DecLe
import Middle.ComposeK.PrimP1.Gcd.Main
import Middle.ComposeK.PrimP1.Gcd.Front
import Middle.ComposeK.PrimP1.Gcd.RestA
import Middle.ComposeK.PrimP1.Gcd.RestB
import Middle.ComposeK.PrimP1.Gcd.RestC

/-! # The compiler theorem at a program with `Nat.gcd`

`lean_veir_gcd`: the theorem at `gcdMain 6`, that is `Nat.gcd 6 4`, with the value `2`. It is `value_of_table` at
`gcdTable`, where the equation of `Nat.gcd` is the field of the entry `gcdSplitE`. The source `gcdA` has Lean's
definitions; the theorems that they mention are axioms of the compiled program (`gcdA_axioms`), as at
`divA`. The checks of `Nat.mod` and `Nat.gcd` are split into one run per judgement.

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Gcd

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18
open Middle.ComposeK.Iface19 (modEqOn)

/-- The check of the entry `modSplitE`. -/
theorem gcd_mod : ∀ i < 18, ∃ st, modEqOn (modJS st 300 gen_gcdA.props.2 i) D0.B = true := fun
    | 0, _ => ⟨_, mod0⟩
    | 1, _ => ⟨_, mod1⟩
    | 2, _ => ⟨_, mod2⟩
    | 3, _ => ⟨_, mod3⟩
    | 4, _ => ⟨_, mod4⟩
    | 5, _ => ⟨_, mod5⟩
    | 6, _ => ⟨_, mod6⟩
    | 7, _ => ⟨_, mod7⟩
    | 8, _ => ⟨_, mod8⟩
    | 9, _ => ⟨_, mod9⟩
    | 10, _ => ⟨_, mod10⟩
    | 11, _ => ⟨_, mod11⟩
    | 12, _ => ⟨_, mod12⟩
    | 13, _ => ⟨_, mod13⟩
    | 14, _ => ⟨_, mod14⟩
    | 15, _ => ⟨_, mod15⟩
    | 16, _ => ⟨_, mod16⟩
    | 17, _ => ⟨_, mod17⟩
    | n + 18, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 18 n))

/-- The check of the entry `gcdSplitE`. -/
theorem gcd_gcd : ∀ i < 18, ∃ st, gcdEqOn (gcdJ st 300 gen_gcdA.props.2 i) D0.E D0.B = true := fun
    | 0, _ => ⟨_, gcd0⟩
    | 1, _ => ⟨_, gcd1⟩
    | 2, _ => ⟨_, gcd2⟩
    | 3, _ => ⟨_, gcd3⟩
    | 4, _ => ⟨_, gcd4⟩
    | 5, _ => ⟨_, gcd5⟩
    | 6, _ => ⟨_, gcd6⟩
    | 7, _ => ⟨_, gcd7⟩
    | 8, _ => ⟨_, gcd8⟩
    | 9, _ => ⟨_, gcd9⟩
    | 10, _ => ⟨_, gcd10⟩
    | 11, _ => ⟨_, gcd11⟩
    | 12, _ => ⟨_, gcd12⟩
    | 13, _ => ⟨_, gcd13⟩
    | 14, _ => ⟨_, gcd14⟩
    | 15, _ => ⟨_, gcd15⟩
    | 16, _ => ⟨_, gcd16⟩
    | 17, _ => ⟨_, gcd17⟩
    | n + 18, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 18 n))

theorem gcd_checked : Checked D0.E gen_gcdA.props.2 D0.B gcdTable := by
  have h := gcd_none
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hpow, hdiv⟩, hshr⟩, hland⟩, hlor⟩, hxor⟩ := h
  intro e he
  simp only [gcdTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hxor, hlor, hland, gcd_gcd, gcd_mod, hshr, fun _ _ => ⟨.nil, divEqOn_of_none hdiv⟩, hpow,
    gcd_shl, gcd_mul, gcd_sub, gcd_beq, gcd_add, gcd_ble]

theorem gcd_env : EnvOkT gcdTable gcdA D0 where
  gen := litAt_of_okAt gen_gcdA
  names := gcd_names
  pre := gcd_pre
  sigma := gcd_sigma
  covers := covers_gcdTable gcd_all
  checked := gcd_checked
  dec := fun o ho => by
    simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact gcd_decEq
    · exact gcd_decLt
    · exact gcd_decLe
  fo := gcd_fo
  types := gcd_types

/-- **The compiler theorem at `Nat.gcd 6 4`, with the value `2`.** Counterpart: none. -/
theorem lean_veir_gcd : LeanVeirValue gcdA 3 2 :=
  value_of_table gcdTable_ok (fuel := 400) rfl gcd_env gcd_main gcd_hook gcd_value gcd_front gcd_run

end Middle.Prim.Gcd
