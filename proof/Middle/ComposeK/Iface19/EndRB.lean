import Middle.ComposeK.Iface18.Ckpt
import Middle.ComposeK.Iface19.EnvRS.Comp
import Middle.ComposeK.Iface19.EnvRS.Dec
import Middle.ComposeK.Iface19.EnvRS.DecLe
import Middle.ComposeK.Iface19.EnvRS.DecLt
import Middle.ComposeK.Iface19.EnvRS.Front
import Middle.ComposeK.Iface19.EnvRS.Hook
import Middle.ComposeK.Iface19.EnvRS.Ops
import Middle.ComposeK.Iface19.EnvRS.OpsB
import Middle.ComposeK.Iface19.EnvRS.OpsC
import Middle.ComposeK.Iface19.EnvRS.OpsModA
import Middle.ComposeK.Iface19.EnvRS.OpsModB
import Middle.ComposeK.Iface19.EnvRS.OpsModC
import Middle.ComposeK.Iface19.EnvRS.OpsModD
import Middle.ComposeK.Iface19.EnvRS.OpsModE
import Middle.ComposeK.Iface19.EnvRS.OpsModF
import Middle.ComposeK.Iface19.EnvRS.OpsModG
import Middle.ComposeK.Iface19.EnvRS.OpsModH
import Middle.ComposeK.Iface19.EnvRS.Rest
import Middle.ComposeK.Iface19.EnvRS.RestB
import Middle.ComposeK.Iface19.EnvRS.Val

/-!
# The compiler theorem at the benchmark `rbmap_beans`

`lean_veir_rbmap_beans`: the text of the benchmark, compiled by Lean with `backward.match.sparseCases false`
(`ProgsRBeans.lean`), at the argument `2`, with its value `1`. The benchmark's text is copyright (c) 2017 Microsoft
Corporation (Leonardo de Moura, Sebastian Ullrich), released under the Apache 2.0 license.

Counterpart: none (a test program).
-/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

/-- The equations of `Nat.mod`, from one run per judgement. -/
theorem rs_mod : ModGo.modEqB 300 U0.E gen_rsP.props.2 U0.B = true :=
  modEqB_of_parts fun
    | 0, _ => rs_mod0
    | 1, _ => rs_mod1
    | 2, _ => rs_mod2
    | 3, _ => rs_mod3
    | 4, _ => rs_mod4
    | 5, _ => rs_mod5
    | 6, _ => rs_mod6
    | 7, _ => rs_mod7
    | 8, _ => rs_mod8
    | 9, _ => rs_mod9
    | 10, _ => rs_mod10
    | 11, _ => rs_mod11
    | 12, _ => rs_mod12
    | 13, _ => rs_mod13
    | 14, _ => rs_mod14
    | 15, _ => rs_mod15
    | 16, _ => rs_mod16
    | 17, _ => rs_mod17
    | n + 18, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 18 n))

theorem rs_ops : OpsAt U0.E gen_rsP.props.2 U0.B where
  all := rs_all
  ble := rs_ble
  add := rs_add
  beq := rs_beq
  sub := rs_sub
  mul := rs_mul
  shl := rs_shl
  rest := by
    have h := rs_none
    simp only [Bool.and_eq_true] at h
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, rs_mod⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  dec := fun o ho => by
    simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact rs_decEq
    · exact rs_decLt
    · exact rs_decLe

theorem rs_env : EnvOk rsP U0 :=
  ⟨gen_rsP, rs_names, rs_pre, ⟨rs_sigma, rs_ops, rs_fo, rs_types⟩⟩

theorem rs_test : TestOn rs_env rsP.e 1 := ⟨rs_main, rs_hook, rs_value, rs_front, rs_run⟩

/-- **The benchmark `rbmap_beans` at `2` has the value `1`** in Lean and in VeIR. No hypotheses. For VeIR this means: for
every heap limit and every runtime, if the emitter gives a module whose start memory lies below `2 ^ 64` and whose
parsed form is validated, then its run returns a representation of `1`, or the model of the run fails at every
fuel (`LeanVeirValue`). -/
theorem lean_veir_rbmap_beans : LeanVeirValue rsP 3 1 := value_of_test rfl rs_test

end Middle.ComposeK.Iface19
