import EraseProof.MachineEnv.DivM5
import Middle.ComposeK.Iface17.ChainH
import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.CkptRun

/-!
# The compiler theorem with a value, with the environment generated in runs

A program with `<` or `≤` declares `Nat.decLe`, and with it Lean's proofs about `Nat.ble` (148 declarations
at `ltIf`). The kernel's generation of the environment in one run then needs more than
12 GB. It is cut into runs (`CkptGen.lean`); the checks on the last literal are those of `CkptOps.lean` and `CkptRun.lean`.
The program keeps Lean's own proofs.

* `leanVeirValue_of_okAt`: the theorem from the checks on the last literal;
* `value_of_test`: the theorem at many main terms over one environment.

A module that only evaluates a check should import `CkptGen`, `CkptOps` or `CkptRun` and not this file: this file imports the
whole compiler.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV EraseProof.MachineEnv.DivM
open EraseProof.ProgModel.Gen Pipeline.Spec
open Metalean (EnvWF Env Sigs)

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17

variable {s : FrontSrc} {L : CLit}

theorem genOn_of_okAt (h : OkAt s.P L) (hm : MainAt s L h.props.2) :
    GenOn s L.E h.props.2 L.B := by
  have hp := h.props
  obtain ⟨g, hA, hg⟩ := h
  exact frontGen_of_cLit hA hg hp hm.names hm.pre hm.main

/-- **The compiler theorem with a value from the checks on the literal of the last run.** Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one program. -/
theorem leanVeirValue_of_okAt {fuel n n₀ : Nat} (hcfg : s.cfg = cfgK) (h : OkAt s.P L)
    (hm : MainAt s L h.props.2) (he : EnvAt s L h.props.2)
    (hk : hookOn s L.ζ L.E h.props.2 L.B = true) (hv : evalOn s fuel n L.ζ L.E h.props.2 L.B = true)
    (hc : frontCHB s = true) (hr : (runKE n₀ s).isSome = true) : LeanVeirValue s n₀ n := by
  have hg := genOn_of_okAt h hm
  have h1 := k1EnvCheck_of_gen hg he.sigma (kernelOpsB_of_opsAt he.ops) he.fo
  have h2 := opTypes_of_gen hg he.types
  refine leanVeirValue_ofH3 (k := 300) (tk := 300) (k' := 300) (fuel := fuel) hcfg ?_
    (k1EnvRun_of_gen hg _ (hookOn s) (fun _ => rfl) hk)
    (k1EnvRun_of_gen hg _ (evalOn s fuel n) (fun _ => rfl) hv) hc hr
  unfold k1EnvCheck at h1
  unfold k1EnvRun at h2 ⊢
  split at h1
  · rename_i r hr'
    rw [hr'] at h2 ⊢
    exact Bool.and_eq_true_iff.2 ⟨h1, h2⟩
  · cases h1

/-! ## One environment, many main terms -/

/-- The source `s` with the main term `e`. The generated environment is that of `s`. -/
def withMain (s : FrontSrc) (e : Lean.Expr) : FrontSrc := { s with e := e }

/-- The checks that do not depend on the main term. -/
structure EnvOk (s : FrontSrc) (L : CLit) : Prop where
  gen : OkAt s.P L
  names : viewNamesB s.view s.names = true
  pre : (preDefsCheck 300 300 L.E L.B gen.props.2 s.view s.cfg s.P).toBool = true
  env : EnvAt s L gen.props.2

/-- The checks of the main term `e` with the value `n`. -/
structure TestOn {s : FrontSrc} {L : CLit} (h : EnvOk s L) (e : Lean.Expr) (n : Nat) : Prop where
  main : mainB 300 300 L.E L.B h.gen.props.2 e = true
  hook : hookOn (withMain s e) L.ζ L.E h.gen.props.2 L.B = true
  value : evalOn (withMain s e) 400 n L.ζ L.E h.gen.props.2 L.B = true
  front : frontCHB (withMain s e) = true
  run : (runKE 3 (withMain s e)).isSome = true

/-- **The compiler theorem at `e`, with the value `n`.** Counterpart: none. -/
theorem value_of_test {s : FrontSrc} {L : CLit} {h : EnvOk s L} {e : Lean.Expr} {n : Nat}
    (hcfg : s.cfg = cfgK) (t : TestOn h e n) : LeanVeirValue (withMain s e) 3 n :=
  leanVeirValue_of_okAt (s := withMain s e) (L := L) (fuel := 400) hcfg h.gen
    ⟨h.names, h.pre, t.main⟩ ⟨h.env.sigma, h.env.ops, h.env.fo, h.env.types⟩ t.hook t.value t.front t.run

end Middle.ComposeK.Iface18
