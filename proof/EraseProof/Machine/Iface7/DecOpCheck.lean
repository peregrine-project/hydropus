import EraseProof.Machine.Iface7.DecOp
import EraseProof.MachineEnv.EvalFront
import LcnfProof.PassBN.EndToEnd

/-!
# Checks of `DecOpIn` and `DecDeclM`

`DecOpIn decls` says that the closure declares a realised operation with a `Decidable` result, and
`DecDeclM` that `Decidable` is declared as in Lean. The erasure theorem asks that the first implies
the second. This file gives computable checks for it.

`decOpsB decls`: some declaration of the closure has the kername of an operation of `natOps`
whose results are `Decidable`s (`kindOf op = 2`). `not_decOpIn_of_B`: when the check is false,
no declaration of the closure is a realised operation with a `Decidable` result (`f_kind`: the
results of an operation of kind `0` or `1` are numbers or `Bool`s).
`decDeclB` is a sound check of `DecDeclM` (`decDeclM_of_B`). `decTestB` asks that `decOpsB` is false
or `decDeclB` is true; it is a sound check of `DecOpIn decls → DecDeclM …` (`hdd_of_B`).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec EraseProof.MachineEnv

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Trav

/-- **The check**: some declaration of the closure has the kername of an operation of `natOps`
with `Decidable` results. Counterpart: none. -/
def decOpsB (decls : List ConstantInfo) : Bool :=
  decls.any fun ci => match natOpOf (toKername ci.name) with
    | some op => kindOf op == 2
    | none => false

/-- **No `Decidable`-valued realised operation when the check is false.** Counterpart: none. -/
theorem not_decOpIn_of_B {decls : List ConstantInfo} (h : decOpsB decls = false) :
    ¬ DecOpIn decls := by
  rintro ⟨c, ci, op, hc, hop, xs, hxs, b, hf⟩
  obtain ⟨hmem, hname⟩ := findDecl_eq_some hc
  have hop' : op ∈ natOps := List.mem_of_find?_eq_some hop
  have hk := f_kind op hop' xs hxs
  rcases kindOf_cases op with h0 | h1 | h2
  · obtain ⟨n, hn⟩ := hk.1 h0
    rw [hf] at hn
    cases hn
  · obtain ⟨b', hb⟩ := hk.2.1 h1
    rw [hf] at hb
    cases hb
  · have ht : decOpsB decls = true := List.any_eq_true.2 ⟨ci, hmem, by rw [hname, hop]; simp [h2]⟩
    rw [h] at ht
    cases ht

/-- **The check of `DecDeclM`**: `Decidable` is declared as in Lean. Counterpart: none. -/
def decDeclB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decide (IndIdOf (evalEnvOf view cfg decls) ``Decidable = some decInd) &&
    match findDecl decls ``Decidable.intro with
    | some (.ctorInfo cv) => cv.cidx == 0 && cv.induct == ``Decidable &&
        cv.numParams + cv.numFields == 3
    | _ => false

/-- **`decDeclB` is sound.** Counterpart: none. -/
theorem decDeclM_of_B {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (h : decDeclB view cfg decls = true) : DecDeclM (evalEnvOf view cfg decls) := by
  simp only [decDeclB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · rename_i cv hcv
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨h1, cv, hcv, h2.1.1, h2.1.2, h2.2⟩
  · cases h2

/-- **The check of `DecOpIn decls → DecDeclM …`**: no operation of the closure has `Decidable`
results, or `Decidable` is declared as in Lean. Counterpart: none. -/
def decTestB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  !decOpsB decls || decDeclB view cfg decls

/-- **`decTestB` is sound**: the premise `hdd` of the chain. Counterpart: none. -/
theorem hdd_of_B {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (h : decTestB view cfg decls = true) :
    DecOpIn decls → DecDeclM (evalEnvOf view cfg decls) := by
  intro hd
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact absurd hd (not_decOpIn_of_B (by simpa using h))
  · exact decDeclM_of_B h

/-- **The check on the closure of `Nat.ble 1 2`** (kernel evaluation). Counterpart: none. -/
theorem decOps_bleB : decOpsB ble_decls = false := by
  decide +kernel

/-- **The check on the closure of `k1ops 2`** (kernel evaluation). Counterpart: none. -/
theorem decOps_opsB : decOpsB opsP_decls = false := by
  decide +kernel

/-- **The premise `hdd` of the assembly on the closure of `Nat.ble 1 2`**, at every view and
configuration (no `Decidable`-valued operation is declared). Counterpart: none. -/
theorem hdd_ble (view : EnvView) (cfg : ErasureConfig) :
    DecOpIn ble_decls → DecDeclM (evalEnvOf view cfg ble_decls) :=
  fun h => absurd h (not_decOpIn_of_B decOps_bleB)

/-- **The premise `hdd` of the assembly on the closure of `k1ops 2`**, at every view and
configuration. Counterpart: none. -/
theorem hdd_ops (view : EnvView) (cfg : ErasureConfig) :
    DecOpIn opsP_decls → DecDeclM (evalEnvOf view cfg opsP_decls) :=
  fun h => absurd h (not_decOpIn_of_B decOps_opsB)

end EraseProof.Machine.Iface7
