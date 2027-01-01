import EraseProof.MachineEnv.EnvBuildD
import EraseProof.MachineEnv.Assembly
import EraseProof.Machine.Iface2.OpTypes

/-!
# The check of the environment, with one generator run

`envD fs ks s` generates the typed environment of `s` with `frontGenD fs` and runs the two checks on it, `k1EnvB` (from which
`MachineSrc` follows) and `opTypesR` (from which `OpTypes` follows), each at the parameters `ks` in turn. An error says what is
rejected. `envCheckD` is the check as a Boolean, the form of a premise; `gen_of_envCheckD` is all that the compiler theorems
use of it, and holds for all lists.

A parameter of `ks` below `SlowW.wOff` is a depth, one above it a budget: a check that fails at a large depth does not end. Above
`SlowC.cOff` it is the budget of the checker `SlowC.recC`, which the driver uses: with the others the equations of `Nat.land` take
minutes.

Counterpart: none.
-/

open Middle.FrontProg.Closed

namespace EraseProof.MachineEnv.Lazy

open EraseProof.Machine.Iface2 (opTypesR)

/-- The generated environment of a source, with the two checks passed at some parameter. -/
abbrev EnvPassed (s : FrontSrc) : Type _ :=
  {r : FrontOK s // (∃ k, k1EnvB k r = true) ∧ ∃ k, opTypesR k r = true}

/-- **One generator run and the two checks of its result**, or what is rejected. -/
def envD (fs ks : List Nat) (s : FrontSrc) : Except String (EnvPassed s) :=
  match frontGenD fs s with
  | .error e => .error e
  | .ok r =>
    if h : ks.any (k1EnvB · r) = true then
      if ho : ks.any (opTypesR · r) = true then
        .ok ⟨r, (List.any_eq_true.1 h).imp fun _ h => h.2, (List.any_eq_true.1 ho).imp fun _ h => h.2⟩
      else .error "the types of Nat.beq and Nat.sub (opTypesR)"
    else .error "the checks of the kernel operations (k1EnvB)"

/-- **The premise of the compiler theorems on the environment.** -/
def envCheckD (fs ks : List Nat) (s : FrontSrc) : Bool :=
  match envD fs ks s with
  | .ok _ => true
  | .error _ => false

/-- **What the check gives**: a generated environment of the source that passes `k1EnvB` and `opTypesR`, each at some parameter. -/
theorem gen_of_envCheckD{fs ks : List Nat} {s : FrontSrc} (h : envCheckD fs ks s = true) :
    ∃ (r : FrontOK s) (k k' : Nat), k1EnvB k r = true ∧ opTypesR k' r = true := by
  unfold envCheckD at h
  split at h
  · rename_i r _
    obtain ⟨r, ⟨k, hk⟩, k', hk'⟩ := r
    exact ⟨r, k, k', hk, hk'⟩
  · cases h

/-- The fuels of the driver, tried in turn at each declaration. The option `fuel N` of the driver adds `N` at the end. A
declaration on `Char` compares `2 ^ 32` with its numeral; at 3000 it is refused in a minute, at 10000 it needs more than 10 GB. -/
def driverFuels : List Nat := [300, 3000]

/-- The parameters of the driver for the two checks: the checker `SlowC.recC` at two budgets, then the depth 300, which Lean's kernel can
evaluate (`Hydropus/Theorem.lean`, `Hydropus/IO/InstanceData.lean`). -/
def driverParams : List Nat := [EraseProof.ProgModel.SlowC.cOff + 3000, EraseProof.ProgModel.SlowC.cOff + 30000, 300]

end EraseProof.MachineEnv.Lazy
