import EraseProof.MachineEnv.SubShl
import EraseProof.MachineEnv.PowShr
import EraseProof.MachineEnv.DivGo
import EraseProof.MachineEnv.ModGo
import EraseProof.MachineEnv.GcdFix
import EraseProof.MachineEnv.BitFix

/-!
# The table operations beyond `Nat.ble`, `Nat.add`, `Nat.beq`

`moreOps`: the table constants whose equations this file checks (`Nat.sub`, `Nat.mul`,
`Nat.shiftLeft`, `Nat.pow`, `Nat.div`, `Nat.shiftRight`, `Nat.mod`, `Nat.gcd`, `Nat.land`, `Nat.lor`,
`Nat.xor`); `moreEqB k E hE B`: the conjunction of their
checks on `B`; `moreOps_of_B`: `OpEqAt` at each of them, given `OpEqAt` at `Nat.add` (through which
`Nat.mul` steps; `Nat.shiftLeft` and `Nat.pow` step through `Nat.mul`) and at `Nat.ble` (which decides
the branches of `Nat.div.go`, `Nat.modCore.go` and `Nat.mod`; `Nat.shiftRight` steps through
`Nat.div`; `Nat.bitwise` through `Nat.div`, `Nat.mod`, `Nat.add`) and at `Nat.beq` (which decides the
branches of `Nat.gcd`, `Nat.bitwise` and `WellFounded.Nat.eager`).
`kernelOpsB` (`Ops.lean`) admits a bound table constant when it is one of `Nat.ble`, `Nat.add`,
`Nat.beq`, in `moreOps`, or a comparison.

Counterpart: Metalean's `verifySub`, `verifyMul`, `verifyShiftLeft`,
`verifyPow`, `Div.verify`, `verifyShiftRight`, `Mod.verify` (`Checker/Fast/Acceleration/Sub.lean`,
`Mul.lean`, `ShiftLeft.lean`, `Pow.lean`, `Div.lean`, `ShiftRight.lean`, `Mod.lean`), `NatFix`
with `Gcd.lean` and `Bitwise.lean`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (EnvWF)

namespace EraseProof.MachineEnv

variable {ζ : Metalean.Sigs}

/-- The table constants covered by `moreEqB`. -/
def moreOps : List Name :=
  [``Nat.sub, ``Nat.mul, ``Nat.shiftLeft, ``Nat.pow, ``Nat.div, ``Nat.shiftRight, ``Nat.mod,
    ``Nat.gcd, ``Nat.land, ``Nat.lor, ``Nat.xor]

/-- The checks of the equations of the operations of `moreOps` that `B` binds. -/
def moreEqB (k : Nat) (E : Metalean.Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  subEqB k E hE B && mulEqB k E hE B && shlEqB k E hE B && powEqB k E hE B &&
    DivGo.divEqB k E hE B && shrEqB k E hE B && ModGo.modEqB k E hE B && GcdFix.gcdEqB k E hE B &&
    BitFix.bitEqB k E hE B ``Nat.land and && BitFix.bitEqB k E hE B ``Nat.lor or &&
    BitFix.bitEqB k E hE B ``Nat.xor bne

theorem moreOps_of_B {k : Nat} {E : Metalean.Env ζ} {hE : EnvWF E} {B : Binds ζ}
    (h : moreEqB k E hE B = true) (hadd : OpEqAt E B ``Nat.add opAdd)
    (hble : OpEqAt E B ``Nat.ble opBle) (hbeq : OpEqAt E B ``Nat.beq opBeq) {c : Name} {op : NatOp}
    (hk : kernelOp? c = some op) (hc : c ∈ moreOps) : OpEqAt E B c op := by
  simp only [moreEqB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, hmul⟩, hshl⟩, hpow⟩, hdiv⟩, hshr⟩, hmod⟩, hgcd⟩, hland⟩, hlor⟩, hxor⟩ := h
  have hmul' := opEqAt_mul_of_B hmul hadd
  have hdiv' := DivGo.opEqAt_div_of_B hdiv (opEqAt_sub_of_B hsub) hble
  simp only [moreOps, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hmod' := ModGo.opEqAt_mod_of_B hmod (opEqAt_sub_of_B hsub) hble
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 : kernelOp? ``Nat.sub = some opSub := rfl
    rw [h1] at hk
    cases hk
    exact opEqAt_sub_of_B hsub
  · have h1 : kernelOp? ``Nat.mul = some opMul := rfl
    rw [h1] at hk
    cases hk
    exact hmul'
  · have h1 : kernelOp? ``Nat.shiftLeft = some opShiftLeft := rfl
    rw [h1] at hk
    cases hk
    exact opEqAt_shl_of_B hshl hmul'
  · have h1 : kernelOp? ``Nat.pow = some opPow := rfl
    rw [h1] at hk
    cases hk
    exact opEqAt_pow_of_B hpow hmul'
  · have h1 : kernelOp? ``Nat.div = some opDiv := rfl
    rw [h1] at hk
    cases hk
    exact hdiv'
  · have h1 : kernelOp? ``Nat.shiftRight = some opShiftRight := rfl
    rw [h1] at hk
    cases hk
    exact opEqAt_shr_of_B hshr hdiv'
  · have h1 : kernelOp? ``Nat.mod = some opMod := rfl
    rw [h1] at hk
    cases hk
    exact hmod'
  · have h1 : kernelOp? ``Nat.gcd = some opGcd := rfl
    rw [h1] at hk
    cases hk
    exact GcdFix.opEqAt_gcd_of_B hgcd hmod' hbeq
  · have h1 : kernelOp? ``Nat.land = some opLand := rfl
    rw [h1] at hk
    cases hk
    exact BitFix.opEqAt_bit_of_B hland rfl (fun _ _ => rfl) hmod' hbeq hdiv' hadd
  · have h1 : kernelOp? ``Nat.lor = some opLor := rfl
    rw [h1] at hk
    cases hk
    exact BitFix.opEqAt_bit_of_B hlor rfl (fun _ _ => rfl) hmod' hbeq hdiv' hadd
  · have h1 : kernelOp? ``Nat.xor = some opXor := rfl
    rw [h1] at hk
    cases hk
    exact BitFix.opEqAt_bit_of_B hxor rfl (fun _ _ => rfl) hmod' hbeq hdiv' hadd

end EraseProof.MachineEnv
