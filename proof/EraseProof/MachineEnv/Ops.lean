import EraseProof.MachineEnv.BleOp
import EraseProof.MachineEnv.Binds
import EraseProof.MachineEnv.AddBeq
import EraseProof.MachineEnv.OpsMore
import EraseProof.MachineEnv.DecOp

/-!
# `KernelOpsDefeq` by a check

`kernelOpsB k E hE B` checks two things. Every constant of the kernel table that `B` binds is
`Nat.ble`, `Nat.add`, `Nat.beq`, one of `moreOps` (`OpsMore.lean`) or a comparison. The equations of
each of these that `B` binds hold, by the checker `SlowF` at fuel `k`. `kernelOps_of_B` gives
`OpEqAt` at every table constant that is no comparison; with `NatBinds`, `BoolBinds` and `EnvWF E`,
`kernelOpsDefeq_of_natOpEq` gives `KernelOpsDefeq` (`kernelOpsDefeq_of_B`). The equations of the
comparisons are checked by `decOpB` (`DecOp.lean`).

Counterpart: Metalean's `verifyOp` (`Checker/Fast/Acceleration/Verify.lean`), which checks an
operation's schemas when the environment declares it.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Metalean (Head ConstKind EnvWF)
open EraseProof.ProgModel.SlowF (holds_of_toBool)

namespace EraseProof.MachineEnv

variable {ζ : Metalean.Sigs}

/-- `OpEqAt` at `Nat.ble` from its three equations. -/
theorem opEqAt_ble {E : Metalean.Env ζ} {B : Binds ζ} {kind : ConstKind}
    {ηOp : Head ζ (.const kind 0)} {ηN : Head ζ (.inductive natSig)}
    {ηB : Head ζ (.inductive Metalean.Bool.sig)} (hb : B ``Nat.ble = some (.const ηOp))
    (hN : B ``Nat = some (.ind ηN 0)) (hBo : B ``Bool = some (.ind ηB 0))
    (hs : BleSchemas E ηN ηB ηOp) : OpEqAt E B ``Nat.ble opBle := by
  intro bc hbc
  rw [hb] at hbc
  cases hbc
  refine ⟨kind, ηOp, rfl, fun ηN' hN' => ?_⟩
  rw [hN] at hN'
  cases hN'
  refine .inl ⟨rfl, .inr ⟨Nat.ble, fun a b => rfl, fun ηB' hB' => ?_⟩⟩
  rw [hBo] at hB'
  cases hB'
  exact boolOpEq_ble hs

/-- The check of `Nat.ble`'s equations, when `B` binds it. -/
def bleEqB (k : Nat) (E : Metalean.Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.ble, B ``Nat, B ``Bool with
  | none, _, _ => true
  | some (.const (kind := _) (nl := nl) ηOp), some (.ind (ι := ι) ηN s),
      some (.ind (ι := ι₂) ηB s₂) =>
    if h : nl = 0 then
      match natSig? ι, boolSig? ι₂ with
      | some ⟨h1⟩, some ⟨h2⟩ => s.val == 0 && s₂.val == 0 && bleSchemasG k hE ηN h1 ηB h2 ηOp h
      | _, _ => false
    else false
  | _, _, _ => false

theorem opEqAt_ble_of_B {k : Nat} {E : Metalean.Env ζ} {hE : EnvWF E} {B : Binds ζ}
    (h : bleEqB k E hE B = true) : OpEqAt E B ``Nat.ble opBle := by
  unfold bleEqB at h
  split at h
  · rename_i _ _ _ hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i kind nl ηOp ι ηN s ι₂ ηB s₂ hb hN hBo
    split at h
    · rename_i hnl
      subst hnl
      split at h
      · rename_i h1 h2 _ _
        subst h1 h2
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hs, hs₂⟩, hc⟩ := h
        have e : s = 0 := Fin.ext hs
        have e₂ : s₂ = 0 := Fin.ext hs₂
        subst e e₂
        exact opEqAt_ble hb hN hBo (bleSchemas_of_G hc)
      · cases h
    · cases h
  · cases h

/-- **The check of the per-operation equalities**: a table constant that `B` binds is `Nat.ble`,
`Nat.add`, `Nat.beq`, in `moreOps`, or a comparison, and the equations of these hold where they are
bound (of the comparisons: `decOpB`). -/
def kernelOpsB (k : Nat) (E : Metalean.Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (B op.name).isNone) &&
    bleEqB k E hE B && addEqB k E hE B && beqEqB k E hE B && moreEqB k E hE B && decOpB k k E hE B

theorem kernelOps_of_B {k : Nat} {E : Metalean.Env ζ} {hE : EnvWF E} {B : Binds ζ}
    (h : kernelOpsB k E hE B = true) :
    ∀ c op, kernelOp? c = some op → decOp? c = none → OpEqAt E B c op := by
  intro c op hk hnd
  simp only [kernelOpsB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hall, hble⟩, hadd⟩, hbeq⟩, hmore⟩, -⟩ := h
  obtain ⟨hmem, rfl⟩ := kernelOp?_some hk
  by_cases hn : op.name = ``Nat.ble
  · have hop : op = opBle := by
      have h1 : kernelOp? ``Nat.ble = some opBle := rfl
      rw [← hn, hk] at h1
      exact Option.some.inj h1
    subst hop
    exact opEqAt_ble_of_B hble
  by_cases hn2 : op.name = ``Nat.add
  · have hop : op = opAdd := by
      have h1 : kernelOp? ``Nat.add = some opAdd := rfl
      rw [← hn2, hk] at h1
      exact Option.some.inj h1
    subst hop
    exact opEqAt_add_of_B hadd
  by_cases hn3 : op.name = ``Nat.beq
  · have hop : op = opBeq := by
      have h1 : kernelOp? ``Nat.beq = some opBeq := rfl
      rw [← hn3, hk] at h1
      exact Option.some.inj h1
    subst hop
    exact opEqAt_beq_of_B hbeq
  by_cases hn4 : op.name ∈ moreOps
  · exact moreOps_of_B hmore (opEqAt_add_of_B hadd) (opEqAt_ble_of_B hble) (opEqAt_beq_of_B hbeq)
      hk hn4
  · have := List.all_eq_true.1 hall op hmem
    simp only [Bool.or_eq_true, beq_iff_eq, hn, hn2, hn3, false_or, Option.isNone_iff_eq_none,
      List.contains_iff_mem, hn4, hnd, Option.isSome_none, Bool.false_eq_true] at this
    intro bc hbc
    rw [this] at hbc
    cases hbc

/-- **`KernelOpsDefeq` by the checks.** -/
theorem kernelOpsDefeq_of_B {k : Nat} {E : Metalean.Env ζ} {hE : EnvWF E} {B : Binds ζ}
    {lps : List Name} (h : kernelOpsB k E hE B = true) (hN : natBindsB B = true)
    (hBo : boolBindsB B = true) : KernelOpsDefeq E B lps :=
  kernelOpsDefeq_of_natOpEq hE (natBinds_of_B hN) (boolBinds_of_B hBo) (kernelOps_of_B h)

/-- The check of the comparisons is a part of `kernelOpsB`. -/
theorem decOpB_of_kernelOpsB {k : Nat} {E : Metalean.Env ζ} {hE : EnvWF E} {B : Binds ζ}
    (h : kernelOpsB k E hE B = true) : decOpB k k E hE B = true := by
  simp only [kernelOpsB, Bool.and_eq_true] at h
  exact h.2

end EraseProof.MachineEnv
