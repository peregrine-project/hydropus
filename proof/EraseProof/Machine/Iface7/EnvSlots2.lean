import EraseProof.Machine.Iface7.EnvSlots
import EraseProof.Machine.Iface6.ScopeT

/-!
# The premise `hall` of the bundle from the front facts

`hall_of_src`: the premise `hall` of the bundle (a realised operation of `NatIntX` other than
`Int.neg` and the dummy that is an inductive of the closure has a one-member block) holds
outright on a closure of a program with `ProgEnv`: such an operation is no inductive at all. The
kernel table's constants (`Nat.add`, `Nat.shiftLeft`, `Nat.sub`, `Nat.beq`, `Nat.ble`) would be
bound to a special Metalean head (`ProgEnv.lookup_ind`), which `MachineSrc.tableNS` excludes, and
`Nat.succ` is a constructor (`NatDecl`, a field of `MachineSrc`).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface6

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-- **No realised operation of `NatIntX` other than `Int.neg` and the dummy is an inductive of the
closure**, so the premise `hall` holds. Counterpart: none. -/
theorem hall_of_src {view : EnvView} {cfg : ErasureConfig} {P decls : List ConstantInfo}
    (henv : ProgEnv P ζ E B) (hsub : SubEnv decls P)
    (hNS : ∀ c op (bb : MBinding ζ), kernelOp? c = some op → B c = some bb → bb.isSpecial = false)
    (hnd : NatDecl (evalEnvOf view cfg P)) :
    ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ iv, findConst decls d = some (.inductInfo iv) → iv.all.length = 1 := by
  intro d hd hneg hdum iv hiv
  have hP : findDecl P d = some (.inductInfo iv) := Extend.findDecl_sub hsub hiv
  have hspecial : ∀ op, kernelOp? d = some op → False := by
    intro op hop
    obtain ⟨ι, η, s, hB, -⟩ := henv.lookup_ind hP
    have := hNS d op _ hop hB
    simp [MBinding.isSpecial] at this
  unfold NatIntX at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hspecial _ rfl).elim
  · exact (hspecial _ rfl).elim
  · exact (hspecial _ rfl).elim
  · exact (hspecial _ rfl).elim
  · exact absurd rfl hneg
  · obtain ⟨cv, hcv, -⟩ := hnd.2
    have : findDecl P ``Nat.succ = some (.ctorInfo cv) := hcv
    rw [hP] at this
    cases this
  · exact (hspecial _ rfl).elim
  · exact absurd rfl hdum

end

end EraseProof.Machine.Iface7
