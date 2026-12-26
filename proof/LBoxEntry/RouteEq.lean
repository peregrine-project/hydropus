import LBoxEntry.Route

/-!
# `routeLB` after its source checks

The driver decides the source checks and runs the λ□ passes once, then the tail; `routeLB_eq_tail`
is the equation that makes this the same computation as `routeLB`.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E E2E.NatW E2E.NatE2E
open LcnfProof.PassB.N (RNatS)

namespace LBoxEntry

/-- **The checked route after its first stages.** If the program `p` passes the two source checks (`hs`: no
axioms, small integers, no binder named `limbs`; `hc`: the invariant of the λ□ passes and the check of the
realizer of `Nat`) and the λ□ passes return the program `pq'` (`hm`), then `routeLB l n p` is the result of the tail on
`pq'`, with the error of the tail marked as such. -/
theorem routeLB_eq_tail {l n : Nat} {p pq' : GlobalDeclarations × LBTerm}
    (hs : srcOK p.1 p.2 = true) (hc : Middle.LBoxNat.frontCheckR RNatS p = true)
    (hm : Middle.LBoxNat.m4ProgK keepAll n p = some pq') :
    routeLB l n p = (Middle.RouteFix.tailE l pq').mapError .tail := by
  unfold routeLB
  rw [hs, hc, hm]
  rfl

end LBoxEntry
