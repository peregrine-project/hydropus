import Middle.ComposeK.Iface9.ChainT
import EraseProof.Machine.Iface7.DecOpCheck

/-!
# The bundle `NRPremisesT` on `Nat.ble 1 2` and `k1ops 2`

`frontChecksTB s`: the checks of `NRPremisesT` (`checksTB`) and `decOpsB` (false: no
`Decidable`-valued realised operation, which gives `hdd`) at every closure that
`collectDepsMachine` computes for the front source `s`. `nrPremisesT_of_front`: the bundle from the
check. The check holds on the front source of `Nat.ble 1 2` (kernel evaluation,
`frontChecksT_ble`), so the open step `TravMRStatementFNAt` holds at its front program
(`travMRStatementFNAt_ble`). The premise `CollectMHyp` fails on that closure, so the statement
holds there vacuously. On `k1ops 2` the check is false (`frontChecksT_ops_false`): the value of
`Bool.and` has a `Bool.rec` head, which the fragment excludes (`hrecQ`: the only recursor is
`Nat.rec`).

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.MachineEnv

namespace Middle.ComposeK.Iface9

open EraseProof.Machine.Iface7 EraseProof.Machine.Iface9

/-- The checks of `NRPremisesT` and of `hdd` at the closures of a front source. -/
def frontChecksTB (s : FrontSrc) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => checksTB s.P D s.view s.cfg s.e && !decOpsB D
  | .error _ => false

/-- **The bundle from the check.** Counterpart: none. -/
theorem nrPremisesT_of_front {s : FrontSrc} (h : frontChecksTB s = true) {D : List ConstantInfo}
    (hD : collectDepsMachine s.view s.cfg s.e = .ok D) : NRPremisesT s.P D s.view s.cfg s.e := by
  unfold frontChecksTB at h
  rw [hD] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨fun hd => absurd hd (not_decOpIn_of_B h.2), h.1⟩

/-- **The open step at a program from the check at its front source.** Counterpart: none. -/
theorem travMRStatementFNAt_of_front {s : FrontSrc} (h : frontChecksTB s = true) (p : FrontProg)
    (hP : p.P = s.P) (hv : p.view = s.view) (hc : p.cfg = s.cfg) (he : p.e = s.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesT p fun _ _ _ _ _ _ decls hcd _ _ _ _ _ _ => by
    have hD : collectDepsMachine s.view s.cfg s.e = .ok decls := by
      rw [← hv, ← hc, ← he]; exact hcd
    rw [hP, hv, hc, he]
    exact nrPremisesT_of_front h hD

set_option maxHeartbeats 0 in
/-- **The checks on the closures of `Nat.ble 1 2`** (kernel evaluation). Counterpart: none. -/
theorem frontChecksT_ble : frontChecksTB bleS = true := by decide +kernel

/-- **The open step at the front program of `Nat.ble 1 2`**, with every premise of the bundle
discharged: a front program with `FrontHyp` and `MachineSrc` whose traversal satisfies
`TravMRStatementFNAt`. The open step's premise `CollectMHyp` fails at this program, so the statement holds there vacuously. Counterpart: none. -/
theorem travMRStatementFNAt_ble :
    ∃ p : FrontProg, p.P = bleS.P ∧ p.view = bleS.view ∧ p.cfg = bleS.cfg ∧ p.lps = [] ∧
      p.e = bleS.e ∧ FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ ∧ TravMRStatementFNAt p := by
  obtain ⟨p, hP, hv, hc, hl, he, hF, hM⟩ := bleMachineSrc
  exact ⟨p, hP, hv, hc, hl, he, hF, hM, travMRStatementFNAt_of_front frontChecksT_ble p hP hv hc he⟩

set_option maxHeartbeats 0 in
/-- **The checks fail on the closure of `k1ops 2`** (kernel evaluation): the value of `Bool.and`,
`fun x y => Bool.rec (fun _ => Bool) false y x`, which the check asks in the fragment, has a
recursor head. Counterpart: none. -/
theorem frontChecksT_ops_false : frontChecksTB opsS = false := by decide +kernel

end Middle.ComposeK.Iface9
