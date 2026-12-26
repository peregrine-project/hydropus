import EraseProof.Machine.Iface4.Assemble
import EraseProof.Machine.NV.Progs
import EraseProof.MachineEnv.EvalAll

/-!
# The side conditions `satSideB` at test programs

`satSideFB view cfg e`: `satSideB` on the closure that `collectDepsMachine` computes for the main
term `e`. The kernel evaluates it at a `Nat.casesOn` program applied to `3`, a recursive program
applied to `2` and the literal `5` (`cases_satSideB`, `rec_satSideB`, `five_satSideB`): the premise
that `erasePureD_erasesMR_statementLSC` carries holds there. At the literal `2 ^ 62 + 1` the main
term's literal bound fails (`big_litBoundB`, `big_satSideB`). The condition that every collected
realised operation is axiomatized, in whose place `satSideB` has `RealisedAxV`, fails at the
closure of the `Nat.casesOn` program (`not_realisedAx_cases`).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open EraseProof.Machine.NV EraseProof.MachineEnv Middle.FrontProg.Inst Middle.FrontProg.Closed EraseProof.Test

namespace EraseProof.Machine.Iface4

/-! ## Axiomatization of every realised operation fails at the closures of the test programs -/

/-- Every collected realised operation is axiomatized, on the closure of a main term, as a check. -/
def realisedAxFB (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Bool :=
  match collectDepsMachine view cfg e with
  | .ok decls => decls.all fun ci => !(LcnfProof.PassB.N.natOpOf (toKername ci.name)).isSome ||
      axiomatized view cfg ci
  | .error _ => false

theorem realisedAxFB_of {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    {decls : List ConstantInfo} (hd : collectDepsMachine view cfg e = .ok decls)
    (h : Iface3.RealisedAx view cfg decls) : realisedAxFB view cfg e = true := by
  unfold realisedAxFB
  rw [hd, List.all_eq_true]
  intro ci hci
  cases hn : (LcnfProof.PassB.N.natOpOf (toKername ci.name)).isSome with
  | false => rfl
  | true => simp [h ci hci hn]

/-- The check fails at the `Nat.casesOn` program (kernel): the constructor `Nat.succ`, a realised operation
without value, is not axiomatized. -/
theorem cases_realisedAxFB : realisedAxFB casesS.view cfgK eCases = false := by decide +kernel

/-- **Axiomatization of every realised operation fails at the closure of the `Nat.casesOn`
program**; `RealisedAxV`
(`EnvFields.lean`) holds there (`cases_satSideB`). -/
theorem not_realisedAx_cases {decls : List ConstantInfo}
    (hd : collectDepsMachine casesS.view cfgK eCases = .ok decls) :
    ¬ Iface3.RealisedAx casesS.view cfgK decls := fun h => by
  have := realisedAxFB_of hd h
  rw [cases_realisedAxFB] at this
  cases this

end EraseProof.Machine.Iface4
