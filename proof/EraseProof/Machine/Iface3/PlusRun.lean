import EraseProof.Machine.Iface3.PlusEnv

/-!
# The kernel checks of the counterexample at `t6Plus 3`

`CollectMHyp`, `CasesShapeOK` and `SuccLamOK` of the program, and the run of the front with the
stored body of `t6Plus` failing `satT` (`t6Check`), evaluated by the kernel.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Test EraseProof.MachineEnv EraseProof.Machine.NV
open Pipeline Pipeline.Spec

namespace EraseProof.Machine.Iface3

theorem t6CollectB : collectMHypB t6S.P t6S.view t6S.cfg = true := by decide +kernel

theorem t6ShapeB : casesShapeB t6S.P = true := by decide +kernel

theorem t6SuccLamB : succLamOKB t6S.P eT6 = true := by decide +kernel

/-- The stored body of a constant fails `satT`. -/
def bodyUnsatB (lenv : GlobalDeclarations) (kn : Kername) : Bool :=
  match lookupConst lenv kn with
  | some cb => (match cb.cst_body with
    | some b => !LcnfProof.PassB.N.satT b
    | none => false)
  | none => false

/-- **The check on the run of the front**: the collection and `erasePureD` succeed and the stored
body of `t6Plus` fails `satT`. -/
def t6Check : Bool :=
  match collectDepsMachine t6S.view cfgK eT6 with
  | .error _ => false
  | .ok decls =>
    match erasePureD t6S.view cfgK decls eT6 with
    | .ok (.untyped lenv (some _), _) => bodyUnsatB lenv (toKername ``t6Plus)
    | .ok (.untyped _ none, _) => false
    | .error _ => false

theorem t6CheckB : t6Check = true := by decide +kernel

end EraseProof.Machine.Iface3
