import EraseProof.Machine.Iface3.T9Cex
import Pipeline.Spec.StatementsL

/-!
# The program `t6Plus 3` and its `FrontHyp`/`MachineSrc` check

The program of the counterexample of `PlusCex.lean` (`Nat.add 1` passed as a function), and the check on it, evaluated
by the kernel (a module of its own for the memory of the language server).

Counterpart: none (a test program).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Test EraseProof.MachineEnv EraseProof.Machine.NV
open Pipeline Pipeline.Spec

namespace EraseProof.Machine.Iface3

/-- Application of a function on `Nat`. -/
def t6App (f : Nat → Nat) (n : Nat) : Nat := f n

/-- `Nat.add 1` passed as a function: the realised operation `Nat.add` occurs with one argument. -/
def t6Plus (n : Nat) : Nat := t6App (Nat.add 1) n

/-- The root of the program of `t6Plus 3`. -/
def t6Root (n : Nat) : Bool := Nat.beq (t6Plus n) (k1nvOps n)

#fh_prog t6P := EraseProof.Machine.Iface3.t6Root 3

/-- `t6Plus 3`. -/
def eT6 : Lean.Expr := .app (.const ``t6Plus List.nil) (.lit (.natVal 3))

/-- The front source of `t6Plus 3`. -/
def t6S : FrontSrc := ⟨t6P_names, viewOf t6P_decls t6P_ext t6P_inl, cfgK, eT6⟩

/-- **`FrontHyp` and `MachineSrc` of the program of `t6Plus 3`** (the checks, kernel). -/
theorem t6EnvB : k1EnvCheck 300 300 300 t6S = true := by krfl

end EraseProof.Machine.Iface3
