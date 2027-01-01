import EraseProof.MachineEnv.DivM0
import EraseProof.MachineEnv.DivRepl

/-!
# Theorems as axioms of a program

The programs `gcd`, `log2`, `arity` and `bits` use `#ax_drop` and `axOf`. They are apart from `DivParts.lean`, so that a
program does not import the checks of the operations. Counterpart: none.
-/

open Lean Elab Command
open Erasure EraseProof Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst

namespace EraseProof.MachineEnv.DivM

/-- `#ax_drop x := c`: the names of the closure of `c` that only the proofs of theorems reach. Computed
at elaboration and not trusted: the environment check covers the program that results. -/
elab "#ax_drop " x:ident " := " c:ident : command => do
  let env ← getEnv
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  -- the view of `#fh_prog`: the bodies of the recursive definitions are those of the rule of `EqDef.lean`
  let view ← liftTermElabM <| visitView cn
  let ((), (_, o0)) := (visit view cn).run ({}, #[])
  let thms := o0.toList.filter fun n => match env.find? n with
    | some (.thmInfo _) => true
    | _ => false
  let ((), (_, o1)) :=
    (DivRepl.visitR view (thms.map fun n => (n, Lean.Expr.sort .zero)) cn).run ({}, #[])
  let ns ← getCurrNamespace
  liftCoreM <| addAndCompile <| .defnDecl
    { name := ns ++ x.getId, levelParams := List.nil, type := toTypeExpr (List Name),
      value := toExpr (o0.toList.filter fun n => !o1.contains n), hints := .abbrev, safety := .safe }

/-- A theorem as an axiom with its statement; every other declaration unchanged. -/
def axOf : ConstantInfo → ConstantInfo
  | .thmInfo v => .axiomInfo { v.toConstantVal with isUnsafe := false }
  | ci => ci

end EraseProof.MachineEnv.DivM
