import EraseProof.MachineEnv.Sigma
import Middle.FrontProg.InstData
import EraseProof.Test.Run

/-!
# The checks on the closure of `Nat.ble 1 2` in Lean's environment

`#k1_data x := t` elaborates the term `t`, computes the closure of the `.machine` fragment test
(`collectDepsMachine` at `cfgK`, which has `nat := .machine` and `extern := .preferAxiom`) over
Lean's environment, and defines, as literals, `x_e` (the term), `x_decls` (the declarations of the
closure), `x_ext` (those that are `@[extern]`) and `x_inl` (their inline attributes); the view
over them is `viewOf`. The kernel then recomputes the closure over that view
(`bleClosure`) and evaluates `machineSigmaB` and `collectMHypB` on it (`bleSigma`, `bleCollect`).

Counterpart: none.
-/

open Lean Elab Command Erasure EraseProof Middle.FrontProg.Inst EraseProof.Test

namespace EraseProof.MachineEnv

/-- `#k1_data x := t`: the term, the declarations of its `.machine` closure, their `@[extern]`
names and inline attributes, as definitions `x_e`, `x_decls`, `x_ext`, `x_inl`. -/
elab "#k1_data " x:ident " := " t:term : command => do
  let env ← getEnv
  let e ← liftTermElabM do
    let e ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let view := EnvView.ofEnvironment env
  let dM ← match collectDepsMachine view cfgK e with
    | .ok d => pure d
    | .error err => throwError "collectDepsMachine: {err.describe}"
  let names := dM.map (·.name)
  let ext := names.filter (Lean.isExtern env)
  let inl := names.filterMap fun m => (Compiler.getInlineAttribute? env m).map (m, ·)
  let ns ← getCurrNamespace
  let mk (suffix : String) (ty val : Lean.Expr) : CommandElabM Unit :=
    liftCoreM <| addAndCompile <| .defnDecl
      { name := ns ++ x.getId.appendAfter suffix, levelParams := List.nil, type := ty, value := val,
        hints := .abbrev, safety := .safe }
  mk "_e" (toTypeExpr Lean.Expr) (toExpr e)
  mk "_decls" (toTypeExpr (List ConstantInfo)) (toExpr dM)
  mk "_ext" (toTypeExpr (List Name)) (toExpr ext)
  mk "_inl" (toTypeExpr (List (Name × Compiler.InlineAttributeKind))) (toExpr inl)

#k1_data ble := Nat.ble 1 2

/-- The view of the closure of `Nat.ble 1 2`. -/
def viewBle : EnvView := viewOf ble_decls ble_ext ble_inl

/-- The kernel recomputes the closure over the view. -/
theorem bleClosure : collectDepsMachine viewBle cfgK ble_e = .ok ble_decls := by
  krfl

/-- **Evaluated**: the `σ`-side check on the closure of `Nat.ble 1 2`. -/
theorem bleSigma : machineSigmaB viewBle cfgK ble_decls = true := by
  decide +kernel

/-- **Evaluated**: the check of `CollectMHyp` on the closure of `Nat.ble 1 2`. -/
theorem bleCollect : collectMHypB ble_decls viewBle cfgK = true := by
  decide +kernel

end EraseProof.MachineEnv

namespace EraseProof.MachineEnv

open Pipeline.Spec EraseProof.Machine

/-- `CollectMHyp` on the closure of `Nat.ble 1 2`. -/
theorem bleCollectHyp : CollectMHyp ble_decls viewBle cfgK := collectMHyp_iff.1 bleCollect

/-- The `σ`-side fields of `MachineSrc` on the closure of `Nat.ble 1 2`. -/
theorem bleSigmaHyp : TablePlain (evalEnvOf viewBle cfgK ble_decls) ∧
    NatDecl (evalEnvOf viewBle cfgK ble_decls) ∧ BoolDecl (evalEnvOf viewBle cfgK ble_decls) :=
  let h := machineSigma_of_B bleSigma
  ⟨h.1, h.2.1, h.2.2.1⟩

end EraseProof.MachineEnv
