import EraseProof.Machine.Iface3.T9Inv
import EraseProof.Machine.NV.CasesShape
import Pipeline.Spec.StatementsD

/-!
# The erasure statement is false at a successor alternative that is no λ

The traversal erases the successor branch of
`Nat.casesOn` as the term `s (Nat.sub n 1)` with `visitExpr`, which treats a special head
specially; at the successor alternative `Nat.succ` the branch is `Nat.add (Nat.sub n 1) 1`, while
the only rule of `ErasesMR` that gives a λ□ `let` at a saturated `Nat.casesOn` spine, `casesNat`,
asks for `s' (Nat.sub n 1)`. Here it is a theorem:

* the program `t9Succ 3`, with `t9Succ n := Nat.casesOn (motive := fun _ => Nat) n 0 Nat.succ`,
  over the closure of a root mentioning `natMachineDeps` , satisfies the
  precondition `K1Pre` of the erasure pass (kernel checks `t9EnvB`, `t9CollectB`) and `CasesShapeOK` (`t9ShapeB`);
* the kernel evaluates the check `t9Check`: `collectDepsMachine` and `erasePureD` succeed, the
  main term erases to `t9Succ 3`, the stored body of `t9Succ` is a λ over a `let` whose first
  branch is applied to a primitive, and the source value of `t9Succ` is a λ over a saturated
  `Nat.casesOn` spine in an environment with the facts of `not_letIn_casesNat`;
* `not_erasePureD_erasesMR_statement`: the pinned erasure statement fails there
  (`not_erasesDepsMR_of_depsBadB`: no `ErasesDepsMR` of the output).

So `lean_veir_correct_DC_of`'s hypothesis is false. The decidable condition
`SuccLamOK` excludes such programs: every `Nat.casesOn` spine of the program's declarations and main term has a λ as its successor alternative.

Counterpart: none (MetaRocq erases `tCase` branch-wise, `MR E/ErasureFunction.v:1228`).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Test EraseProof.MachineEnv EraseProof.Machine.NV
open Pipeline Pipeline.Spec

namespace EraseProof.Machine.Iface3

/-- One `Nat.casesOn` whose successor alternative is the constant `Nat.succ` (no λ). -/
def t9Succ (n : Nat) : Nat := Nat.casesOn (motive := fun _ => Nat) n 0 Nat.succ

/-- The root of the program of `t9Succ 3` (with `natMachineDeps`, as K1-NV's roots). -/
def t9Root (n : Nat) : Bool := Nat.beq (t9Succ n) (k1nvOps n)

#fh_prog t9P := EraseProof.Machine.Iface3.t9Root 3

/-- `t9Succ 3`. -/
def eT9 : Lean.Expr := .app (.const ``t9Succ List.nil) (.lit (.natVal 3))

/-- The front source of `t9Succ 3`. -/
def t9S : FrontSrc := ⟨t9P_names, viewOf t9P_decls t9P_ext t9P_inl, cfgK, eT9⟩

/-- **`FrontHyp` and `MachineSrc` of the program of `t9Succ 3`** (the checks, kernel). -/
theorem t9EnvB : k1EnvCheck 300 300 300 t9S = true := by krfl

/-- `CollectMHyp` of the program (kernel). -/
theorem t9CollectB : collectMHypB t9S.P t9S.view t9S.cfg = true := by decide +kernel

/-- The `casesOn` shape of the program (kernel). -/
theorem t9ShapeB : casesShapeB t9S.P = true := by decide +kernel

/-- **The check on the run of the front**: the collection and `erasePureD` succeed and their
output passes `depsBadB`. -/
def t9Check : Bool :=
  match collectDepsMachine t9S.view cfgK eT9 with
  | .error _ => false
  | .ok decls =>
    match erasePureD t9S.view cfgK decls eT9 with
    | .ok (.untyped lenv (some tb), _) => depsBadB (evalEnvOf t9S.view cfgK decls) lenv tb
    | .ok (.untyped _ none, _) => false
    | .error _ => false

/-- The check holds (kernel). -/
theorem t9CheckB : t9Check = true := by decide +kernel

/-- **The pinned erasure statement over `erasePureD` is false** at `t9Succ 3`, a program with
K1-NV's precondition and `CasesShapeOK` whose `Nat.casesOn` has the successor alternative
`Nat.succ`. -/
theorem not_erasePureD_erasesMR_statement : ¬ erasePureD_erasesMR_statement := by
  intro H
  obtain ⟨p, hP, hv, hcf, he, hp, hnat, -, -⟩ := k1PreP_of_checks t9EnvB t9CollectB rfl
  have hC : CasesShapeOK p.P := hP ▸ casesShapeOK_of_B t9ShapeB
  have hc := t9CheckB
  unfold t9Check at hc
  split at hc
  case h_1 => cases hc
  rename_i decls hcd
  split at hc
  case h_2 => cases hc
  case h_3 => cases hc
  rename_i lenv tb inl hep
  have hcf' : p.cfg = cfgK := hcf
  have hcd' : collectDepsMachine p.view p.cfg p.e = .ok decls := by
    rw [hv, hcf', he]; exact hcd
  have hep' : erasePureD p.view p.cfg decls p.e = .ok (.untyped lenv (some tb), inl) := by
    rw [hv, hcf', he]; exact hep
  obtain ⟨lenv', tb', hpq, -, hdeps, -⟩ :=
    H hp.henv hp.hwf hp.hview ⟨hp.hpre, hC⟩ hnat hp.he hp.hty hcd' hep'
  cases hpq
  rw [hv, hcf'] at hdeps
  exact not_erasesDepsMR_of_depsBadB hc hdeps

end EraseProof.Machine.Iface3
