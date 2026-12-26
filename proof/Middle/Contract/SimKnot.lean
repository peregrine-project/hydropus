import Middle.Contract.SimCaseDecl
import Middle.Contract.SimCaseClo

/-!
# The main simulation by induction on λpure's evaluation

`sim_knot` (Peregrine's `sim_exp`, `LLVM_sim_exp.v:97`): strong induction on the fuel of λpure's
evaluation, each step from the case lemmas `sim_case_decl` (`SimCaseDecl.lean`, which uses
`sim_case_apply`, `SimCaseApply.lean`) and `sim_case_clo` (`SimCaseClo.lean`). `sim_knot_proof`
is the closed statement `SimKnotStatement`.

`sim_knot_of SIMC` and `sim_knot_of_cfg SIMC : SimKnotStatement` take the code-level simulation as
a parameter (`SIMC : SimCfgStatement`, pure-veir `PureVeir/Proof/SimCfgCases/Stmt.lean`);
`sim_knot` and `sim_knot_proof` are their instances at pure-veir's `sim_cfg_split`
(the induction on the fragment, one case lemma per construct).
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF

namespace Middle.Contract

variable {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc} {E : CallOracle}

/-- **The main simulation from the code-level simulation** (`sim_exp` with the statement of the
case lemmas as a parameter), by strong induction on the fuel. -/
theorem sim_knot_of (SIMC : SimCfgStatement) (H : KnotHyp T R Pg fns E) :
    ∀ n, SimAt T R Pg fns E n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hA := sim_case_decl_of SIMC H ih
    exact ⟨hA, sim_case_clo H hA⟩

/-- **The statement of the main simulation from that of the code-level simulation**. -/
theorem sim_knot_of_cfg (SIMC : SimCfgStatement) : SimKnotStatement :=
  fun _ _ _ _ _ H => sim_knot_of SIMC H

/-- **The main simulation** (`sim_exp`): `sim_knot_of` at `sim_cfg_split`. -/
theorem sim_knot (H : KnotHyp T R Pg fns E) : ∀ n, SimAt T R Pg fns E n :=
  sim_knot_of sim_cfg_split H

/-- **The closed statement** `SimKnotStatement`, from the split code-level simulation. -/
theorem sim_knot_proof : SimKnotStatement := sim_knot_of_cfg sim_cfg_split

end Middle.Contract
