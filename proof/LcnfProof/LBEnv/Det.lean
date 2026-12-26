import LcnfProof.LBEnv.Semantics

/-!
# λ□env is deterministic

`EvalEnv.det` and `ApplyV.det`, by mutual structural recursion on the first derivation: the rules
sharing a conclusion are told apart by the value of the discriminant (`caseCon`/`caseBox`,
`projCon`/`projBox`).
-/

open Lean EraseProof

namespace LcnfProof.LBEnv

mutual
theorem EvalEnv.det {lenv : GlobalDeclarations} {ρ : List EVal} {t : LBTerm} {v1 v2 : EVal} :
    EvalEnv lenv ρ t v1 → EvalEnv lenv ρ t v2 → v1 = v2
  | .bvar e1, .bvar e2 => by rw [e1] at e2; exact Option.some.inj e2
  | .box, .box => rfl
  | .prim, .prim => rfl
  | .lambda, .lambda => rfl
  | .fix, .fix => rfl
  | .construct _, .construct _ => rfl
  | .const l1 b1 d1, .const l2 b2 d2 => by
    rw [l1] at l2; cases l2
    rw [b1] at b2; cases b2
    exact EvalEnv.det d1 d2
  | .letIn d1 d1', .letIn d2 d2' => by
    cases EvalEnv.det d1 d2
    exact EvalEnv.det d1' d2'
  | .app f1 a1 p1, .app f2 a2 p2 => by
    cases EvalEnv.det f1 f2
    cases EvalEnv.det a1 a2
    exact ApplyV.det p1 p2
  | .caseCon d1 c1 b1 _ _ e1, .caseCon d2 c2 b2 _ _ e2 => by
    cases EvalEnv.det d1 d2
    rw [c1] at c2; cases c2
    rw [b1] at b2; cases b2
    exact EvalEnv.det e1 e2
  | .caseCon d1 .., .caseBox d2 .. => by cases EvalEnv.det d1 d2
  | .caseBox d1 .., .caseCon d2 .. => by cases EvalEnv.det d1 d2
  | .caseBox _ _ h1 e1, .caseBox _ _ h2 e2 => by
    rw [h1] at h2
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact EvalEnv.det e1 e2
  | .projCon d1 _ _ g1, .projCon d2 _ _ g2 => by
    cases EvalEnv.det d1 d2
    rw [g1] at g2; exact Option.some.inj g2
  | .projCon d1 .., .projBox d2 .. => by cases EvalEnv.det d1 d2
  | .projBox d1 .., .projCon d2 .. => by cases EvalEnv.det d1 d2
  | .projBox _ _, .projBox _ _ => rfl

theorem ApplyV.det {lenv : GlobalDeclarations} {vf va v1 v2 : EVal} :
    ApplyV lenv vf va v1 → ApplyV lenv vf va v2 → v1 = v2
  | .box, .box => rfl
  | .clos d1, .clos d2 => EvalEnv.det d1 d2
  | .cfix g1 d1 p1, .cfix g2 d2 p2 => by
    rw [g1] at g2; cases g2
    cases EvalEnv.det d1 d2
    exact ApplyV.det p1 p2
  | .con _ _, .con _ _ => rfl
end

end LcnfProof.LBEnv
