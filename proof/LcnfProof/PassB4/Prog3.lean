import LcnfProof.PassB4.ProgNames2

/-!
# The condition of pass B on the input program

`inputCheck lenv t`: the main term is closed, its constants are among the reachable constants, and
the bodies of the reachable constants are closed and refer only to reachable constants. The
correctness of pass B (`PassBN/Prog3.lean`) assumes it. It is needed: pass B does not compile the branches of a
`case` on a propositional inductive with a number of branches other than one (the case is stuck),
so an open subterm or a constant outside `reachable` in such a branch does not make pass B
fail, while the proof requires a closed program and the globals of the constants it refers to.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB

open LcnfProof.LBEnv LcnfProof.Impure

/-- The decidable condition on the input program. -/
def inputCheck (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  closedn 0 t && (constsOf t).all (fun kn => memK kn (reachable lenv t)) &&
  (reachable lenv t).all fun kn => match lookupConst lenv kn with
    | some { cst_body := some b } =>
      closedn 0 b && (constsOf b).all (fun kn' => memK kn' (reachable lenv t))
    | _ => true

theorem progCheck_of_passB {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) :
    progCheck lenv t out = true := by
  obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
  obtain ⟨h1, h2, -⟩ := compileProgramM_names hs
  simp only [inputCheck, Bool.and_eq_true] at hin
  simp only [progCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨h1, h2⟩, hin.1.1⟩, hin.1.2⟩, hin.2⟩

theorem progHyp2_of_passB {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) : ProgHyp2 lenv t out := by
  refine ⟨progCheck_of_passB hout hin, ?_⟩
  obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
  exact (compileProgramM_names hs).2.2

/-- **Pass B is correct** on every program that it compiles and whose input satisfies
`inputCheck`. -/
theorem passB_correct3 {lenv : GlobalDeclarations} {t : LBTerm} {v : EVal} {out : PassBOut}
    (h : EvalEnv lenv [] t v) (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) :
    ∃ n w, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      W lenv (originOf out) v w :=
  passB_correct2 h hout (progHyp2_of_passB hout hin)

/-- The hypotheses `ProgHyp` (with the semantic field `fixCallee`) hold as well: the
application of a fixpoint global is now proved (`app_cfix_code`). -/
theorem progHyp_of_passB {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) :
    ProgHyp1 lenv t out :=
  (progHyp2_of_passB hout hin).toProgHyp1 hout

/-- `ProgHyp`, with its semantic field `fixCallee` (`CalleeSim`), holds for every output of
`passB` under `inputCheck`: `CalleeSim` is the simulation of `ApplyV.cfix` (`sim_applyV'`). -/
theorem progHyp_LB3_of_passB {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) : ProgHyp lenv t out := by
  have HP := progHyp_of_passB hout hin
  refine ⟨HP.check, HP.wrap, HP.lamCode, fun f n mfix i hO => ?_⟩
  obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
  obtain ⟨-, H, HK, -⟩ := progCheck_codeHyp hs HP.check HP.wrap
  intro ρ us va v hn hus hap wa ha
  subst hn
  exact sim_applyV' H HK HP.lamCode HP.fixCode hap _ wa (W.cfix hO hus) ha

end LcnfProof.PassB
