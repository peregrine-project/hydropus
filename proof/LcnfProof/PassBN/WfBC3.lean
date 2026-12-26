import LcnfProof.PassBN.WSrc

/-!
# The precondition of pass B: self references

The precondition `WfLBE2` (`WfBC2.lean`) does not ensure that the output of pass B satisfies `WfPure`.
The emitter compiles a declaration with a self tail call (`let x := fap f …; return x` in the body of `f`,
`hasSelfTail`) as a loop, and its fragment check then admits no other call of `f` in the body
(`chk` with `sl := some (f, _)`). Pass B compiles a reference to a constant `c` to the call
`fap c []` of the global of `c`; a constant whose body refers to itself at its top level (outside
`λ` and `fix`) in tail position and elsewhere is compiled to such a body.
`B_wf_corrected2_counterexample` (`WfCex.lean`): `c := let x := c in c`, main term `c`.

`WfLBE3` adds `selfB`: no reachable constant refers to itself at the top level of its body (a
sufficient condition; a body whose only self reference is one tail call passes the check too).
`B_wf_corrected3_statement` says that pass B establishes `WfPure` from `WfLBE3`; it is proved in
`WCallee.lean`. Here it is reduced to the two conjuncts `InFragment` and `namesP2` of `WfPure`
(`B_wf_rest5_statement`, `B_wf_corrected3_of_rest5`). `passBPassE3` is pass B as a pass with
invariants, from a proof of `B_wf_corrected3_statement`.

Counterpart: none in CertiRocq (its λANF → C translation has no loop compilation of self tail
calls with a side condition).
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open LcnfProof.PassB.Instance3 (outOf eq_ok_outOf)

namespace LcnfProof.PassB.N.WfB

/-! ## The second correction is false -/

namespace Cex3

def kc : Kername := { mp := .MPfile ["PassBWF"], id := "c" }
/-- `c := let x := c in c`. -/
def LS : GlobalDeclarations :=
  List.cons (kc, .constantDecl ⟨some (.letIn (.named "x") (.const kc) (.const kc))⟩) List.nil
def TS : LBTerm := .const kc

def outS : PassBOut := outOf (passBOut LS TS)

theorem passBOutS : passBOut LS TS = .ok outS := eq_ok_outOf (by decide +kernel)

theorem wfLBE2_S : WfLBE2 (LS, TS) :=
  ⟨⟨wfLB_of_checks (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩

theorem frag_S : PureVeir.Proof.InFragment (rtOfP (wrapDs outS.decls) (EmitRelN.widthsN outS.decls))
    (IProg.ofDeclsP (wrapDs outS.decls)) (wrapDs outS.decls) = false := by decide +kernel

end Cex3

/-- **`WfLBE2` does not suffice**: `(LS, TS)` satisfies `WfLBE2`, pass B compiles it, and the output
fails `InFragment`. -/
theorem B_wf_corrected2_counterexample : ¬ B_wf_corrected2_statement := by
  intro h
  have hf := (h (Cex3.LS, Cex3.TS) Cex3.outS Cex3.wfLBE2_S Cex3.passBOutS).frag
  rw [Cex3.frag_S] at hf
  cases hf

/-! ## The precondition and the invariant -/

mutual
/-- The constants of a term outside `λ` and `fix` (the code of the term's own global). -/
def topC : LBTerm → List Kername
  | .const kn => [kn]
  | .letIn _ b c => topC b ++ topC c
  | .app f a => topC f ++ topC a
  | .construct _ _ as => topCL as
  | .case _ d brs => topC d ++ topCB brs
  | .proj _ d => topC d
  | .lambda _ _ | .fix _ _ | .box | .bvar _ | .fvar _ | .prim _ => []
def topCL : List LBTerm → List Kername
  | [] => []
  | t :: ts => topC t ++ topCL ts
def topCB : List (List BinderName × LBTerm) → List Kername
  | [] => []
  | (_, t) :: bs => topC t ++ topCB bs
end

/-- No reachable constant refers to itself at the top level of its body. -/
def selfB (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  (reachable lenv t).all fun kn => match lookupConst lenv kn with
    | some { cst_body := some b } => !(topC b).contains kn
    | _ => true

/-- **The precondition of pass B**: `WfLBE2` and `selfB`. -/
structure WfLBE3 (p : LProg) : Prop where
  toWfLBE2 : WfLBE2 p
  self : selfB p.1 p.2 = true

/-- Pass B compiles a program that satisfies `WfLBE3` to a program that satisfies `WfPure`. -/
def B_wf_corrected3_statement : Prop :=
  ∀ (p : LProg) (out : PassBOut), WfLBE3 p → passBOut p.1 p.2 = .ok out → WfPure out.decls

theorem selfB_S : selfB Cex3.LS Cex3.TS = false := by decide +kernel

/-- Two conjuncts of `WfPure` for the output of pass B: the emitter's fragment and the names. The
other conjuncts (`wcheck`, `sigBP`, `arB`, `srcProgB`) are proved in the files that this one imports. -/
def B_wf_rest5_statement : Prop :=
  ∀ (p : LProg) (out : PassBOut), WfLBE3 p → passBOut p.1 p.2 = .ok out →
    PureVeir.Proof.InFragment (rtOfP (wrapDs out.decls) (EmitRelN.widthsN out.decls))
        (IProg.ofDeclsP (wrapDs out.decls)) (wrapDs out.decls) = true ∧
      namesP2 (wrapDs out.decls) = true

/-- **`B_wf_corrected3_statement` from these two conjuncts.** -/
theorem B_wf_corrected3_of_rest5 (H : B_wf_rest5_statement) : B_wf_corrected3_statement :=
  fun p out hp ho =>
    let ⟨h1, h3⟩ := H p out hp ho
    ⟨wcheck_of_wfLBE hp.toWfLBE2.toWfLBE ho, h1, srcProgB_passBOut ho, h3,
      arB_of_wfLBE2 hp.toWfLBE2 ho, sigBP_passBOut ho⟩

/-- Pass B as a pass with invariants, `pre := WfLBE3`, `post := WfPure`. -/
def passBPassE3 (H : B_wf_corrected3_statement) : PassI LBoxN PureN where
  Err := PassBError
  compile := passBCompile
  pre := WfLBE3
  post := WfPure
  Rel _ n m := m = n
  wf := by
    intro p ds hp hq
    obtain ⟨out, ho, rfl⟩ := passBCompile_ok hq
    exact H p out hp ho
  correct := by
    intro p ds n hp hq hv
    obtain ⟨out, ho, rfl⟩ := passBCompile_ok hq
    exact ⟨n, passB_correct_wfLB p out n hp.toWfLBE2.toWfLBE.wf ho hv, rfl⟩

/-- Pass B from the two open conjuncts of the third corrected invariant. -/
def passBPassR5 (H : B_wf_rest5_statement) : PassI LBoxN PureN :=
  passBPassE3 (B_wf_corrected3_of_rest5 H)

/-- Non-vacuity: `(L1, T1)` and `(LR3, TR3)` satisfy `WfLBE3`, and their outputs `WfPure`. -/
theorem B_wf_corrected3_instances :
    (WfLBE3 (AsmNat.NonVacuity.L1, AsmNat.NonVacuity.T1) ∧ WfPure Instance.out1.decls) ∧
    (WfLBE3 (Instance.LR3, Instance.TR3) ∧ WfPure Instance.out3.decls) :=
  ⟨⟨⟨B_wf_corrected2_instances.1.1, by decide +kernel⟩, wfPure_out1⟩,
   ⟨⟨B_wf_corrected2_instances.2.1, by decide +kernel⟩, wfPure_out3⟩⟩

end LcnfProof.PassB.N.WfB
