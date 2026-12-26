import LcnfProof.PassBN.WfBR

/-!
# The precondition of pass B: constructor tags and fields

The precondition `WfLBE` (`WfBC.lean`) does not ensure that the output of pass B satisfies `WfPure`.
The emitter's fragment check `chk` (`InFragment`) bounds the constructor objects that pass B
allocates (`initB`: tag below `256`, fewer than `256` object fields) and the tags of the
alternatives of a `cases` (`tagsBelow … 250`). `B_wf_corrected_counterexample` (`WfCex.lean`) is a
program that satisfies `WfLBE` and whose output fails `WfPure`.

`WfLBE2` adds `fmtB`: every inductive body of `lenv` has at most `250` constructors, each with
fewer than `256` parameters and fields, and every `case` of the main term and of the reachable
bodies has at most `250` branches (pass B numbers the alternatives by position). `WfBC3.lean` adds a
further condition.

Counterpart: none in CertiRocq; its λANF → C backend has no bound on constructor tags or fields
below the machine word.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open LcnfProof.PassB.Instance3 (outOf eq_ok_outOf)

namespace LcnfProof.PassB.N.WfB

/-! ## The first correction is false -/

namespace Cex2

/-- An inductive type `T` with one constructor of `256` fields. -/
def kT : Kername := { mp := .MPfile ["PassBWF"], id := "T" }
def obT : OneInductiveBody :=
  { name := "T", propositional := false,
    ctors := List.cons ({ name := "mk", nargs := 256 } : ConstructorBody) List.nil,
    projs := List.nil }
def mbT : MutualInductiveBody := { npars := 0, bodies := List.cons obT List.nil }
def LW : GlobalDeclarations := List.cons (kT, .inductiveDecl mbT) List.nil
/-- The constructor applied to `256` literals `0`. -/
def TW : LBTerm :=
  (List.replicate 256 (LBTerm.prim ⟨.primInt, 0⟩)).foldl (fun f a => .app f a)
    (.construct ⟨kT, 0⟩ 0 List.nil)

def outW : PassBOut := outOf (passBOut LW TW)

set_option maxRecDepth 100000 in
theorem passBOutW : passBOut LW TW = .ok outW := eq_ok_outOf (by decide +kernel)

set_option maxRecDepth 100000 in
theorem wfLBE_W : WfLBE (LW, TW) :=
  ⟨wfLB_of_checks (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem frag_W : PureVeir.Proof.InFragment (rtOfP (wrapDs outW.decls) (EmitRelN.widthsN outW.decls))
    (IProg.ofDeclsP (wrapDs outW.decls)) (wrapDs outW.decls) = false := by decide +kernel

end Cex2

set_option maxRecDepth 100000 in
/-- **`WfLBE` does not suffice**: `(LW, TW)` satisfies `WfLBE`, pass B compiles it, and the output
fails `InFragment`. -/
theorem B_wf_corrected_counterexample : ¬ B_wf_corrected_statement := by
  intro h
  have hf := (h (Cex2.LW, Cex2.TW) Cex2.outW Cex2.wfLBE_W Cex2.passBOutW).frag
  rw [Cex2.frag_W] at hf
  cases hf

/-! ## The added condition -/

mutual
/-- Every `case` has at most `250` branches. -/
def casesOK : LBTerm → Bool
  | .lambda _ b => casesOK b
  | .letIn _ b c => casesOK b && casesOK c
  | .app f a => casesOK f && casesOK a
  | .construct _ _ as => casesOKL as
  | .case _ d brs => decide (brs.length ≤ 250) && casesOK d && casesOKB brs
  | .proj _ d => casesOK d
  | .fix ds _ => casesOKD ds
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => true
def casesOKL : List LBTerm → Bool
  | [] => true
  | t :: ts => casesOK t && casesOKL ts
def casesOKB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, t) :: bs => casesOK t && casesOKB bs
def casesOKD : List (@FixDef LBTerm) → Bool
  | [] => true
  | d :: ds => casesOK d.body && casesOKD ds
end

/-- Every inductive body of `lenv` has at most `250` constructors, each with fewer than `256`
parameters and fields. -/
def ctorB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun d => match d.2 with
    | .inductiveDecl mib => mib.bodies.all fun oib =>
        decide (oib.ctors.length ≤ 250) && oib.ctors.all fun cb => decide (mib.npars + cb.nargs < 256)
    | _ => true

/-- The formats that the emitter's fragment admits: `ctorB`, and `casesOK` of the main term and of the
reachable bodies. -/
def fmtB (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  ctorB lenv && casesOK t &&
  (reachable lenv t).all fun kn => match lookupConst lenv kn with
    | some { cst_body := some b } => casesOK b
    | _ => true

/-- **The second precondition of pass B**: `WfLBE` and `fmtB`. -/
structure WfLBE2 (p : LProg) : Prop where
  toWfLBE : WfLBE p
  fmt : fmtB p.1 p.2 = true

/-- Pass B maps programs that satisfy `WfLBE2` to programs that satisfy `WfPure`. This is false
(`B_wf_corrected2_counterexample`). -/
def B_wf_corrected2_statement : Prop :=
  ∀ (p : LProg) (out : PassBOut), WfLBE2 p → passBOut p.1 p.2 = .ok out → WfPure out.decls

/-- The program fails `fmtB`. -/
theorem fmtB_W : fmtB Cex2.LW Cex2.TW = false := by decide +kernel

/-- The open part of the second corrected invariant. -/
def B_wf_rest2_statement : Prop :=
  ∀ (p : LProg) (out : PassBOut), WfLBE2 p → passBOut p.1 p.2 = .ok out →
    PureVeir.Proof.InFragment (rtOfP (wrapDs out.decls) (EmitRelN.widthsN out.decls))
        (IProg.ofDeclsP (wrapDs out.decls)) (wrapDs out.decls) = true ∧
      srcProgB (wrapDs out.decls) = true ∧ namesP2 (wrapDs out.decls) = true ∧
      arB (wrapDs out.decls) = true

/-- The second corrected invariant from its open part (`wcheck` and `sigBP` proved). -/
theorem B_wf_corrected2_of_rest (H : B_wf_rest2_statement) : B_wf_corrected2_statement :=
  fun p out hp ho =>
    let ⟨h1, h2, h3, h4⟩ := H p out hp ho
    ⟨wcheck_of_wfLBE hp.toWfLBE ho, h1, h2, h3, h4, sigBP_passBOut ho⟩

/-- Pass B as a pass with invariants, `pre := WfLBE2`, `post := WfPure`. -/
def passBPassE2 (H : B_wf_corrected2_statement) : PassI LBoxN PureN where
  Err := PassBError
  compile := passBCompile
  pre := WfLBE2
  post := WfPure
  Rel _ n m := m = n
  wf := by
    intro p ds hp hq
    obtain ⟨out, ho, rfl⟩ := passBCompile_ok hq
    exact H p out hp ho
  correct := by
    intro p ds n hp hq hv
    obtain ⟨out, ho, rfl⟩ := passBCompile_ok hq
    exact ⟨n, passB_correct_wfLB p out n hp.toWfLBE.wf ho hv, rfl⟩

/-- Pass B from the open part of the second corrected invariant. -/
def passBPassR2 (H : B_wf_rest2_statement) : PassI LBoxN PureN :=
  passBPassE2 (B_wf_corrected2_of_rest H)

/-- Non-vacuity: `(L1, T1)` and `(LR3, TR3)` satisfy `WfLBE2`, and their outputs `WfPure`. -/
theorem B_wf_corrected2_instances :
    (WfLBE2 (AsmNat.NonVacuity.L1, AsmNat.NonVacuity.T1) ∧ WfPure Instance.out1.decls) ∧
    (WfLBE2 (Instance.LR3, Instance.TR3) ∧ WfPure Instance.out3.decls) :=
  ⟨⟨⟨wfLBE_L1, by decide +kernel⟩, wfPure_out1⟩, ⟨⟨wfLBE_R3, by decide +kernel⟩, wfPure_out3⟩⟩

end LcnfProof.PassB.N.WfB
