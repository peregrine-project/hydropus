import LcnfProof.PassBN.WSelf

/-!
# The wrappers of `goodW` pass the check `chk`

The body of the wrapper of an operation `g` of `goodW` calls the builtin `g`. When the program has
no declaration named `g`, `fsigB` gives `g` its builtin signature and the body passes `chk`
(`chk_wrapper`). This proves `B_chk_statement` for the wrappers; the declarations of pass B's own
output remain open (`B_chk_decls_statement`).

Counterpart: none in CertiRocq.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

theorem fsigB_of_none {Pg : PureVeir.Impure.IProg} {g : Name} (h : Pg.decl? g = none) :
    fsigB Pg g = fsigB (IProg.ofDeclsP List.nil) g := by
  have h0 : (IProg.ofDeclsP List.nil).decl? g = none := rfl
  unfold fsigB sigB
  rw [h, h0]

/-- The body of the wrapper of `g`. -/
def wbody (g : Name) : Code .impure := if boolOps.contains g then wrapBodyB g else wrapBody g

/-- **The wrappers pass `chk`**, in a program with no declaration named as the operation. -/
theorem chk_wrapper {R : RtCtx} {Pg : PureVeir.Impure.IProg} {g : Name} (hg : g ∈ goodW)
    (h : Pg.decl? g = none) :
    chk R Pg none (jpCtx (wbody g)) .obj
      (declCtx (wrapper g) ((wparams g).map fun _ => RTy.obj) (wbody g))
      (wbody g) = true := by
  revert h
  revert g
  simp only [goodW, good6, boolOps, PureVeir.natKernels, PureVeir.natCalls, List.drop_succ_cons,
    List.drop_zero, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros
  all_goals
    intro h
    unfold chk
    simp +decide only [wbody, ↓reduceIte, wrapBody, wrapBodyB]
    simp only [chkB, fapB, fsigB_of_none h]
    first
      | decide +kernel
      | with_unfolding_all rfl

theorem goodW_natOps : ∀ g ∈ goodW, AsmNat.natOps.any (fun op => op.name == g) = true := by
  decide +kernel

theorem goodW_wname : ∀ g ∈ goodW, ∀ g' ∈ goodW, (wname g' == g) = false := by
  decide +kernel

/-- No declaration of `wrapDs ds` is named as an operation of `goodW`, under `wcheck`. -/
theorem decl_wrapDs_none {ds : Array (Decl .impure)} (hw : wcheck ds = true) {g : Name}
    (hg : g ∈ goodW) : (IProg.ofDeclsP (wrapDs ds)).decl? g = none := by
  cases e : (IProg.ofDeclsP (wrapDs ds)).decl? g with
  | none => rfl
  | some d =>
    obtain ⟨hd, hn⟩ := IProg.ofDeclsP_decl e
    simp only [wrapDs, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨d0, hd0, rfl⟩ | ⟨g', hg', rfl⟩
    · simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at hw
      have h1 := (hw.2 d0 hd0)
      have hn0 : d0.name = g := hn
      rw [hn0, goodW_natOps g hg] at h1
      simp at h1
    · have := goodW_wname g hg g' hg'
      have hn0 : wname g' = g := hn
      simp [hn0] at this

theorem mkDecl_inj {f f' : Name} {ps ps' : List FVarId} {b b' : Code .impure}
    (e : mkDecl f ps b = mkDecl f' ps' b') : f = f' ∧ ps = ps' ∧ b = b' := by
  have h1 : f = f' := congrArg (fun d : Decl .impure => d.name) e
  have h3 := congrArg (fun d : Decl .impure => d.value) e
  have h2 := congrArg (fun d : Decl .impure => d.params.toList.map fun q => q.fvarId) e
  simp only [mkDecl, DeclValue.code.injEq, List.toList_toArray, List.map_map] at h2 h3
  refine ⟨h1, ?_, h3⟩
  have hm : (fun q : Param .impure => q.fvarId) ∘ mkParam = id := rfl
  simpa only [hm, List.map_id] using h2

/-- **The open part, reduced further**: the check `chk` of the body of every declaration of pass
B's own output (translated by `wrapDecl`); the wrappers of `goodW` pass it (`chk_wrapper`). -/
def B_chk_decls_statement : Prop :=
  ∀ (p : Pipeline.Spec.LProg) (out : PassBOut), WfLBE3 p → passBOut p.1 p.2 = .ok out →
    ∀ f ps b, mkDecl f ps b ∈ out.decls.toList.map E2E.NatW.wrapDecl →
      chk (rtOfP (wrapDs out.decls) (EmitRelN.widthsN out.decls)) (IProg.ofDeclsP (wrapDs out.decls))
        none (jpCtx b) .obj (declCtx (mkDecl f ps b) (ps.map fun _ => RTy.obj) b) b = true

/-- **`B_chk_statement` from the check of pass B's own declarations.** -/
theorem B_chk_of_decls (H : B_chk_decls_statement) : B_chk_statement := by
  intro p out hp ho f ps b hm
  rcases List.mem_append.mp hm with hd | hd
  · exact H p out hp ho f ps b hd
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp hd
    obtain ⟨rfl, rfl, rfl⟩ := mkDecl_inj e
    exact chk_wrapper hg (decl_wrapDs_none (wcheck_of_wfLBE hp.toWfLBE2.toWfLBE ho) hg)

/-- Pass B as a pass with invariants (`pre := WfLBE3`, `post := WfPure`) from the check of pass
B's own declarations. -/
def passBPassD (H : B_chk_decls_statement) : PassI LBoxN PureN :=
  passBPassC (B_chk_of_decls H)

/-- Non-vacuity of `B_chk_decls_statement`: its hypotheses and its conclusion on `(L1, T1)` and
`(LR3, TR3)`. -/
theorem B_chk_decls_instances :
    (WfLBE3 (AsmNat.NonVacuity.L1, AsmNat.NonVacuity.T1) ∧
      ∀ f ps b, mkDecl f ps b ∈ Instance.out1.decls.toList.map E2E.NatW.wrapDecl →
        chk (rtOfP (wrapDs Instance.out1.decls) (EmitRelN.widthsN Instance.out1.decls))
          (IProg.ofDeclsP (wrapDs Instance.out1.decls)) none (jpCtx b) .obj
          (declCtx (mkDecl f ps b) (ps.map fun _ => RTy.obj) b) b = true) ∧
    (WfLBE3 (Instance.LR3, Instance.TR3) ∧
      ∀ f ps b, mkDecl f ps b ∈ Instance.out3.decls.toList.map E2E.NatW.wrapDecl →
        chk (rtOfP (wrapDs Instance.out3.decls) (EmitRelN.widthsN Instance.out3.decls))
          (IProg.ofDeclsP (wrapDs Instance.out3.decls)) none (jpCtx b) .obj
          (declCtx (mkDecl f ps b) (ps.map fun _ => RTy.obj) b) b = true) :=
  ⟨⟨B_chk_instances.1.1, fun f ps b h => B_chk_instances.1.2 f ps b (List.mem_append_left _ h)⟩,
   ⟨B_chk_instances.2.1, fun f ps b h => B_chk_instances.2.2 f ps b (List.mem_append_left _ h)⟩⟩

end LcnfProof.PassB.N.WfB
