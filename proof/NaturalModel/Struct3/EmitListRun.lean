import NaturalModel.Struct3.EmitTLP
import NaturalModel.Struct3.EntryCheck
import NaturalModel.Struct3.ListRun.Run
import NaturalModel.Struct3.SK.ListBRun

open Metalean.OldSet

set_option autoImplicit false

/-!
# Joint non-vacuity with a kernel-checked run of the eraser on a program with `List`

`ListRun.hrun`: the eraser on `List.rec (motive := fun _ => B) B.t (fun _a _t ih => ih) [B.f]`
returns the program `ListRun.p0` (declarations `B`, `List` with one parameter; main term
`ListRun.eL`), checked by the kernel one traversal call at a time. `EBL` (`B`,
`List`) is assembled over the same declarations without parameters (`lenvS`, `hlenvS`), with the eraser's
names and recursor encoding for `List` (`Asm.snocE`; `asmS`). `alphaS`: the emitted main term and
the erasure of `tL` with the parameters as boxes are equal up to binder names (kernel).
`vdecide_listRun_emitted`: the run of the eraser, and `⟦tL⟧ = ⟦B.t⟧` by `vdecide_alpha_par` with
the kernel run of the emitted main term.
-/

namespace NaturalModel.Struct3.EmitListRun

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (Uses InFrag Allow erS erSS_eq pfL pfL_ok)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.GRI (fl1 law1)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.ListProp (cnL fnL misL hfnL isCtorVal eq_of_isCtorVal Ep0)
open NaturalModel.Struct3.EmitRec (EpSnocE recEncE recEncE_closed)
open NaturalModel.Struct3.EmitTLP (lbEqB_sound)
open NaturalModel.Struct3.SK.LB (EBL ζBL ηBL ηLL wfBL hbBL hlBL tL tL_typed motL majL)
open NaturalModel.Struct3.SK.IB (EB ζB wfB)
open EraseProof.Test.NV1 (bSig bBlock mB mT iidB)
open CaseTrees.Rec (listBlock)
open Metalean.ClassicalEnv

/-- The λ□ declarations the eraser emits, without parameters. -/
def lenvS : GlobalDeclarations :=
  (mutualBlockKername (`B :: List.nil),
    .inductiveDecl ⟨.finite, 0, EraseProof.Test.NV1.bodyB :: List.nil⟩) ::
  (mutualBlockKername (`List :: List.nil), .inductiveDecl ⟨.finite, 0, ListRun.bodyL :: List.nil⟩) ::
  List.nil

/-- The parameter counts the eraser declares. -/
def npS (kn : Kername) : Nat := if kn == mutualBlockKername (`List :: List.nil) then 1 else 0

/-- The declarations of the program the kernel-checked run returns. -/
def lenvP : GlobalDeclarations :=
  (mutualBlockKername (`B :: List.nil), .inductiveDecl ⟨.finite, 0, EraseProof.Test.NV1.bodyB :: List.nil⟩) ::
  (mutualBlockKername (`List :: List.nil), .inductiveDecl ⟨.finite, 1, ListRun.bodyL :: List.nil⟩) ::
  List.nil

theorem p0_eq : ListRun.p0 = .untyped lenvP (some ListRun.eL) := rfl

theorem hlenvS : lenvP = ParBox.mapLenv npS lenvS := rfl

def ρS : RParams := ⟨defaultFlags, lenvS, fun _ _ => .box, fun _ _ => .box⟩
def ρP : RParams := { ρS with lenv := lenvP, sys := .lb _ _ }

theorem gLS : GEnvC ρS ListRun.iidL 2 (fun c => c.val + c.val) :=
  ⟨⟨rfl, Erasure.nameToString `List, ![Erasure.nameToString `List.nil, Erasure.nameToString `List.cons], rfl⟩⟩
theorem bEnvS : BEnv ρS := ⟨rfl, rfl, rfl⟩

def bLS : GBlk ρS where
  ζ := ζB
  nl := 0
  np := 1
  ns := 1
  Ns _ := 2
  ni _ := 0
  N := 2
  fl := fl1 2
  k c := c.val
  j c := c.val
  ar _ _ := 0
  tg _ _ := 0
  iid := ListRun.iidL
  genv := gLS
  I := castI eL listBlock

def LS : List (GBlk ρS) := [bLS]

theorem lokS : LOK LS where
  pw := List.pairwise_singleton _ _
  neB := by
    simp only [LS, List.mem_cons, List.not_mem_nil, or_false]
    rintro b rfl
    exact listSigX_ne

abbrev EpS : ErParams ζBL :=
  EpSnocE (EpSnocB Ep0) ListRun.iidL (fun c => c.val) (fun c => c.val) (fun _ c => c) `List `t cnL fnL misL

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev HS1 : HeadSem ζB (MR hm hi ρS) :=
  (HeadSem.trivial .nil _).snoc ((IndL hm hi LS).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev HS2 : HeadSem ζBL (MR hm hi ρS) :=
  (HS1 hm hi).snoc ((IndL hm hi LS).sem EB (HS1 hm hi) listBlock)

/-- **`EBL` over the declarations the eraser emits, with its recursor encoding for `List`.** -/
theorem asmS : Asm hm hi LS EBL (HS2 hm hi) EpS := by
  have a1 : Asm hm hi LS EB (HS1 hm hi) (EpSnocB Ep0) :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  exact EmitRec.Asm.snocE hm hi bLS (by simp [LS]) (fun _ _ => rfl) a1
    (EpSnocB_closed (closed_nil Ep0)) eL listBlock rfl
    (SK.LB.listBlock_wf _) (fun _ => 0) (castI_level eL listBlock (fun _ => rfl)) (law1 2)
    (fun _ c => c) (fun _ _ => rfl) `List `t cnL fnL hfnL misL


section Erase

open EraseProof.Test.NV1
open CaseTrees.Rec (listSig listBlock listT nilT consT listRecD minsL listRecD_typed listVars_typed
  listCtx_ok listCaseTele_eq nilT_typed consT_typed listT_typed)
open NaturalModel.Struct3.SK.LB (pfL_false svL consMin_eq mB_wkN1 motL_wkN2 motL_wk mB_wkL listTB_wk
  hsbL hBL hLB motL_app motL_typed majL_typed)
open NaturalModel.Struct3 (canonPf erS_lam erS_var boxIf_of_not)

/-- The erasure `erS` of `tL` under `EpS` (the eraser's recursor encoding for `List`). -/
theorem tL_eraseS : erS EpS (canonPf EBL) Ctx.nil tL =
    EpS.recr ηLL 0 (.construct iidB 1 List.nil :: svL :: List.nil)
      (mkApps (.construct ListRun.iidL 1 List.nil)
        (.construct iidB 0 List.nil :: .construct ListRun.iidL 0 List.nil :: List.nil)) := by
  have h0 : EBL[(Ctx.nil : Ctx ζBL 0 0 0)] ⊢ ok := .nil
  have hctx := listCtx_ok wfBL hlBL h0 hBL motL_typed
  rw [listCaseTele_eq] at hctx
  obtain ⟨hv0, hv1, hv2⟩ := listVars_typed wfBL hlBL (Γ := .nil) h0 hBL motL_typed
  rw [listCaseTele_eq] at hv0 hv1 hv2
  simp only [motL_wk, mB_wkL] at hv0 hv1 hv2
  have hsb := hsbL
  rw [listCaseTele_eq] at hsb
  simp only [motL_wk, mB_wkL] at hsb
  have hcons := consT_typed hlBL hBL hv0 hv1
  have hC := (motL_app hcons).left
  have hc1 : EBL[(Ctx.nil : Ctx ζBL 0 0 0).snoc (mB ηBL)] ⊢ ok := h0.snoc ⟨_, hBL⟩
  have hL : EBL[(Ctx.nil : Ctx ζBL 0 0 0).snoc (mB ηBL)] ⊢
      listT ηLL ((mB ηBL : Expr ζBL 0 0).wkN 1) : .sort (.succ .zero) := by
    rw [mB_wkN1]; exact hLB
  have hc2 := hc1.snoc ⟨_, hL⟩
  have hv1' : EBL[((Ctx.nil : Ctx ζBL 0 0 0).snoc (mB ηBL)).snoc
      (listT ηLL ((mB ηBL : Expr ζBL 0 0).wkN 1))] ⊢ (.var ⟨1, by omega⟩ : Expr ζBL 0 (0 + 1 + 1)) :
      listT ηLL (mB ηBL) := by
    refine EraseProof.Test.NV1.var_of_get hc2 _ ?_
    simp [Ctx.get, mB_wkN1, listTB_wk]
  have hI : EBL[((Ctx.nil : Ctx ζBL 0 0 0).snoc (mB ηBL)).snoc
      (listT ηLL ((mB ηBL : Expr ζBL 0 0).wkN 1))] ⊢
      .app ((motL : Expr ζBL 0 0).wkN 2) (.var ⟨1, by omega⟩) : .sort (.succ .zero) := by
    rw [motL_wkN2]; exact (motL_app hv1').left
  have hpV : canonPf EBL ((((Ctx.nil : Ctx ζBL 0 0 0).snoc (mB ηBL)).snoc
      (listT ηLL ((mB ηBL : Expr ζBL 0 0).wkN 1))).snoc
      (.app ((motL : Expr ζBL 0 0).wkN 2) (.var ⟨1, by omega⟩)))
      (.var ⟨2, by show 2 < 0 + 1 + 1 + 1; omega⟩) = false := pfL_false hctx hsb hC (by simp)
  have inner := Defeq.lamDF hI hC hC hsb hsb
  have hpI := pfL_false hc2 inner (.forallEDF hI hC hC) (by simp [Level.eval_imax])
  have hPiI := Defeq.forallEDF hI hC hC
  have mid := Defeq.lamDF hL hPiI hPiI inner inner
  have hpM := pfL_false hc1 mid (.forallEDF hL hPiI hPiI) (by simp [Level.eval_imax])
  have hPiM := Defeq.forallEDF hL hPiI hPiI
  have outer := Defeq.lamDF hBL hPiM hPiM mid mid
  have hpO := pfL_false h0 outer (.forallEDF hBL hPiM hPiM) (by simp [Level.eval_imax])
  have hN : erS EpS (canonPf EBL) Ctx.nil
      (minsL ηLL (mB ηBL) motL (mT ηBL) (.var ⟨2, by show 2 < 0 + 1 + 1 + 1; omega⟩) 0
        ⟨1, by decide⟩) = svL := by
    rw [consMin_eq, erS_lam, boxIf_of_not hpO, erS_lam, boxIf_of_not hpM, erS_lam,
      boxIf_of_not hpI, erS_var, boxIf_of_not hpV]
    rfl
  have hp := pfL_false h0 tL_typed hBL (by simp)
  have hpT := pfL_false h0 (e := mT ηBL) (ctorB_typed (is := Fin.elim0) hbBL) hBL (by simp)
  have hpMj := pfL_false h0 majL_typed hLB (by simp)
  have hpF := pfL_false h0 (e := mF ηBL) (ctorB_typed (is := Fin.elim0) hbBL) hBL (by simp)
  have hpNil := pfL_false h0 (nilT_typed hlBL hBL) hLB (by simp)
  have hT' : erS EpS (canonPf EBL) Ctx.nil (mT ηBL) = .construct iidB 1 List.nil := by
    unfold mT at hpT ⊢; rw [erS, boxIf_of_not hpT]; rfl
  have hF' : erS EpS (canonPf EBL) Ctx.nil (mF ηBL) = .construct iidB 0 List.nil := by
    unfold mF at hpF ⊢; rw [erS, boxIf_of_not hpF]; rfl
  have hNil : erS EpS (canonPf EBL) Ctx.nil (nilT ηLL (mB ηBL)) = .construct ListRun.iidL 0 List.nil := by
    unfold nilT at hpNil ⊢; rw [erS, boxIf_of_not hpNil]; rfl
  have hMj : erS EpS (canonPf EBL) Ctx.nil majL =
      mkApps (.construct ListRun.iidL 1 List.nil)
        (.construct iidB 0 List.nil :: .construct ListRun.iidL 0 List.nil :: List.nil) := by
    unfold majL consT at hpMj ⊢
    rw [erS, boxIf_of_not hpMj]
    simp only [List.ofFn_succ, List.ofFn_zero]
    rw [show (![mF ηBL] : Fin 1 → Expr ζBL 0 0) 0 = mF ηBL from rfl,
      show (![nilT ηLL (mB ηBL)] : Fin 1 → Expr ζBL 0 0) 0 = nilT ηLL (mB ηBL) from rfl, hF', hNil]
    rfl
  unfold tL listRecD at hp ⊢
  rw [erS, boxIf_of_not hp]
  have hLst : List.flatten (List.ofFn fun s : Fin 1 => List.ofFn fun c : Fin (listSig.nctors s) =>
      erS EpS (canonPf EBL) Ctx.nil (minsL ηLL (mB ηBL) motL (mT ηBL)
        (.var ⟨2, by show 2 < 0 + 1 + 1 + 1; omega⟩) s c)) =
      erS EpS (canonPf EBL) Ctx.nil (mT ηBL) ::
        erS EpS (canonPf EBL) Ctx.nil (minsL ηLL (mB ηBL) motL (mT ηBL)
          (.var ⟨2, by show 2 < 0 + 1 + 1 + 1; omega⟩) 0 ⟨1, by decide⟩) :: List.nil := by
    simp [List.ofFn_succ]
    rfl
  rw [hLst, hT', hN, hMj]
  rfl


end Erase

/-! ## The program, the α-check, the run, the theorem -/

open CaseTrees.Rec (listRecD listT nilT consT listCaseTele_eq) in
theorem tL_frag : InFrag tL := by
  unfold tL listRecD
  refine ⟨fun s c => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · show InFrag (mT ηBL)
      unfold mT
      exact ⟨fun f => f.elim0, fun f => f.elim0⟩
    · show InFrag (Ctx.lam _ _)
      rw [listCaseTele_eq]
      simp only [Ctx.lam, Tele.foldr]
      exact trivial
    · exact absurd hc (by simp)
  · unfold majL consT
    refine ⟨fun f => ?_, fun f => ?_⟩
    · fin_cases f
      show InFrag (EraseProof.Test.NV1.mF ηBL)
      unfold EraseProof.Test.NV1.mF
      exact ⟨fun f => f.elim0, fun f => f.elim0⟩
    · fin_cases f
      show InFrag (nilT ηLL (mB ηBL))
      unfold nilT
      exact ⟨fun f => f.elim0, fun f => f.elim0⟩

def AS : Allow ζBL := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

theorem uses_tLS : Uses (pfL EBL) AS Ctx.nil tL :=
  ListProp.uses_all _ AS (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) _ _

/-- **The main term of the kernel-checked run of the eraser and the erasure of `tL` with
the parameters as boxes are equal up to binder names** (kernel). -/
theorem alphaS : Anon.an ListRun.eL = Anon.an (ParBox.ap npS (erS EpS (pfL EBL) Ctx.nil tL)) := by
  rw [NaturalModel.Struct3.erS_agree wfBL (pfL_ok wfBL) (NaturalModel.Struct3.canonPf_ok wfBL) EpS tL
    .nil tL_typed tL_frag, tL_eraseS]
  exact lbEqB_sound (by decide +kernel)

/-- **The run of the emitted main term** in the emitted declarations (kernel). -/
theorem eL_evalP : Ev ρP ListRun.eL (.construct iidB 1 List.nil) := by
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (eq_of_isCtorVal ?_)
  decide +kernel

theorem HSS : HeadSound EBL (MR hm hi ρS) (HS2 hm hi) ν0 :=
  have h := (asmS hm hi).inv hm hi lokS bEnvS
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **Joint non-vacuity with a kernel-checked run of the eraser on a program with `List`**:
the eraser returns the program `p0 = (lenvP, eL)` on the Lean source of `tL` (`ListRun.hrun`),
and `⟦tL⟧ = ⟦B.t⟧` by `vdecide_alpha_par` from the kernel run of `eL` in `lenvP` and the
kernel-checked α-check `alphaS`. -/
theorem vdecide_listRun_emitted :
    Erasure.eraseEntry ListRun.view ListRun.cfg ListRun.e = pure (.untyped lenvP (some ListRun.eL), []) ∧
    den EBL (MR hm hi ρS) (HS2 hm hi) ν0 Ctx.nil tL Fin.elim0 =
      den EBL (MR hm hi ρS) (HS2 hm hi) ν0 Ctx.nil (mT ηBL) Fin.elim0 :=
  ⟨ListRun.hrun,
    EmitAlpha.vdecide_alpha_par hm hi lokS bEnvS (asmS hm hi) AS npS (ρE := ρP) rfl hlenvS
      tL_typed tL_frag uses_tLS
      (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρS wfBL (HSS hm hi) hbBL
        (wL_B hm hi lokS _ _) (fun _ _ _ _ _ _ => rfl))
      alphaS eL_evalP⟩




/-- **`EntryCheck.vdecide_entry` on `ListRun.e`**: the run of the eraser, the run of the emitted main
term and the bridge (the α branch: the emitted main term is STRUCT's erasure up to binder names and parameter boxes) are one kernel evaluation of `entryCheck`. -/
theorem vdecide_listRun_entry :
    (∃ lenvE tb inl, Erasure.eraseEntry ListRun.view ListRun.cfg ListRun.e = pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρS.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den EBL (MR hm hi ρS) (HS2 hm hi) ν0 Ctx.nil tL Fin.elim0 =
      den EBL (MR hm hi ρS) (HS2 hm hi) ν0 Ctx.nil (mT ηBL) Fin.elim0 :=
  EntryCheck.vdecide_entry hm hi lokS bEnvS (asmS hm hi) AS npS tL_typed tL_frag uses_tLS
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρS wfBL (HSS hm hi) hbBL
      (wL_B hm hi lokS _ _) (fun _ _ _ _ _ _ => rfl))
    ((NaturalModel.Struct3.erS_agree wfBL (pfL_ok wfBL) (NaturalModel.Struct3.canonPf_ok wfBL) EpS tL .nil tL_typed tL_frag).trans tL_eraseS) 1000 (by decide +kernel)

end NaturalModel.Struct3.EmitListRun
