import NaturalModel.Struct3.EmitListRun
import NaturalModel.Struct3.HybRec
import NaturalModel.Struct3.ListCaseRun.Run

set_option autoImplicit false

/-!
# `List.casesOn` on a block with a parameter and a recursive field, by `vdecide_entry`

`List.casesOn (motive := fun _ => B) [B.f] B.f (fun _ _ => B.t)` (`ListCaseRun`). The term
`tLC` has `List.casesOn` unfolded to `List.rec` with the minor premise `fun _ _ _ => B.t` for
`cons` (its induction hypothesis unused). `List` is assembled with the hybrid recursor erasure
(`HybRec.Asm.snocH`, one parameter) over `EmitListRun`'s declarations; its erasure with the
parameter boxes is the emitted `case` up to binder names, and `vdecide_listCase_entry` closes by
one kernel evaluation of `entryCheck`.
-/

namespace NaturalModel.Struct3.EmitListCase

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (Uses InFrag Allow erS erSS_eq pfL pfL_ok)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.GRI (fl1 law1)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.ListProp (cnL fnL misL hfnL Ep0)
open NaturalModel.Struct3.SK.LB (EBL ζBL ηBL ηLL wfBL hbBL hlBL motL majL hBL motL_app majL_typed
  motL_typed motL_wk mB_wkL)
open NaturalModel.Struct3.SK.IB (EB ζB wfB)
open NaturalModel.Struct3.EmitListRun (ρS lenvS npS bLS LS lokS bEnvS HS1 HS2 AS)
open EraseProof.Test.NV1 (bSig bBlock mB mT mF iidB)
open CaseTrees.Rec (listSig listBlock listT nilT consT listRecD listRecD_typed listVars_typed
  nilT_typed consT_typed)

universe u

/-! ## The term -/

/-- `List.casesOn [B.f] B.f (fun _ _ => B.t)` with `List.casesOn` unfolded. -/
def tLC : Expr ζBL 0 0 := listRecD ηLL (.succ .zero) (mB ηBL) motL (mF ηBL) (mT ηBL) majL

theorem hfL : EBL[(.nil : Ctx ζBL 0 0 0)] ⊢ mF ηBL : .app motL (nilT ηLL (mB ηBL)) :=
  .defeqDF (motL_app (nilT_typed hlBL hBL)).symm
    (EraseProof.Test.NV1.ctorB_typed (is := Fin.elim0) hbBL)

theorem hsbT : EBL[(.nil : Ctx ζBL 0 0 0) ++ (listBlock : Inductive ζBL listSig).caseTele (n := 0)
      ηLL Fin.elim0 ![mB ηBL] (fun _ => motL) 0 1] ⊢
    (mT ηBL : Expr ζBL 0 (0 + 1 + 1 + 1)) :
    .app (motL : Expr ζBL 0 0).wk.wk.wk (consT ηLL (mB ηBL : Expr ζBL 0 0).wk.wk.wk
      (.var ⟨0, by show 0 < 0 + 1 + 1 + 1; omega⟩) (.var ⟨1, by show 1 < 0 + 1 + 1 + 1; omega⟩)) := by
  obtain ⟨hv0, hv1, hv2⟩ := listVars_typed wfBL hlBL (Γ := .nil) .nil hBL motL_typed
  simp only [motL_wk, mB_wkL] at hv0 hv1 hv2 ⊢
  have hcons := consT_typed hlBL hBL hv0 hv1
  exact .defeqDF (motL_app hcons).symm (EraseProof.Test.NV1.ctorB_typed (is := Fin.elim0) hbBL)

theorem tLC_typed : EBL[.nil] ⊢ tLC : mB ηBL :=
  .defeqDF (motL_app majL_typed)
    (listRecD_typed wfBL hlBL .nil hBL motL_typed hfL hsbT majL_typed)

theorem tLC_frag : InFrag tLC := by
  unfold tLC listRecD
  refine ⟨fun s c => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · exact ⟨fun f => f.elim0, fun f => f.elim0⟩
    · exact ⟨fun f => f.elim0, fun f => f.elim0⟩
    · exact absurd hc (by simp)
  · unfold majL consT nilT
    exact ⟨fun f => by fin_cases f <;> exact ⟨fun f => f.elim0, fun f => f.elim0⟩,
      fun f => by fin_cases f; exact ⟨fun f => f.elim0, fun f => f.elim0⟩⟩

/-! ## The assembly with the hybrid erasure for `List` -/

theorem lenvClosedS : LenvClosed ρS.lenv := by
  intro kn cb b h
  unfold lookupConst at h
  split at h
  · rename_i heq
    have hm := List.mem_of_find?_eq_some heq
    simp [ρS, lenvS] at hm
  · cases h

abbrev EpSH : ErParams ζBL :=
  HybRec.EpSnocH (EpSnocB Ep0) ListRun.iidL (fun c => c.val) (fun c => c.val) (fun _ c => c)
    `List `t cnL fnL misL


section Erase

open EraseProof.Test.NV1
open CaseTrees.Rec (listSig listBlock listT nilT consT listRecD minsL listRecD_typed listVars_typed
  listCtx_ok listCaseTele_eq nilT_typed consT_typed listT_typed)
open NaturalModel.Struct3.SK.LB (pfL_false consMin_eq mB_wkN1 motL_wkN2 motL_wk mB_wkL listTB_wk
  hBL hLB motL_app motL_typed majL_typed)
open NaturalModel.Struct3 (canonPf erS_lam erS_var boxIf_of_not)

/-- The erased minor premise of `cons`: `λ a l ih. B.t`. -/
def svT : LBTerm := .lambda .anon (.lambda .anon (.lambda .anon (.construct iidB 1 List.nil)))

theorem consMinT_eq : (minsL ηLL (mB ηBL) motL (mF ηBL) (mT ηBL) 0 ⟨1, by decide⟩ : Expr ζBL 0 0) =
    .lam (mB ηBL) (.lam (listT ηLL ((mB ηBL).wkN 1)) (.lam (.app ((motL : Expr ζBL 0 0).wkN 2)
      (.var ⟨1, by omega⟩)) (mT ηBL))) := by
  show Ctx.lam _ _ = _
  rw [listCaseTele_eq]
  rfl

/-- The erasure `erS` of `tLC` under `EpSH`. -/
theorem tLC_eraseH : erS EpSH (canonPf EBL) Ctx.nil tLC =
    EpSH.recr ηLL 0 (.construct iidB 0 List.nil :: svT :: List.nil)
      (mkApps (.construct ListRun.iidL 1 List.nil)
        (.construct iidB 0 List.nil :: .construct ListRun.iidL 0 List.nil :: List.nil)) := by
  have h0 : EBL[(Ctx.nil : Ctx ζBL 0 0 0)] ⊢ ok := .nil
  have hctx := listCtx_ok wfBL hlBL h0 hBL motL_typed
  rw [listCaseTele_eq] at hctx
  obtain ⟨hv0, hv1, hv2⟩ := listVars_typed wfBL hlBL (Γ := .nil) h0 hBL motL_typed
  rw [listCaseTele_eq] at hv0 hv1 hv2
  simp only [motL_wk, mB_wkL] at hv0 hv1 hv2
  have hsb := hsbT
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
      (mT ηBL) = false := pfL_false hctx hsb hC (by simp)
  have inner := Defeq.lamDF hI hC hC hsb hsb
  have hpI := pfL_false hc2 inner (.forallEDF hI hC hC) (by simp [Level.eval_imax])
  have hPiI := Defeq.forallEDF hI hC hC
  have mid := Defeq.lamDF hL hPiI hPiI inner inner
  have hpM := pfL_false hc1 mid (.forallEDF hL hPiI hPiI) (by simp [Level.eval_imax])
  have hPiM := Defeq.forallEDF hL hPiI hPiI
  have outer := Defeq.lamDF hBL hPiM hPiM mid mid
  have hpO := pfL_false h0 outer (.forallEDF hBL hPiM hPiM) (by simp [Level.eval_imax])
  have hN : erS EpSH (canonPf EBL) Ctx.nil
      (minsL ηLL (mB ηBL) motL (mF ηBL) (mT ηBL) 0 ⟨1, by decide⟩) = svT := by
    rw [consMinT_eq, erS_lam, boxIf_of_not hpO, erS_lam, boxIf_of_not hpM, erS_lam,
      boxIf_of_not hpI]
    unfold mT at hpV ⊢
    rw [erS, boxIf_of_not hpV]
    rfl
  have hp := pfL_false h0 tLC_typed hBL (by simp)
  have hpT := pfL_false h0 (e := mT ηBL) (ctorB_typed (is := Fin.elim0) hbBL) hBL (by simp)
  have hpMj := pfL_false h0 majL_typed hLB (by simp)
  have hpF := pfL_false h0 (e := mF ηBL) (ctorB_typed (is := Fin.elim0) hbBL) hBL (by simp)
  have hpNil := pfL_false h0 (nilT_typed hlBL hBL) hLB (by simp)
  have hT' : erS EpSH (canonPf EBL) Ctx.nil (mT ηBL) = .construct iidB 1 List.nil := by
    unfold mT at hpT ⊢; rw [erS, boxIf_of_not hpT]; rfl
  have hF' : erS EpSH (canonPf EBL) Ctx.nil (mF ηBL) = .construct iidB 0 List.nil := by
    unfold mF at hpF ⊢; rw [erS, boxIf_of_not hpF]; rfl
  have hNil : erS EpSH (canonPf EBL) Ctx.nil (nilT ηLL (mB ηBL)) = .construct ListRun.iidL 0 List.nil := by
    unfold nilT at hpNil ⊢; rw [erS, boxIf_of_not hpNil]; rfl
  have hMj : erS EpSH (canonPf EBL) Ctx.nil majL =
      mkApps (.construct ListRun.iidL 1 List.nil)
        (.construct iidB 0 List.nil :: .construct ListRun.iidL 0 List.nil :: List.nil) := by
    unfold majL consT at hpMj ⊢
    rw [erS, boxIf_of_not hpMj]
    simp only [List.ofFn_succ, List.ofFn_zero]
    rw [show (![mF ηBL] : Fin 1 → Expr ζBL 0 0) 0 = mF ηBL from rfl,
      show (![nilT ηLL (mB ηBL)] : Fin 1 → Expr ζBL 0 0) 0 = nilT ηLL (mB ηBL) from rfl, hF', hNil]
    rfl
  unfold tLC listRecD at hp ⊢
  rw [erS, boxIf_of_not hp]
  have hLst : List.flatten (List.ofFn fun s : Fin 1 => List.ofFn fun c : Fin (listSig.nctors s) =>
      erS EpSH (canonPf EBL) Ctx.nil (minsL ηLL (mB ηBL) motL (mF ηBL) (mT ηBL) s c)) =
      erS EpSH (canonPf EBL) Ctx.nil (mF ηBL) ::
        erS EpSH (canonPf EBL) Ctx.nil (minsL ηLL (mB ηBL) motL (mF ηBL) (mT ηBL) 0 ⟨1, by decide⟩)
          :: List.nil := by
    simp [List.ofFn_succ]
    rfl
  rw [hLst, hF', hN, hMj]
  rfl



end Erase

theorem hsLC : erS EpSH (pfL EBL) Ctx.nil tLC =
    EpSH.recr ηLL 0 (.construct iidB 0 List.nil :: svT :: List.nil)
      (mkApps (.construct ListRun.iidL 1 List.nil)
        (.construct iidB 0 List.nil :: .construct ListRun.iidL 0 List.nil :: List.nil)) := by
  rw [NaturalModel.Struct3.erS_agree wfBL (pfL_ok wfBL) (NaturalModel.Struct3.canonPf_ok wfBL) EpSH
    tLC .nil tLC_typed tLC_frag, tLC_eraseH]

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

theorem asmSH : Asm hm hi LS EBL (HS2 hm hi) EpSH := by
  have a1 : Asm hm hi LS EB (HS1 hm hi) (EpSnocB Ep0) :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  exact HybRec.Asm.snocH hm hi bLS (by simp [LS]) (fun _ _ => rfl) lenvClosedS a1
    (EpSnocB_closed (closed_nil Ep0)) SK.GP.eL listBlock rfl
    (SK.LB.listBlock_wf _) (fun _ => 0) (castI_level SK.GP.eL listBlock (fun _ => rfl)) (law1 2)
    (fun _ c => c) (fun _ _ => rfl) `List `t cnL fnL hfnL misL

theorem HSH : HeadSound EBL (MR hm hi ρS) (HS2 hm hi) ν0 :=
  have h := (asmSH hm hi).inv hm hi lokS bEnvS
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **The meta-theorem at `List.casesOn` (a parameter, a recursive field), with the
hybrid erasure**: the run of the eraser, the run of the emitted `case` and the α-check with the
parameter boxes in one kernel evaluation. -/
theorem vdecide_listCase_entry :
    (∃ lenvE tb inl, Erasure.eraseEntry ListCaseRun.view ListCaseRun.cfg ListCaseRun.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρS.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den EBL (MR hm hi ρS) (HS2 hm hi) ν0 Ctx.nil tLC Fin.elim0 =
      den EBL (MR hm hi ρS) (HS2 hm hi) ν0 Ctx.nil (mT ηBL) Fin.elim0 :=
  EntryCheck.vdecide_entry hm hi lokS bEnvS (asmSH hm hi) AS npS tLC_typed tLC_frag
    (ListProp.uses_all _ AS (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρS wfBL (HSH hm hi) hbBL
      (wL_B hm hi lokS _ _) (fun _ _ _ _ _ _ => rfl))
    (hsLC) 1000 (by decide +kernel)

end NaturalModel.Struct3.EmitListCase
