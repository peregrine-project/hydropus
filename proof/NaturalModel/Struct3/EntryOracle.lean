import NaturalModel.Struct3.OracleHead
import NaturalModel.Struct3.EntryBox
import NaturalModel.Struct3.EmitPB
import NaturalModel.Struct3.EmitDB
import NaturalModel.Struct3.EmitListCase
import NaturalModel.Struct3.EmitListRun
import NaturalModel.Struct3.EmitTLQ

set_option autoImplicit false

/-!
# The entry-point theorem with the erasure `erS` computed by the kernel

`erS_eq_erSS2` gives the erasure `erS` as `erSS` under `pfL2`, which the kernel evaluates at
applications of λs and definitions (`OracleHead`). The five programs on which `pfL` does not reduce
(a type variable in argument position, the two projections, `List.casesOn`, and `List.rec`, whose
minor premises contain applications of the motive) pass `vdecide_entryB`
with `s := erSS Ep (pfL2 E) .nil t`, without unfolding `erS` by hand: each is one
`decide +kernel` over the run of the eraser, the run of the emitted term, the erasure and the
check. `vdecide_entry2` states this form once: the caller supplies no erasure. Its check
`entryCheckC` compares the declarations only in the α branch (`vdecide_entryC`; it accepts whatever
`entryCheckB` accepts, `entryCheckC_of_B`), so the run branch also covers programs whose emitted
declarations differ from those on the model side. `tLQP` (a term with an
application of the axiom `propext`) passes it as well (`vdecide_tLQP_entry2`).
-/

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS erSS pfL pfL_ok pfL2 erS_eq_erSS2 InFrag Uses)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Multi

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

namespace NaturalModel.Struct3.EntryOracle

open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.EntryCheck (gdEqB gdEqB_sound routeProg routeProg_entry noProjs
  equiv_noProjs)
open NaturalModel.Struct3.ListProp (isCtorVal eq_of_isCtorVal)

/-- **The check with the declarations compared only in the α branch**: the emitted main term
evaluates to `construct i c []`, and either the declarations agree (up to binder and projection
names and parameter boxes) and `boxEqB` relates the main terms, or the program of `erS` evaluates to
the same constructor in its own declarations. The run branch does not read the emitted
declarations. -/
def entryCheckC (n : Nat) (view : Erasure.EnvView) (cfg : Erasure.ErasureConfig) (e : Lean.Expr)
    (np : Kername → Nat) (lenvS : GlobalDeclarations) (s : LBTerm) (i : InductiveId) (c : Nat) :
    Bool :=
  match routeProg view cfg e with
  | some (lenvE, tb) =>
    isCtorVal i c (NaturalModel.LBEvalFuel.lbEvalEnv n lenvE tb) &&
      ((gdEqB (Anon.mapLenvA (noProjs lenvE)) (Anon.mapLenvA (ParBox.mapLenv np lenvS)) &&
          EntryBox.boxEqB n (Anon.an tb) (Anon.an (ParBox.ap np s))) ||
        isCtorVal i c (NaturalModel.LBEvalFuel.lbEvalEnv n lenvS s))
  | none => false

/-- `entryCheckC` accepts whatever `entryCheckB` accepts. -/
theorem entryCheckC_of_B {n : Nat} {view : Erasure.EnvView} {cfg : Erasure.ErasureConfig}
    {e : Lean.Expr} {np : Kername → Nat} {lenvS : GlobalDeclarations} {s : LBTerm}
    {i : InductiveId} {c : Nat} (h : EntryBox.entryCheckB n view cfg e np lenvS s i c = true) :
    entryCheckC n view cfg e np lenvS s i c = true := by
  unfold EntryBox.entryCheckB at h
  unfold entryCheckC
  split at h
  · rename_i hr
    rw [hr]
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    obtain ⟨⟨hd, hv⟩, hb⟩ := h
    exact ⟨hv, hb.imp (fun ha => ⟨hd, ha⟩) id⟩
  · simp at h

/-- **The meta-theorem for every program the shipped erasure emits, by `entryCheckC`.** -/
theorem vdecide_entryC {ρ : RParams} {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : NaturalModel.Struct3.Allow ζ) (np : Kername → Nat) {view : Erasure.EnvView}
    {cfg : Erasure.ErasureConfig} {e : Lean.Expr} {t tB ttrue : Expr ζ 0 0}
    (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t) (hu : Uses (pfL E) A Ctx.nil t) {i : InductiveId}
    {c : Nat}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o (.construct i c List.nil) → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    {s : LBTerm} (hs : erS Ep (pfL E) Ctx.nil t = s) (n : Nat)
    (hchk : entryCheckC n view cfg e np ρ.lenv s i c = true) :
    (∃ lenvE tb inl, Erasure.eraseEntry view cfg e = pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρ.fl lenvE tb (.construct i c List.nil)) ∧
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  unfold entryCheckC at hchk
  split at hchk
  · rename_i lenvE tb hr
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
    obtain ⟨hv, hb⟩ := hchk
    obtain ⟨inl, hrun⟩ := routeProg_entry hr
    have hvE : LBEval ρ.fl lenvE tb (.construct i c List.nil) := by
      rw [hB.fl]
      exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (eq_of_isCtorVal hv)
    refine ⟨⟨lenvE, tb, inl, hrun, hvE⟩, ?_⟩
    rcases hb with ⟨hd, ha⟩ | hw
    · let ρE : RParams := ⟨ρ.fl, noProjs lenvE, ρ.pairV, ρ.nodeV⟩
      rw [← hs] at ha
      exact EntryBox.vdecide_box_parA hm hi hL hB hA A np (ρE := ρE) rfl (gdEqB_sound hd) hty
        hfr hu hfo n ha (LenvTransfer.eval_transfer (equiv_noProjs lenvE) hvE)
    · have hw' : Ev ρ (erS Ep (pfL E) Ctx.nil t) (.construct i c List.nil) := by
        rw [hs]
        show LBEval ρ.fl ρ.lenv _ _
        rw [hB.fl]
        exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (eq_of_isCtorVal hw)
      have h := hA.inv hm hi hL hB
      exact vdecide_asm hm hi hL hB hA A (pfL_ok h.1) hty hfr hu hfo hw'
  · simp at hchk

/-- **The meta-theorem for every program the shipped erasure emits, with the erasure `erS` computed
inside the check.** `vdecide_entryC` with `s := erSS Ep (pfL2 E) .nil t`: no erasure is supplied
by the caller; the hypotheses are the typing, the fragment, `Uses`, `hfo`, and one Boolean. -/
theorem vdecide_entry2 {ρ : RParams} {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : NaturalModel.Struct3.Allow ζ) (np : Kername → Nat) {view : Erasure.EnvView}
    {cfg : Erasure.ErasureConfig} {e : Lean.Expr} {t tB ttrue : Expr ζ 0 0}
    (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t) (hu : Uses (pfL E) A Ctx.nil t) {i : InductiveId}
    {c : Nat}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o (.construct i c List.nil) → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    (n : Nat)
    (hchk : entryCheckC n view cfg e np ρ.lenv (erSS Ep (pfL2 E) Ctx.nil t) i c = true) :
    (∃ lenvE tb inl, Erasure.eraseEntry view cfg e = pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρ.fl lenvE tb (.construct i c List.nil)) ∧
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 :=
  vdecide_entryC hm hi hL hB hA A np hty hfr hu hfo
    (erS_eq_erSS2 (hA.inv hm hi hL hB).1 Ep hty hfr) n hchk

end NaturalModel.Struct3.EntryOracle

namespace NaturalModel.Struct3.EmitTyArg

open EraseProof.Test.NV1
open NaturalModel.Struct3.EmitMixRec (ρX lokX bEnvX HX1 asmX HSX AX)

/-- **The type-argument program by `vdecide_entryB`, with the erasure computed by the
kernel** (`erS_tTy` is not used). -/
theorem vdecide_tyArg_entry2 :
    (∃ lenvE tb inl, Erasure.eraseEntry TyArgRun.view TyArgRun.cfg TyArgRun.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρX.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil tTy Fin.elim0 =
      den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil (mT ηB1) Fin.elim0 :=
  EntryOracle.vdecide_entry2 hm hi lokX bEnvX (asmX hm hi) AX (fun _ => 0) tTy_typed tTy_frag
    (ListProp.uses_all _ AX (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρX wf1 (HSX hm hi) hb1
      (wL_B hm hi lokX _ _) (fun _ _ _ _ _ _ => rfl))
    1000 (by decide +kernel)

end NaturalModel.Struct3.EmitTyArg

namespace NaturalModel.Struct3.EmitPB

open EraseProof.Test.NV1 (iidB mT hb1)

/-- **The projection program `PB.b (PB.mk B.f B.t)` with the erasure computed by the kernel**
(`erS_tPB` is not used). -/
theorem vdecide_pb_entry2 :
    (∃ lenvE tb inl, Erasure.eraseEntry PBRun.view PBRun.cfg PBRun.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρPB.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den E3 (MR hm hi ρPB) (HPB3 hm hi) ν0 Ctx.nil tPB Fin.elim0 =
      den E3 (MR hm hi ρPB) (HPB3 hm hi) ν0 Ctx.nil (mT ηB3) Fin.elim0 :=
  EntryOracle.vdecide_entry2 hm hi lokPB bEnvPB (asmPB3 hm hi) A3 (fun _ => 0) tPB_typed tPB_frag
    (ListProp.uses_all _ A3 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρPB wf3 (HSPB3 hm hi) hb3
      (wL_B hm hi lokPB _ _) (fun _ _ _ _ _ _ => rfl))
    1000 (by decide +kernel)

end NaturalModel.Struct3.EmitPB

namespace NaturalModel.Struct3.EmitDB

open EraseProof.Test.NV1 (iidB mT)

/-- **The projection program `DB.d (DB.mk (p := ∀ q : Prop, q) B.t)` with the erasure
computed by the kernel** (`erS_tDB` is not used). -/
theorem vdecide_db_entry2 :
    (∃ lenvE tb inl, Erasure.eraseEntry DBRun.view DBRun.cfg DBRun.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρDB.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den E3 (MR hm hi ρDB) (HDB3 hm hi) ν0 Ctx.nil tDB Fin.elim0 =
      den E3 (MR hm hi ρDB) (HDB3 hm hi) ν0 Ctx.nil (mT ηB3) Fin.elim0 :=
  EntryOracle.vdecide_entry2 hm hi lokDB bEnvDB (asmDB3 hm hi) A3 npDB tDB_typed tDB_frag
    (ListProp.uses_all _ A3 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρDB wf3 (HSDB3 hm hi) hb3
      (wL_B hm hi lokDB _ _) (fun _ _ _ _ _ _ => rfl))
    1000 (by decide +kernel)

end NaturalModel.Struct3.EmitDB

namespace NaturalModel.Struct3.EmitListCase

open NaturalModel.Struct3.SK.LB (EBL ηBL wfBL hbBL)
open NaturalModel.Struct3.EmitListRun (ρS npS lokS bEnvS AS)
open EraseProof.Test.NV1 (iidB mT)

/-- **`List.casesOn [B.f] B.f (fun _ _ => B.t)` with the erasure computed by the kernel**
(`tLC_eraseH`, `hsLC` are not used). -/
theorem vdecide_listCase_entry2 :
    (∃ lenvE tb inl, Erasure.eraseEntry ListCaseRun.view ListCaseRun.cfg ListCaseRun.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρS.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den EBL (MR hm hi ρS) (EmitListRun.HS2 hm hi) ν0 Ctx.nil tLC Fin.elim0 =
      den EBL (MR hm hi ρS) (EmitListRun.HS2 hm hi) ν0 Ctx.nil (mT ηBL) Fin.elim0 :=
  EntryOracle.vdecide_entry2 hm hi lokS bEnvS (asmSH hm hi) AS npS tLC_typed tLC_frag
    (ListProp.uses_all _ AS (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρS wfBL (HSH hm hi) hbBL
      (wL_B hm hi lokS _ _) (fun _ _ _ _ _ _ => rfl))
    1000 (by decide +kernel)

end NaturalModel.Struct3.EmitListCase

namespace NaturalModel.Struct3.EmitListRun

open NaturalModel.Struct3.SK.LB (EBL ηBL wfBL hbBL tL tL_typed)
open EraseProof.Test.NV1 (iidB mT)

/-- **`List.rec B.t (fun _ _ ih => ih) [B.f]` with the erasure computed by the kernel**
(`tL_eraseS` is not used). -/
theorem vdecide_listRun_entry2 :
    (∃ lenvE tb inl, Erasure.eraseEntry ListRun.view ListRun.cfg ListRun.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρS.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den EBL (MR hm hi ρS) (HS2 hm hi) ν0 Ctx.nil tL Fin.elim0 =
      den EBL (MR hm hi ρS) (HS2 hm hi) ν0 Ctx.nil (mT ηBL) Fin.elim0 :=
  EntryOracle.vdecide_entry2 hm hi lokS bEnvS (asmS hm hi) AS npS tL_typed tL_frag uses_tLS
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρS wfBL (HSS hm hi) hbBL
      (wL_B hm hi lokS _ _) (fun _ _ _ _ _ _ => rfl))
    1000 (by decide +kernel)

end NaturalModel.Struct3.EmitListRun

namespace NaturalModel.Struct3.EmitTLQ

open NaturalModel.Struct3.ListProp
open EraseProof.Test.NV1 (iidB mT)

/-- **`tLQ` with `hpx` unfolded to `(fun _ => rfl) (propext P Q h)`, through the entry point**:
`pfL2` reaches the application of the axiom `propext` through `tyHead` (the codomain of its type),
so the erasure is computed in the check (`erSS_tLQP`, the transport by `PEq`, is not used). -/
theorem vdecide_tLQP_entry2 :
    (∃ lenvE tb inl, Erasure.eraseEntry ListRun2.view ListRun2.cfg ListRun2.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρQ.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den F7 (MR hm hi ρQ) (HQ7 hm hi) ν0 Ctx.nil tLQP Fin.elim0 =
      den F7 (MR hm hi ρQ) (HQ7 hm hi) ν0 Ctx.nil (mT ηB7) Fin.elim0 :=
  EntryOracle.vdecide_entry2 hm hi lokQ bEnvQ (asmQ hm hi) AF npQ tLQP_typed tLQP_frag uses_tLQP
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρQ wf7 (HSQ hm hi) hb7
      (wL_B hm hi lokQ _ _) (fun _ _ _ _ _ _ => rfl))
    1000 (by decide +kernel)

end NaturalModel.Struct3.EmitTLQ
