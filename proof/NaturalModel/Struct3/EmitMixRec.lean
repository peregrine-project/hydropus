import NaturalModel.Struct3.EmitNegRec
import NaturalModel.Struct3.EntryCheck
import NaturalModel.Struct3.MixRecRun.Run

open Metalean.OldSet

set_option autoImplicit false

/-!
# A recursor reached directly and through `casesOn`: the forward bridge

`#erase (B.casesOn (motive := fun _ => B) (B.rec (motive := fun _ => B) B.t B.f B.t) B.t B.f)`
emits the declaration `B` and the main term `tbX`: the outer `B.casesOn` is a λ□ `case`, the inner
`B.rec` the `recFix` encoding (`let`-bound minor premises and a `fix`). `hrunX`
(`MixRecRun.hrun`) is the kernel-checked run of `#erase`'s entry point that returns them;
`tbX_tbXT` relates `tbX` to the printed term (transcribed). The typed
translation unfolds `B.casesOn` by its definition, so the term is
`tX = B.rec B.t B.f (B.rec B.t B.f B.t)` (`recX`), and `EpSnocB` erases both recursors to a `case`.
The two programs are not α-equivalent at the inner recursor (`alpha_failsX`). The
bridge is the forward direction (`vdecide_asm_fwd`) from the two kernel runs (`hsX`, `htbX`):
`vdecide_mixRec_emitted`, and with the run of the entry point `vdecide_mixRec_joint`.
-/

namespace NaturalModel.Struct3.EmitMixRec

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS erSS_eq pfL pfL_ok InFrag Uses)
open NaturalModel.Struct3.NV0 (lenvB)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.DefPolyInst (Ep0 EpB1)
open NaturalModel.Struct3.EmitFwd (EmitFwd vdecide_asm_fwd)
open NaturalModel.Struct3.BlockKB (MR SR)

/-! ## The typed term -/

/-- The minor premises of `B.rec B.t B.f`: `B.t` for `B.f`, `B.f` for `B.t`. -/
def mins0 : (t : Fin 1) → Fin (bSig.nctors t) → Expr ζ1 0 0
  | _, ⟨0, _⟩ => mT ηB1
  | _, ⟨_ + 1, _⟩ => mF ηB1

/-- `B.rec (motive := fun _ => B) B.t B.f maj`. -/
def recX (maj : Expr ζ1 0 0) : Expr ζ1 0 0 :=
  .recr ηB1 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => mvB ηB1) mins0 Fin.elim0 maj

/-- The program with `B.casesOn` unfolded: `B.rec B.t B.f (B.rec B.t B.f B.t)`. -/
def tX : Expr ζ1 0 0 := recX (recX (mT ηB1))

theorem recX_typed {maj : Expr ζ1 0 0} (hv : E1[.nil] ⊢ maj : mB ηB1) :
    E1[.nil] ⊢ recX maj : mB ηB1 := by
  have hF1 : E1[(Ctx.nil : Ctx ζ1 0 0 0)] ⊢ (mF ηB1 : Expr ζ1 0 0) : mB ηB1 := ctorB_typed hb1
  have hT1 : E1[(Ctx.nil : Ctx ζ1 0 0 0)] ⊢ (mT ηB1 : Expr ζ1 0 0) : mB ηB1 := ctorB_typed hb1
  have h := Defeq.recrDF (E := E1) (Γ := (Ctx.nil : Ctx ζ1 0 0 0)) (η := ηB1) (s := 0)
    (ls := Fin.elim0) (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0)
    (ms₁ := fun _ => mvB ηB1) (ms₂ := fun _ => mvB ηB1) (mins₁ := mins0) (mins₂ := mins0)
    (is₁ := Fin.elim0) (is₂ := Fin.elim0) (maj₁ := maj) (maj₂ := maj) (recAllowedB hb1)
    (fun p => Fin.elim0 p) ?_ ?_ (fun i => Fin.elim0 i) hv ?_
  · exact .defeqDF (mvB_beta hb1 hv) h
  · intro s; fin_cases s; rw [hb1]; exact typed_of_eq (mvB_typed hb1) (by nvsimp [mMot])
  · intro s c; fin_cases s; fin_cases c <;> rw [hb1]
    · exact typed_of_eq (.defeqDF (mvB_beta hb1 hF1).symm hT1) (by nvsimp [mvB, mT, mF, Expr.wkN])
    · exact typed_of_eq (.defeqDF (mvB_beta hb1 hT1).symm hF1) (by nvsimp [mvB, mT, mF, Expr.wkN])
  · exact appMot_typed hb1 (mvB_typed hb1) hv

theorem tX_typed : E1[.nil] ⊢ tX : mB ηB1 :=
  recX_typed (recX_typed (ctorB_typed hb1))

theorem recX_frag {maj : Expr ζ1 0 0} (h : InFrag maj) : InFrag (recX maj) := by
  refine ⟨fun s c => ?_, h⟩
  fin_cases s
  match c with
  | ⟨0, _⟩ => exact ⟨fun f => f.elim0, fun f => f.elim0⟩
  | ⟨1, _⟩ => exact ⟨fun f => f.elim0, fun f => f.elim0⟩

theorem tX_frag : InFrag tX :=
  recX_frag (recX_frag ⟨fun f => f.elim0, fun f => f.elim0⟩)

/-! ## The emitted program -/

/-- **The main term that `#erase`'s entry point emits** (`MixRecRun.caseM`). -/
def tbX : LBTerm := MixRecRun.caseM

/-- The main term as `#erase` prints it (transcribed): the outer `case` of `B.casesOn` on the
`recFix` encoding of the inner `B.rec`. -/
def tbXT : LBTerm :=
  .case (iidB, 0)
    (.letIn (.named "f") (.construct iidB 1 List.nil)
      (.letIn (.named "t") (.construct iidB 0 List.nil)
        (.app (.fix (⟨.named "B.rec", .lambda (.named "t") (.case (iidB, 0) (.bvar 0)
            ((List.nil, .bvar 3) :: (List.nil, .bvar 2) :: List.nil)), 0⟩ :: List.nil) 0)
          (.construct iidB 1 List.nil))))
    ((List.nil, .construct iidB 1 List.nil) :: (List.nil, .construct iidB 0 List.nil) :: List.nil)

/-- The emitted main term is the printed one up to binder names (kernel). -/
theorem tbX_tbXT : Anon.an tbX = Anon.an tbXT :=
  EmitTLP.lbEqB_sound (by decide +kernel)

/-- The declaration `#erase` prints: `B`. -/
def ρX : RParams := ⟨defaultFlags, lenvB, fun _ _ => .box, fun _ _ => .box⟩

theorem lokX : LOK (List.nil : List (GBlk ρX)) where
  pw := List.Pairwise.nil
  neB := fun _ h => nomatch h

theorem bEnvX : NaturalModel.Struct3.SK.GP.BEnv ρX := ⟨rfl, rfl, rfl⟩

/-- The erasure `erS` of `tX`: `case (case B.t [B.t, B.f]) [B.t, B.f]`. -/
def tXL : LBTerm :=
  .case (iidB, 0) (.case (iidB, 0) (.construct iidB 1 List.nil)
    ((List.nil, .construct iidB 1 List.nil) :: (List.nil, .construct iidB 0 List.nil) :: List.nil))
    ((List.nil, .construct iidB 1 List.nil) :: (List.nil, .construct iidB 0 List.nil) :: List.nil)

theorem erS_tX : erS EpB1 (pfL E1) .nil tX = tXL := by
  rw [← erSS_eq EpB1 (pfL E1) tX .nil tX_frag]
  exact EmitTLP.lbEqB_sound (by decide +kernel)

/-- The program of `erS` and the emitted one are not α-equivalent: the inner recursor. -/
theorem alpha_failsX : Anon.an tbX ≠ Anon.an (erS EpB1 (pfL E1) .nil tX) := by
  rw [tbX_tbXT, erS_tX]
  intro h
  simp only [Anon.an, tbXT, tXL, LBTerm.case.injEq] at h
  exact absurd h.2.1 (by simp)

/-- **The run of `#erase`'s entry point** on the program (`MixRecRun.hrun`). -/
theorem hrunX : Erasure.eraseEntry MixRecRun.view MixRecRun.cfg MixRecRun.e =
    pure (.untyped ρX.lenv (some tbX), List.nil) :=
  MixRecRun.hrun

/-- The run of the erasure `erS` (kernel). -/
theorem hsX : Ev ρX (erS EpB1 (pfL E1) .nil tX) (.construct iidB 1 List.nil) := by
  rw [← erSS_eq EpB1 (pfL E1) tX .nil tX_frag]
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (ListProp.eq_of_isCtorVal ?_)
  decide +kernel

/-- The run of the emitted main term (kernel). -/
theorem htbX : Ev ρX tbX (.construct iidB 1 List.nil) := by
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (ListProp.eq_of_isCtorVal ?_)
  decide +kernel

/-- **The forward bridge**, from the two runs and determinism. -/
theorem fwdX : EmitFwd ρX (erS EpB1 (pfL E1) .nil tX) tbX := fun w hw => by
  have := Test.LBEval.deterministic hw hsX
  subst this
  exact htbX

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev HX1 : HeadSem ζ1 (MR hm hi ρX) :=
  (HeadSem.trivial .nil _).snoc
    ((IndL hm hi (List.nil : List (GBlk ρX))).sem Env.nil (HeadSem.trivial .nil _) bBlock)

theorem asmX : Asm hm hi (List.nil : List (GBlk ρX)) E1 (HX1 hm hi) EpB1 :=
  (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)

theorem HSX : HeadSound E1 (MR hm hi ρX) (HX1 hm hi) ν0 :=
  have h := (asmX hm hi).inv hm hi lokX bEnvX
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

def AX : Allow ζ1 := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

/-- **The meta-theorem of the glued model at a program that reaches `B`'s recursor both through `B.casesOn` and
directly**, over the declaration `#erase` prints: the bridge is `EmitFwd` (`fwdX`), the run is the
emitted main term's (`htbX`); `⟦B.casesOn (B.rec B.t B.f B.t) B.t B.f⟧ = ⟦B.t⟧`. -/
theorem vdecide_mixRec_emitted :
    den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil tX Fin.elim0 =
      den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil (mT ηB1) Fin.elim0 :=
  vdecide_asm_fwd hm hi lokX bEnvX (asmX hm hi) AX tX_typed tX_frag
    (ListProp.uses_all _ AX (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρX wf1 (HSX hm hi) hb1
      (wL_B hm hi lokX _ _) (fun _ _ _ _ _ _ => rfl))
    fwdX htbX

/-- **The run of `#erase`'s entry point and the meta-theorem on the same program**:
the entry point returns `B` and `tbX`, and `⟦tX⟧ = ⟦B.t⟧` through the forward bridge. -/
theorem vdecide_mixRec_joint :
    Erasure.eraseEntry MixRecRun.view MixRecRun.cfg MixRecRun.e =
        pure (.untyped ρX.lenv (some tbX), List.nil) ∧
      den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil tX Fin.elim0 =
        den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil (mT ηB1) Fin.elim0 :=
  ⟨hrunX, vdecide_mixRec_emitted hm hi⟩




/-- **`EntryCheck.vdecide_entry` on `MixRecRun.e`**: the run of the entry point, the run of the emitted main
term and the bridge (the run branch: the erasure `erS` and the emitted main term reach the same constructor value) are one kernel evaluation of `entryCheck`. -/
theorem vdecide_mixRec_entry :
    (∃ lenvE tb inl, Erasure.eraseEntry MixRecRun.view MixRecRun.cfg MixRecRun.e = pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρX.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil tX Fin.elim0 =
      den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil (mT ηB1) Fin.elim0 :=
  EntryCheck.vdecide_entry hm hi lokX bEnvX (asmX hm hi) AX (fun _ => 0) tX_typed tX_frag (ListProp.uses_all _ AX (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρX wf1 (HSX hm hi) hb1
      (wL_B hm hi lokX _ _) (fun _ _ _ _ _ _ => rfl))
    (NaturalModel.Struct3.erSS_eq _ _ _ _ tX_frag).symm 1000 (by decide +kernel)

end NaturalModel.Struct3.EmitMixRec
