import NaturalModel.Struct3.EntryOracle
import NaturalModel.Struct3.EmitMixRec
import NaturalModel.Struct3.BoolMixRun.Data

open Metalean.OldSet

set_option autoImplicit false

/-!
# The entry point with the two constructor values decoupled

`entryCheckC` asks the emitted program and that of `erS` to reach the same constructor value
`construct i c []`. Over Lean's `Bool` they do not: `#erase` names the λ□ inductive `Bool`, the model's
`B` is declared as `B` (`NV0.lenvB`, `BEnv`), and the `hfo` lemmas are stated at `iidB`.
`entryCheckD` takes the emitted value `construct iE cE []` and the value `construct iS cS []` of `erS`'s program
separately. The α branch keeps the requirement that the two are equal (`lbEqB`); the run branch
checks each program against its own value. `vdecide_entry3` is `vdecide_entry2` with this check,
and `hfo` is about the value of `erS`'s program only.

Instance: `MixRecRun`'s program over `Bool`
(`@Bool.casesOn (fun _ => Bool) (@Bool.rec (fun _ => Bool) true false true) true false`,
`BoolMixRun`), with the model side taken from `EmitMixRec` (`B`, `tX`): the emitted program reaches
`construct Bool 1`, the program of `erS` `construct B 1`; `vdecide_boolMix_entry`.
-/

namespace NaturalModel.Struct3.EntryOracle

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS erSS pfL pfL_ok pfL2 erS_eq_erSS2 InFrag Uses)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)
open NaturalModel.Struct3.EntryCheck (gdEqB gdEqB_sound routeProg routeProg_entry noProjs
  equiv_noProjs)
open NaturalModel.Struct3.ListProp (isCtorVal eq_of_isCtorVal)

/-- **The check with the emitted value and the value of `erS`'s program given separately.** -/
def entryCheckD (n : Nat) (view : Erasure.EnvView) (cfg : Erasure.ErasureConfig) (e : Lean.Expr)
    (np : Kername → Nat) (lenvS : GlobalDeclarations) (s : LBTerm) (iE : InductiveId) (cE : Nat)
    (iS : InductiveId) (cS : Nat) : Bool :=
  match routeProg view cfg e with
  | some (lenvE, tb) =>
    isCtorVal iE cE (NaturalModel.LBEvalFuel.lbEvalEnv n lenvE tb) &&
      ((lbEqB (.construct iE cE List.nil) (.construct iS cS List.nil) &&
          gdEqB (Anon.mapLenvA (noProjs lenvE)) (Anon.mapLenvA (ParBox.mapLenv np lenvS)) &&
          EntryBox.boxEqB n (Anon.an tb) (Anon.an (ParBox.ap np s))) ||
        isCtorVal iS cS (NaturalModel.LBEvalFuel.lbEvalEnv n lenvS s))
  | none => false

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **The meta-theorem for every program the eraser emits, by `entryCheckD`**: the emitted
program reaches `construct iE cE []` in its declarations, and `hfo` is about the value
`construct iS cS []` of `erS`'s program. -/
theorem vdecide_entryD {ρ : RParams} {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : NaturalModel.Struct3.Allow ζ) (np : Kername → Nat) {view : Erasure.EnvView}
    {cfg : Erasure.ErasureConfig} {e : Lean.Expr} {t tB ttrue : Expr ζ 0 0}
    (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t) (hu : Uses (pfL E) A Ctx.nil t) {iE iS : InductiveId}
    {cE cS : Nat}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o (.construct iS cS List.nil) → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    {s : LBTerm} (hs : erS Ep (pfL E) Ctx.nil t = s) (n : Nat)
    (hchk : entryCheckD n view cfg e np ρ.lenv s iE cE iS cS = true) :
    (∃ lenvE tb inl, Erasure.eraseEntry view cfg e = pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρ.fl lenvE tb (.construct iE cE List.nil)) ∧
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  unfold entryCheckD at hchk
  split at hchk
  · rename_i lenvE tb hr
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
    obtain ⟨hv, hb⟩ := hchk
    obtain ⟨inl, hrun⟩ := routeProg_entry hr
    have hvE : LBEval ρ.fl lenvE tb (.construct iE cE List.nil) := by
      rw [hB.fl]
      exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (eq_of_isCtorVal hv)
    refine ⟨⟨lenvE, tb, inl, hrun, hvE⟩, ?_⟩
    rcases hb with ⟨⟨hq, hd⟩, ha⟩ | hw
    · have hq' := lbEqB_sound hq
      simp only [LBTerm.construct.injEq, and_true] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      let ρE : RParams := ⟨ρ.fl, noProjs lenvE, ρ.pairV, ρ.nodeV⟩
      rw [← hs] at ha
      exact EntryBox.vdecide_box_parA hm hi hL hB hA A np (ρE := ρE) rfl (gdEqB_sound hd) hty
        hfr hu hfo n ha (LenvTransfer.eval_transfer (equiv_noProjs lenvE) hvE)
    · have hw' : Ev ρ (erS Ep (pfL E) Ctx.nil t) (.construct iS cS List.nil) := by
        rw [hs]
        show LBEval ρ.fl ρ.lenv _ _
        rw [hB.fl]
        exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (eq_of_isCtorVal hw)
      have h := hA.inv hm hi hL hB
      exact vdecide_asm hm hi hL hB hA A (pfL_ok h.1) hty hfr hu hfo hw'
  · simp at hchk

/-- **`vdecide_entryD` with the erasure `erS` computed inside the check** (`pfL2`). -/
theorem vdecide_entry3 {ρ : RParams} {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : NaturalModel.Struct3.Allow ζ) (np : Kername → Nat) {view : Erasure.EnvView}
    {cfg : Erasure.ErasureConfig} {e : Lean.Expr} {t tB ttrue : Expr ζ 0 0}
    (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t) (hu : Uses (pfL E) A Ctx.nil t) {iE iS : InductiveId}
    {cE cS : Nat}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o (.construct iS cS List.nil) → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    (n : Nat)
    (hchk : entryCheckD n view cfg e np ρ.lenv (erSS Ep (pfL2 E) Ctx.nil t) iE cE iS cS = true) :
    (∃ lenvE tb inl, Erasure.eraseEntry view cfg e = pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρ.fl lenvE tb (.construct iE cE List.nil)) ∧
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 :=
  vdecide_entryD hm hi hL hB hA A np hty hfr hu hfo
    (erS_eq_erSS2 (hA.inv hm hi hL hB).1 Ep hty hfr) n hchk

end NaturalModel.Struct3.EntryOracle

namespace NaturalModel.Struct3.EmitMixRec

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Multi

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **A program over Lean's `Bool` through the entry point**: `#erase` reaches `Bool.true`
(`construct Bool 1`) in its declarations, the erasure `erS` of the same program over `B` reaches
`B.t` (`construct B 1`) in the declarations of the model side, and `⟦tX⟧ = ⟦B.t⟧`. One kernel evaluation. -/
theorem vdecide_boolMix_entry :
    (∃ lenvE tb inl, Erasure.eraseEntry BoolMixRun.view BoolMixRun.cfg BoolMixRun.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρX.fl lenvE tb (.construct BoolMixRun.iidBool 1 List.nil)) ∧
    den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil tX Fin.elim0 =
      den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil (mT ηB1) Fin.elim0 :=
  EntryOracle.vdecide_entry3 hm hi lokX bEnvX (asmX hm hi) AX (fun _ => 0) tX_typed tX_frag
    (ListProp.uses_all _ AX (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρX wf1 (HSX hm hi) hb1
      (wL_B hm hi lokX _ _) (fun _ _ _ _ _ _ => rfl))
    1000 (by decide +kernel)

end NaturalModel.Struct3.EmitMixRec
