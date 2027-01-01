import NaturalModel.Struct3.ListPropRun
import NaturalModel.Struct3.EmitAlpha

set_option autoImplicit false

/-!
# `tLP` with the shipped eraser's recursor encoding for `Nat` and `List`

The environment `F7` (`B`, `Dec`, `Eq`, `Iff`, `propext`, `Nat`, `List`) assembled with
`Asm.snocE` for `Nat` and `List`: their recursors erased by `recEncE` (the eraser's `recLets`
around `recFix`'s fixpoint), `List` a block with a parameter. `asmFE`; `tLP_evalE`: the run of
`erS` of `tLP` under this erasure (kernel); `vdecide_tLPE`.
-/

namespace NaturalModel.Struct3.ListProp

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 (Uses InFrag Allow ProofOracle erS erSS_eq pfL pfL_ok)
open EraseProof.Test.NV1 (bSig bBlock mB mT indB_typed ctorB_typed iidB)
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN indN_typed)
open CaseTrees.Rec (listSig listBlock)
open NaturalModel.Struct3.PropAxRun (E5 ζ5 tD tD_typed tD_frag ηB5)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.GRI (fl1 law1)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.MultiInst (ρG3 iidG3 slen)
open NaturalModel.Struct3.PropAxRun (decSig decBlock decBlock_wf decSig_ne eq_subsingleton
  iff_subsingleton)
open NaturalModel.Struct3.PropAx (EpSnoc EpSnoc_closed)
open NaturalModel.Struct3.EmitRec (EpSnocE recEncE recEncE_closed)
open NaturalModel.Struct3.EmitAlpha (cnN fnN misN hfnN)
open Metalean.ClassicalEnv

/-- `List.rec`'s minor premises and the field names of `List`'s constructors. -/
def cnL : Fin 2 → Lean.Name := ![`nil, `cons]
def fnL : Fin 2 → List Lean.Name := ![List.nil, `head :: `tail :: List.nil]
def misL : Fin 2 → Erasure.RecMinor :=
  ![⟨`nil, List.nil, List.nil⟩, ⟨`cons, `head :: `tail :: List.nil, ⟨0, 1, List.nil⟩ :: List.nil⟩]

theorem hfnL : ∀ c, (fnL c).length = (fun (c : Fin 2) => c.val) c + (fun (c : Fin 2) => c.val) c := by
  intro c; fin_cases c <;> rfl

abbrev EpFE6 : ErParams ζ6 :=
  EpSnocE EpF5 iidG2 (fun _ => 0) (fun c => c.val) (fun _ c => c) `Nat `t cnN fnN misN
abbrev EpFE7 : ErParams ζ7 :=
  EpSnocE EpFE6 iidG3 (fun c => c.val) (fun c => c.val) (fun _ c => c) `List `t cnL fnL misL

theorem hcFE6 : EpFE6.Closed :=
  EpSnocC_closed hcF5 (fun _ _ _ _ h => NaturalModel.Struct3.NatI.closedn_mkApps' rfl h)
    (fun _ K xs m hxs hm => recEncE_closed `Nat `t cnN fnN hfnN misN K xs m hxs hm)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **The assembly of `F7` with the eraser's recursor encoding for `Nat` and `List`.** -/
theorem asmFE : Asm hm hi LF F7 (HF7 hm hi) EpFE7 := by
  have a1 : Asm hm hi LF SK.IB.EB (HF1 hm hi) EpF1 := (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  have a2 : Asm hm hi LF PropAxRun.E2 (HF2 hm hi) EpF2 :=
    a1.snocG hm hi bD (by simp [LF]) hcF1 rfl decBlock rfl (decBlock_wf _) (fun _ => 0)
      (fun _ => rfl) (law1 2) (fun _ c => c) (fun _ _ => rfl)
  have a3 : Asm hm hi LF PropAxRun.E3 (HF3 hm hi) EpF3 :=
    a2.snocS hm hi hcF2 Eq.block eq_subsingleton rfl (fun _ _ f => Fin.elim0 f) (Eq.wf _)
  have a4 : Asm hm hi LF PropAxRun.E4 (HF4 hm hi) EpF4 :=
    a3.snocS hm hi hcF3 Iff.block iff_subsingleton rfl
      (fun _ c f => by fin_cases c; fin_cases f <;> rfl) (Iff.wf _)
  have a5 : Asm hm hi LF E5 (HF5 hm hi) EpF5 := a4.propext PropAxRun.heq4 PropAxRun.hiff4
  have a6 : Asm hm hi LF F6 (HF6 hm hi) EpFE6 :=
    EmitRec.Asm.snocE hm hi bN (by simp [LF]) (fun _ _ => rfl) a5 hcF5 eN nBlock rfl (nBlock_wf _)
      (fun _ => 0) (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl)
      `Nat `t cnN fnN hfnN misN
  exact EmitRec.Asm.snocE hm hi bL (by simp [LF]) (fun _ _ => rfl) a6 hcFE6 eL listBlock rfl
    (SK.LB.listBlock_wf _) (fun _ => 0) (castI_level eL listBlock (fun _ => rfl)) (law1 2)
    (fun _ c => c) (fun _ _ => rfl) `List `t cnL fnL hfnL misL

/-- **The run of the erasure under the eraser's recursor encoding** (kernel): `B.t`. -/
theorem tLP_evalE : Ev ρF (erS EpFE7 (pfL F7) .nil tLP) (.construct iidB 1 List.nil) := by
  rw [← erSS_eq EpFE7 (pfL F7) tLP .nil tLP_frag]
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (eq_of_isCtorVal ?_)
  decide +kernel

theorem HSFE : HeadSound F7 (MR hm hi ρF) (HF7 hm hi) ν0 :=
  have h := (asmFE hm hi).inv hm hi lokF bEnvF
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **`vdecide_tLP` with the eraser's recursor encoding for `Nat` and `List`.** -/
theorem vdecide_tLPE :
    den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil tLP Fin.elim0 =
      den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil (mT ηB7) Fin.elim0 :=
  vdecide_asm hm hi lokF bEnvF (asmFE hm hi) AF (pfL_ok wf7) tLP_typed tLP_frag uses_tLP
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρF wf7 (HSFE hm hi) hb7
      (wL_B hm hi lokF _ _) (fun _ _ _ _ _ _ => rfl))
    tLP_evalE

/-! ## The α-check with parameters -/

/-- The parameter counts the eraser declares: one for `Dec` (`iidG`) and `List` (`iidG3`). -/
def npF (kn : Kername) : Nat :=
  if kn == iidG.mutualBlockName || kn == iidG3.mutualBlockName then 1 else 0

/-- The λ□ environment with the parameters of `Dec` and `List`. -/
def ρFE : RParams := { ρF with lenv := ParBox.mapLenv npF ρF.lenv, sys := .lb _ _ }

/-- The program of `erS` with the parameters as boxes (`case` over one parameter for `Dec` and
`List`, their constructors applied to one box). -/
noncomputable def tbF : LBTerm := ParBox.ap npF (erS EpFE7 (pfL F7) Ctx.nil tLP)

theorem tbF_eval : Ev ρFE tbF (.construct iidB 1 List.nil) := by
  have h := ParBox.ap_eval (np := npF) (lenv := ρF.lenv) (by rfl) tLP_evalE
  exact h

/-- **`vdecide_alpha_par` with parameters** (`Dec` and `List` with one parameter each): every
hypothesis discharged, `tbF` in the environment `ρFE` that declares the parameters. -/
theorem vdecide_tLP_par :
    den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil tLP Fin.elim0 =
      den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil (mT ηB7) Fin.elim0 :=
  EmitAlpha.vdecide_alpha_par hm hi lokF bEnvF (asmFE hm hi) AF npF (ρE := ρFE) rfl rfl tLP_typed tLP_frag
    uses_tLP
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρF wf7 (HSFE hm hi) hb7
      (wL_B hm hi lokF _ _) (fun _ _ _ _ _ _ => rfl))
    rfl tbF_eval

end NaturalModel.Struct3.ListProp
