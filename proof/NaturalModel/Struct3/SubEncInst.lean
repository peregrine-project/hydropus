import NaturalModel.Struct3.SubEnc

set_option autoImplicit false

/-!
# `tLP` with the shipped eraser's recursor encodings for `Eq`, `Nat` and `List`

`F7` (`B`, `Dec`, `Eq`, `Iff`, `propext`, `Nat`, `List`) with `Eq.rec` erased by `encS`
(the eraser's `direct` fixpoint, `Asm.subR`) and `Nat.rec`, `List.rec` by `recEncE`
(`Asm.snocE`): `asmFS`, the kernel run `tLP_evalS` (the program contains `Eq.rec` over
`propext h`), `vdecide_tLPS`.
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
open NaturalModel.Struct3.SubEnc (encS encS_closed substl_encS ev_encS)
open Metalean.ClassicalEnv

/-- The erasure of `E.snoc` of a subsingleton with the eraser's `direct` encoding of its
recursor; the major premise, a proof, is passed as `□` (as the eraser erases it). -/
def EpSnocSE {ζ : Sigs} {sig : Sig} (Ep : ErParams ζ) (nm : Lean.Name) (bs : List Lean.Name)
    (iid : InductiveId) (mi : Erasure.RecMinor) : ErParams (ζ.snoc sig) :=
  EpSnocC Ep (fun _ _ _ => .box) (fun _ xs _ => encS nm bs iid mi xs .box)

def iidEq : InductiveId := ⟨mutualBlockKername [`Eq], 0⟩
def bsEq : List Lean.Name := `b :: `h :: List.nil
def miEq : Erasure.RecMinor := ⟨`refl, List.nil, List.nil⟩

abbrev EpF3S : ErParams PropAxRun.ζ3 := EpSnocSE EpF2 `Eq bsEq iidEq miEq
abbrev EpF4S : ErParams PropAxRun.ζ4 := EpSnocS EpF3S Iff.sig
abbrev EpF5S : ErParams ζ5 := EpSnoc EpF4S .box
abbrev EpF6S : ErParams ζ6 :=
  EpSnocE EpF5S iidG2 (fun _ => 0) (fun c => c.val) (fun _ c => c) `Nat `t cnN fnN misN
abbrev EpF7S : ErParams ζ7 :=
  EpSnocE EpF6S iidG3 (fun c => c.val) (fun c => c.val) (fun _ c => c) `List `t cnL fnL misL

theorem hcF3S : EpF3S.Closed :=
  EpSnocC_closed hcF2 (fun _ _ _ _ _ => rfl)
    (fun _ K xs _ hxs _ => encS_closed `Eq bsEq iidEq miEq rfl (by simp [bsEq]) K xs .box hxs rfl)
theorem hcF4S : EpF4S.Closed := EpSnocS_closed hcF3S _
theorem hcF5S : EpF5S.Closed := EpSnoc_closed hcF4S rfl (fun _ _ _ _ _ _ => rfl)
theorem hcF6S : EpF6S.Closed :=
  EpSnocC_closed hcF5S (fun _ _ _ _ h => NaturalModel.Struct3.NatI.closedn_mkApps' rfl h)
    (fun _ K xs m hxs hm => recEncE_closed `Nat `t cnN fnN hfnN misN K xs m hxs hm)

theorem lenvClosedF : LenvClosed ρF.lenv := by
  intro kn cb b h
  unfold lookupConst at h
  split at h
  · rename_i heq
    have hm := List.mem_of_find?_eq_some heq
    simp [ρF, ρG3, MultiInst.lenvG3, SK.GP.lenvG2, SK.GP.lenvG, NaturalModel.Struct3.NV0.lenvB] at hm
  · cases h

/-- `RSv` at `Eq`, and the runs of `encS` against it. -/
theorem hevEq (s : Fin Eq.sig.nsorts) (xs : List LBTerm)
    (hl : xs.length = NT Eq.sig.nsorts Eq.sig.nctors) (hxs : ∀ x ∈ xs, closedn 0 x = true) (r : LBTerm)
    (h : Ev ρF (RSv Eq.sig.nctors (flT Eq.sig.nctors) (fun i => (ctorT Eq.sig i).nfields)
      (fun i => (ctorT Eq.sig i).nrecFields) (fun i => (ctorT Eq.sig i).recursiveArity)
      (fun i => (ctorT Eq.sig i).recursiveTarget) (Eq.sig.nsorts + 1) s xs) r) :
    Ev ρF (encS `Eq bsEq iidEq miEq xs .box) r := by
  have hl1 : xs.length = 1 := hl
  match xs, hl1, hxs with
  | [], h1, _ => exact absurd h1 (by simp)
  | _ :: _ :: _, h1, _ => exact absurd h1 (by simp)
  | x :: List.nil, _, hxs =>
    have hs : s = ⟨0, by decide⟩ := Fin.ext (by
      have h1 : Eq.sig.nsorts = 1 := rfl
      have := s.isLt; omega)
    subst hs
    have hx : Ev ρF x r := h
    have hxc := hxs x List.mem_cons_self
    have hrc : closedn 0 r = true :=
      NaturalModel.EraseSim2.LBEval.closed lenvClosedF rfl hx hxc
    exact ev_encS `Eq bsEq iidEq miEq rfl (by simp [bsEq]) rfl hxc hx hrc rfl (.atom rfl) rfl
      (.atom rfl) (LBEval.idem hx)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **The assembly of `F7` with the eraser's recursor encodings for `Eq`, `Nat` and `List`.** -/
theorem asmFS : Asm hm hi LF F7 (HF7 hm hi) EpF7S := by
  have a1 : Asm hm hi LF SK.IB.EB (HF1 hm hi) EpF1 := (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  have a2 : Asm hm hi LF PropAxRun.E2 (HF2 hm hi) EpF2 :=
    a1.snocG hm hi bD (by simp [LF]) hcF1 rfl decBlock rfl (decBlock_wf _) (fun _ => 0)
      (fun _ => rfl) (law1 2) (fun _ c => c) (fun _ _ => rfl)
  have a3 : Asm hm hi LF PropAxRun.E3 (HF3 hm hi) EpF3S :=
    .subR a2 Eq.block eq_subsingleton rfl (fun _ _ f => Fin.elim0 f) (Eq.wf _)
      (erExtendsP_EpSnocC _ _ _) hcF3S
      (fun _ xs _ σ hσ => by
        show substl σ (encS _ _ _ _ xs .box) = encS _ _ _ _ _ .box
        rw [substl_encS `Eq bsEq iidEq miEq rfl (by simp [bsEq]) xs .box σ hσ,
          NaturalModel.SetModel.Real.substl_closed _ _ rfl]) hevEq
  have a4 : Asm hm hi LF PropAxRun.E4 (HF4 hm hi) EpF4S :=
    a3.snocS hm hi hcF3S Iff.block iff_subsingleton rfl
      (fun _ c f => by fin_cases c; fin_cases f <;> rfl) (Iff.wf _)
  have a5 : Asm hm hi LF E5 (HF5 hm hi) EpF5S := a4.propext PropAxRun.heq4 PropAxRun.hiff4
  have a6 : Asm hm hi LF F6 (HF6 hm hi) EpF6S :=
    EmitRec.Asm.snocE hm hi bN (by simp [LF]) (fun _ _ => rfl) a5 hcF5S eN nBlock rfl (nBlock_wf _)
      (fun _ => 0) (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl)
      `Nat `t cnN fnN hfnN misN
  exact EmitRec.Asm.snocE hm hi bL (by simp [LF]) (fun _ _ => rfl) a6 hcF6S eL listBlock rfl
    (SK.LB.listBlock_wf _) (fun _ => 0) (castI_level eL listBlock (fun _ => rfl)) (law1 2)
    (fun _ c => c) (fun _ _ => rfl) `List `t cnL fnL hfnL misL

/-- **The run of the erasure with the eraser's encodings for `Eq.rec`, `Nat.rec`, `List.rec`**
(kernel): `B.t`. -/
theorem tLP_evalS : Ev ρF (erS EpF7S (pfL F7) .nil tLP) (.construct iidB 1 List.nil) := by
  rw [← erSS_eq EpF7S (pfL F7) tLP .nil tLP_frag]
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (eq_of_isCtorVal ?_)
  decide +kernel

theorem HSFS : HeadSound F7 (MR hm hi ρF) (HF7 hm hi) ν0 :=
  have h := (asmFS hm hi).inv hm hi lokF bEnvF
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **`vdecide_tLP` with the eraser's recursor encodings for `Eq`, `Nat` and `List`.** -/
theorem vdecide_tLPS :
    den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil tLP Fin.elim0 =
      den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil (mT ηB7) Fin.elim0 :=
  vdecide_asm hm hi lokF bEnvF (asmFS hm hi) AF (pfL_ok wf7) tLP_typed tLP_frag uses_tLP
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρF wf7 (HSFS hm hi) hb7
      (wL_B hm hi lokF _ _) (fun _ _ _ _ _ _ => rfl))
    tLP_evalS

/-! ## Every recursor of `tLP` with the eraser's encoding -/

/-- `Decidable.rec`'s minor premises and the field names of `Decidable`'s constructors. -/
def cnD : Fin 2 → Lean.Name := ![`isFalse, `isTrue]
def fnD : Fin 2 → List Lean.Name := ![`h :: List.nil, `h :: List.nil]
def misD : Fin 2 → Erasure.RecMinor :=
  ![⟨`isFalse, `h :: List.nil, List.nil⟩, ⟨`isTrue, `h :: List.nil, List.nil⟩]

theorem hfnD : ∀ c, (fnD c).length = (fun (_ : Fin 2) => 1) c + (fun (_ : Fin 2) => 0) c := by
  intro c; fin_cases c <;> rfl

abbrev EpF2A : ErParams PropAxRun.ζ2 :=
  EpSnocE EpF1 iidG (fun _ => 1) (fun _ => 0) (fun _ c => c) `Decidable `t cnD fnD misD
abbrev EpF3A : ErParams PropAxRun.ζ3 := EpSnocSE EpF2A `Eq bsEq iidEq miEq
abbrev EpF4A : ErParams PropAxRun.ζ4 := EpSnocS EpF3A Iff.sig
abbrev EpF5A : ErParams ζ5 := EpSnoc EpF4A .box
abbrev EpF6A : ErParams ζ6 :=
  EpSnocE EpF5A iidG2 (fun _ => 0) (fun c => c.val) (fun _ c => c) `Nat `t cnN fnN misN
abbrev EpF7A : ErParams ζ7 :=
  EpSnocE EpF6A iidG3 (fun c => c.val) (fun c => c.val) (fun _ c => c) `List `t cnL fnL misL

theorem hcF2A : EpF2A.Closed :=
  EpSnocC_closed hcF1 (fun _ _ _ _ h => NaturalModel.Struct3.NatI.closedn_mkApps' rfl h)
    (fun _ K xs m hxs hm => recEncE_closed `Decidable `t cnD fnD hfnD misD K xs m hxs hm)
theorem hcF3A : EpF3A.Closed :=
  EpSnocC_closed hcF2A (fun _ _ _ _ _ => rfl)
    (fun _ K xs _ hxs _ => encS_closed `Eq bsEq iidEq miEq rfl (by simp [bsEq]) K xs .box hxs rfl)
theorem hcF4A : EpF4A.Closed := EpSnocS_closed hcF3A _
theorem hcF5A : EpF5A.Closed := EpSnoc_closed hcF4A rfl (fun _ _ _ _ _ _ => rfl)
theorem hcF6A : EpF6A.Closed :=
  EpSnocC_closed hcF5A (fun _ _ _ _ h => NaturalModel.Struct3.NatI.closedn_mkApps' rfl h)
    (fun _ K xs m hxs hm => recEncE_closed `Nat `t cnN fnN hfnN misN K xs m hxs hm)

/-- **The assembly of `F7` with the eraser's recursor encodings for `Dec`, `Eq`, `Nat`,
`List`** (`Iff` keeps `RSv`; `tLP` does not eliminate it). -/
theorem asmFA : Asm hm hi LF F7 (HF7 hm hi) EpF7A := by
  have a1 : Asm hm hi LF SK.IB.EB (HF1 hm hi) EpF1 := (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  have a2 : Asm hm hi LF PropAxRun.E2 (HF2 hm hi) EpF2A :=
    EmitRec.Asm.snocE hm hi bD (by simp [LF]) (fun _ i => i.elim0) a1 hcF1 rfl decBlock rfl
      (decBlock_wf _) (fun _ => 0) (fun _ => rfl) (law1 2) (fun _ c => c) (fun _ _ => rfl)
      `Decidable `t cnD fnD hfnD misD
  have a3 : Asm hm hi LF PropAxRun.E3 (HF3 hm hi) EpF3A :=
    .subR a2 Eq.block eq_subsingleton rfl (fun _ _ f => Fin.elim0 f) (Eq.wf _)
      (erExtendsP_EpSnocC _ _ _) hcF3A
      (fun _ xs _ σ hσ => by
        show substl σ (encS _ _ _ _ xs .box) = encS _ _ _ _ _ .box
        rw [substl_encS `Eq bsEq iidEq miEq rfl (by simp [bsEq]) xs .box σ hσ,
          NaturalModel.SetModel.Real.substl_closed _ _ rfl]) hevEq
  have a4 : Asm hm hi LF PropAxRun.E4 (HF4 hm hi) EpF4A :=
    a3.snocS hm hi hcF3A Iff.block iff_subsingleton rfl
      (fun _ c f => by fin_cases c; fin_cases f <;> rfl) (Iff.wf _)
  have a5 : Asm hm hi LF E5 (HF5 hm hi) EpF5A := a4.propext PropAxRun.heq4 PropAxRun.hiff4
  have a6 : Asm hm hi LF F6 (HF6 hm hi) EpF6A :=
    EmitRec.Asm.snocE hm hi bN (by simp [LF]) (fun _ _ => rfl) a5 hcF5A eN nBlock rfl (nBlock_wf _)
      (fun _ => 0) (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl)
      `Nat `t cnN fnN hfnN misN
  exact EmitRec.Asm.snocE hm hi bL (by simp [LF]) (fun _ _ => rfl) a6 hcF6A eL listBlock rfl
    (SK.LB.listBlock_wf _) (fun _ => 0) (castI_level eL listBlock (fun _ => rfl)) (law1 2)
    (fun _ c => c) (fun _ _ => rfl) `List `t cnL fnL hfnL misL

/-- **The run of the erasure with the eraser's encodings for every recursor of `tLP`** (kernel). -/
theorem tLP_evalA : Ev ρF (erS EpF7A (pfL F7) .nil tLP) (.construct iidB 1 List.nil) := by
  rw [← erSS_eq EpF7A (pfL F7) tLP .nil tLP_frag]
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (eq_of_isCtorVal ?_)
  decide +kernel

theorem HSFA : HeadSound F7 (MR hm hi ρF) (HF7 hm hi) ν0 :=
  have h := (asmFA hm hi).inv hm hi lokF bEnvF
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **`vdecide_tLP` with the eraser's encodings for every recursor of `tLP`.** -/
theorem vdecide_tLPA :
    den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil tLP Fin.elim0 =
      den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil (mT ηB7) Fin.elim0 :=
  vdecide_asm hm hi lokF bEnvF (asmFA hm hi) AF (pfL_ok wf7) tLP_typed tLP_frag uses_tLP
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρF wf7 (HSFA hm hi) hb7
      (wL_B hm hi lokF _ _) (fun _ _ _ _ _ _ => rfl))
    tLP_evalA

/-- The program of `erS` for `tLP` with the eraser's recursor encodings and the parameters of `Dec`
and `List` as boxes: the term the α-check of `vdecide_alpha_par` compares, up to binder names,
with the main term the eraser emits for `tLP`'s Lean source. -/
noncomputable def tbA : LBTerm := ParBox.ap npF (erS EpF7A (pfL F7) Ctx.nil tLP)

theorem tbA_eval : Ev ρFE tbA (.construct iidB 1 List.nil) :=
  ParBox.ap_eval (np := npF) (lenv := ρF.lenv) (by rfl) tLP_evalA

/-- **`vdecide_alpha_par` at `tbA`**: every hypothesis discharged (the α-check by `rfl`). -/
theorem vdecide_tLP_parA :
    den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil tLP Fin.elim0 =
      den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil (mT ηB7) Fin.elim0 :=
  EmitAlpha.vdecide_alpha_par hm hi lokF bEnvF (asmFA hm hi) AF npF (ρE := ρFE) rfl rfl tLP_typed
    tLP_frag uses_tLP
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρF wf7 (HSFA hm hi) hb7
      (wL_B hm hi lokF _ _) (fun _ _ _ _ _ _ => rfl))
    rfl tbA_eval

end NaturalModel.Struct3.ListProp
