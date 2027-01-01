import NaturalModel.Struct3.MultiBlock
import NaturalModel.Struct3.SK.GenRecX2Inst


set_option autoImplicit false

/-!
# Instance of `Asm`: `B`, `Nat`, `List`, `Eq`, `Iff`, `Dec`, `propext`

One environment with `B`, the generic blocks `Nat`, `List` and `Dec` (the block
`Dec (p : Prop) : Type | isFalse (h : p → ∀ q : Prop, q) | isTrue (h : p)`), the propositional
blocks `Eq` and `Iff`, and `propext`, in one model: the relation family `WL L7` of the list
`L7 = [Nat, List, Dec]`, over the λ□ environment `ρ7` that declares `G3` (`Dec`), `G2` (`List`),
`G` (`Nat`) and the block `B` of the `NV0` test.

* `asm7`: the assembly, with the canonical erasures `EpSnocB`, `EpSnocG`, `EpSnocS`, `EpSnoc`;
* `openCasesX_E7`: `OpenCasesX` of the environment.
-/

namespace NaturalModel.Struct3.MultiInst

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.GRI (fl1 law1)
open NaturalModel.Struct3.PropAx
open NaturalModel.Struct3.PropAxRun (decSig decBlock decBlock_wf decSig_ne eq_subsingleton
  iff_subsingleton)
open NaturalModel.Struct3.Multi
open EraseProof.Test.NVL (nSig nBlock nBlock_wf)
open NaturalModel.Struct3.SK.LB (listBlock_wf)
open CaseTrees.Rec (listSig listBlock)

universe u

/-! ## A λ□ environment with three generic inductives -/

def iidG3 : InductiveId := ⟨mutualBlockKername [`G3], 0⟩

/-- `G3` (arities `k₃`), then `G2`, `G` and the block `B`. -/
def lenvG3 (N₁ : Nat) (k₁ : Fin N₁ → Nat) (N₂ : Nat) (k₂ : Fin N₂ → Nat) (N₃ : Nat)
    (k₃ : Fin N₃ → Nat) : GlobalDeclarations :=
  (mutualBlockKername [`G3], .inductiveDecl ⟨.finite, 0, [bodyG N₃ k₃]⟩) :: lenvG2 N₁ k₁ N₂ k₂

def ρG3 (N₁ : Nat) (k₁ : Fin N₁ → Nat) (N₂ : Nat) (k₂ : Fin N₂ → Nat) (N₃ : Nat)
    (k₃ : Fin N₃ → Nat) : RParams :=
  ⟨defaultFlags, lenvG3 N₁ k₁ N₂ k₂ N₃ k₃, fun _ _ => .box, fun _ _ => .box⟩

/-- The λ□ environment of the instance: `Nat` (arities `0`, `1`), `List` (`0`, `2`), `Dec`
(`1`, `1`). -/
abbrev ρ7 : RParams :=
  ρG3 2 (fun c => (fun _ => 0) c + c.val) 2 (fun c => c.val + c.val) 2
    (fun c => (fun _ => 1) c + (fun _ => 0) c)

theorem gN : GEnvC ρ7 iidG 2 (fun c => (fun _ => 0) c + c.val) := ⟨.of_bodyG rfl rfl⟩
theorem gL : GEnvC ρ7 iidG2 2 (fun c => c.val + c.val) := ⟨.of_bodyG rfl rfl⟩
theorem gD : GEnvC ρ7 iidG3 2 (fun c => (fun _ => 1) c + (fun _ => 0) c) := ⟨.of_bodyG rfl rfl⟩
theorem bEnv7 : BEnv ρ7 := ⟨rfl, rfl, rfl⟩

/-! ## The environment -/

abbrev ζ1 : Sigs := Sigs.nil.snoc (.inductive bSig)
abbrev ζ2 : Sigs := ζ1.snoc (.inductive nSig)
abbrev ζ3 : Sigs := ζ2.snoc (.inductive listSig)
abbrev ζ4 : Sigs := ζ3.snoc (.inductive Eq.sig)
abbrev ζ5 : Sigs := ζ4.snoc (.inductive Iff.sig)
abbrev ζ6 : Sigs := ζ5.snoc (.inductive decSig)
abbrev ζ7 : Sigs := ζ6.snoc (.const .axiom 0)

def E1 : Env ζ1 := Env.nil.snoc (.inductive bBlock)
def E2 : Env ζ2 := E1.snoc (.inductive nBlock)
def E3 : Env ζ3 := E2.snoc (.inductive listBlock)
def E4 : Env ζ4 := E3.snoc (.inductive Eq.block)
def E5 : Env ζ5 := E4.snoc (.inductive Iff.block)
def E6 : Env ζ6 := E5.snoc (.inductive decBlock)

abbrev ηeq6 : Head ζ6 (.inductive Eq.sig) := .there (.there .here)
abbrev ηiff6 : Head ζ6 (.inductive Iff.sig) := .there .here

/-- `B`, `Nat`, `List`, `Eq`, `Iff`, `Dec`, `propext`. -/
def E7 : Env ζ7 := E6.snoc (.axiom (propextType ηeq6 ηiff6))

theorem heq6 : (E6.get ηeq6).block = Eq.block := by simp! [E6, E5, E4, Env.get, Entry.block]
theorem hiff6 : (E6.get ηiff6).block = Iff.block := by simp! [E6, E5, Env.get, Entry.block]

/-! ## The list of generic blocks -/

/-- `Nat` after `B`. -/
def bN : GBlk ρ7 where
  ζ := ζ1
  nl := 0
  np := 0
  ns := 1
  Ns _ := 2
  ni _ := 0
  N := 2
  fl := fl1 2
  k _ := 0
  j c := c.val
  ar _ _ := 0
  tg _ _ := 0
  iid := iidG
  genv := gN
  I := castI eN nBlock

/-- `List` after `B`, `Nat`. -/
def bL : GBlk ρ7 where
  ζ := ζ2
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
  iid := iidG2
  genv := gL
  I := castI eL listBlock

/-- `Dec` after `B`, `Nat`, `List`, `Eq`, `Iff`. -/
def bD : GBlk ρ7 where
  ζ := ζ5
  nl := 0
  np := 1
  ns := 1
  Ns _ := 2
  ni _ := 0
  N := 2
  fl := fl1 2
  k _ := 1
  j _ := 0
  ar _ f := f.elim0
  tg _ f := f.elim0
  iid := iidG3
  genv := gD
  I := decBlock

def L7 : List (GBlk ρ7) := [bN, bL, bD]

/-- The number of entries of a signature list. -/
def slen : Sigs → Nat
  | .nil => 0
  | .snoc ζ _ => slen ζ + 1

theorem lok7 : LOK L7 where
  pw := by
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_singleton _ _⟩⟩
    all_goals
      intro a ha h
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> (have := congrArg slen h; simp [slen, bN, bL, bD] at this)
  neB := by
    simp only [L7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl)
    exacts [nSigX_ne_bSig, listSigX_ne, decSig_ne]

/-! ## The model and the erasure -/

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev Ind7 := IndL hm hi L7

noncomputable abbrev H1 : HeadSem ζ1 (MR hm hi ρ7) :=
  (HeadSem.trivial .nil _).snoc ((Ind7 hm hi).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev H2 : HeadSem ζ2 (MR hm hi ρ7) :=
  (H1 hm hi).snoc ((Ind7 hm hi).sem E1 (H1 hm hi) nBlock)
noncomputable abbrev H3 : HeadSem ζ3 (MR hm hi ρ7) :=
  (H2 hm hi).snoc ((Ind7 hm hi).sem E2 (H2 hm hi) listBlock)
noncomputable abbrev H4 : HeadSem ζ4 (MR hm hi ρ7) :=
  (H3 hm hi).snoc ((Ind7 hm hi).sem E3 (H3 hm hi) Eq.block)
noncomputable abbrev H5 : HeadSem ζ5 (MR hm hi ρ7) :=
  (H4 hm hi).snoc ((Ind7 hm hi).sem E4 (H4 hm hi) Iff.block)
noncomputable abbrev H6 : HeadSem ζ6 (MR hm hi ρ7) :=
  (H5 hm hi).snoc ((Ind7 hm hi).sem E5 (H5 hm hi) decBlock)
noncomputable abbrev H7 : HeadSem ζ7 (MR hm hi ρ7) :=
  (H6 hm hi).snoc (sig := .const .axiom 0) fun _ => none

/-- The erasure of the empty environment. -/
def Ep0 : ErParams Sigs.nil where
  cst η := nomatch η
  ctor η := nomatch η
  recr η := nomatch η

abbrev Ep1 : ErParams ζ1 := EpSnocB Ep0
abbrev Ep2 : ErParams ζ2 := EpSnocG Ep1 iidG 2 (fun _ => 0) (fun c => c.val) (fun _ _ => 0) (fun _ c => c)
abbrev Ep3 : ErParams ζ3 := EpSnocG Ep2 iidG2 2 (fun c => c.val) (fun c => c.val) (fun _ _ => 0) (fun _ c => c)
abbrev Ep4 : ErParams ζ4 := EpSnocS Ep3 Eq.sig
abbrev Ep5 : ErParams ζ5 := EpSnocS Ep4 Iff.sig
abbrev Ep6 : ErParams ζ6 := EpSnocG Ep5 iidG3 2 (fun _ => 1) (fun _ => 0) (fun _ f => f.elim0) (fun _ c => c)
abbrev Ep7 : ErParams ζ7 := EpSnoc Ep6 .box

theorem hc0 : Ep0.Closed := closed_nil Ep0
theorem hc1 : Ep1.Closed := EpSnocB_closed hc0
theorem hc2 : Ep2.Closed := EpSnocG_closed hc1 _ _ _ _ _ _
theorem hc3 : Ep3.Closed := EpSnocG_closed hc2 _ _ _ _ _ _
theorem hc4 : Ep4.Closed := EpSnocS_closed hc3 _
theorem hc5 : Ep5.Closed := EpSnocS_closed hc4 _
theorem hc6 : Ep6.Closed := EpSnocG_closed hc5 _ _ _ _ _ _

/-- **The assembly of `E7`.** -/
theorem asm7 : Asm hm hi L7 E7 (H7 hm hi) Ep7 := by
  have a1 : Asm hm hi L7 E1 (H1 hm hi) Ep1 := (Asm.nil Ep0).snocB hm hi hc0
  have a2 : Asm hm hi L7 E2 (H2 hm hi) Ep2 :=
    a1.snocG hm hi bN (by simp [L7]) hc1 eN nBlock rfl (nBlock_wf _) (fun _ => 0)
      (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl)
  have a3 : Asm hm hi L7 E3 (H3 hm hi) Ep3 :=
    a2.snocG hm hi bL (by simp [L7]) hc2 eL listBlock rfl (listBlock_wf _) (fun _ => 0)
      (castI_level eL listBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl)
  have a4 : Asm hm hi L7 E4 (H4 hm hi) Ep4 :=
    a3.snocS hm hi hc3 Eq.block eq_subsingleton rfl (fun _ _ f => Fin.elim0 f) (Eq.wf _)
  have a5 : Asm hm hi L7 E5 (H5 hm hi) Ep5 :=
    a4.snocS hm hi hc4 Iff.block iff_subsingleton rfl
      (fun _ c f => by fin_cases c; fin_cases f <;> rfl) (Iff.wf _)
  have a6 : Asm hm hi L7 E6 (H6 hm hi) Ep6 :=
    a5.snocG hm hi bD (by simp [L7]) hc5 rfl decBlock rfl (decBlock_wf _) (fun _ => 0)
      (fun _ => rfl) (law1 2) (fun _ c => c) (fun _ _ => rfl)
  exact a6.propext heq6 hiff6

/-- **`OpenCasesX` of `B`, `Nat`, `List`, `Eq`, `Iff`, `Dec`, `propext` in one model.** -/
theorem openCasesX_E7 (A : Allow ζ7) :
    OpenCasesX E7 (H7 hm hi) (SR hm hi ρ7) Ep7 (canonPf E7) A :=
  openCasesX_asm hm hi lok7 bEnv7 (asm7 hm hi) A

/-! ## A proposition that is no subsingleton -/

open NaturalModel.Struct3.SK.GRI (orSig orBlock orBlock_wf)

/-- `E7`, then `OrP (a b : Prop) : Prop | inl (h : a) | inr (h : b)`. -/
def E8 : Env (ζ7.snoc (.inductive orSig)) := E7.snoc (.inductive orBlock)

abbrev Ep8 : ErParams (ζ7.snoc (.inductive orSig)) := EpSnocC Ep7 (fun _ _ _ => .box) (fun _ _ _ => .box)

theorem orBlock7_not_subsingleton : ¬ (orBlock (ζ := ζ7)).Subsingleton := fun h => by
  have := h.unique 0 ⟨0, by decide⟩ ⟨1, by decide⟩
  simp at this

/-- **`Asm.prop`**: `OrP` after `E7`. -/
theorem asm8 : Asm hm hi L7 E8 ((H7 hm hi).snoc ((IndL hm hi L7).sem E7 (H7 hm hi) orBlock)) Ep8 :=
  (asm7 hm hi).prop orBlock (fun _ => rfl) orBlock7_not_subsingleton (orBlock_wf _)
    (erExtendsP_EpSnocC _ _ _)
    (EpSnocC_closed (EpSnoc_closed hc6 rfl (fun _ _ _ _ _ _ => rfl)) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ => rfl))

end NaturalModel.Struct3.MultiInst
