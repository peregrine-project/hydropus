import Hydropus.Univ.PartialAsmTower
import Hydropus.Univ.PartialRealize

/-!
# The realizers of the assembly tower over finitely many universes

The relations of the codes (`asmTowerStruct`), the small types and the quotients of the tower of `PartialAsmTower.lean`. A universe without a
code has no element, so the law on the realizers of a universe holds at every level.
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Metalean

partial_source NaturalModel.Struct3.AsmStruct skip relO_tyVal propext_realized obstruction_identification_fails asmTowerStruct with
  "open Metalean Metalean.StructSemantics EraseProof\n" =>
    "open Metalean Metalean.StructSemantics EraseProof\nopen _root_.Metalean.StructSemantics (PiData)\n"
  "open AsmTower Tower\n" => "open AsmTower _root_.NaturalModel.Struct3.AsmTower Tower _root_.Metalean.StructSemantics.Tower\n"
  "(hm : StrictMono κ)" => "(hm : Monotone κ)"

partial_source NaturalModel.Struct3.AsmInst skip asmSmall rel_code asmSmallF rel_codeF asmQuot rel_quot rel_quotM asmBlockRules asmInd
    asmInd_classical asmBlockRulesF asmIndF asmIndF_classical asm_models_of_extension asm_models_classical asm_models_of_classical_extension with
  "open Metalean Metalean.StructSemantics Cardinal Set\n" =>
    "open Metalean Metalean.StructSemantics Cardinal Set\nopen _root_.Metalean.StructSemantics (small_code iwBound)\n"
  "\nopen Tower\n" => "\nopen Tower _root_.Metalean.StructSemantics.Tower _root_.NaturalModel.Struct3.AsmTower\n"
  "open AsmTower Tower\n" => "open AsmTower _root_.NaturalModel.Struct3.AsmTower Tower _root_.Metalean.StructSemantics.Tower\n"
  "(hm : StrictMono κ)" => "(hm : Monotone κ)"

namespace Pm.NaturalModel.Struct3

open Pm.Metalean.StructSemantics Cardinal Pm.NaturalModel.Struct3.AsmTower
open _root_.NaturalModel.Struct3 (RealizerAlg)

variable {Λ : Type} {κ : ℕ → Cardinal.{u}} (hm : Monotone κ) (hi : ∀ n, (κ n).IsInaccessible) (hΛ : Cardinal.lift.{u} #Λ < κ 0)
  (P : RealizerAlg.{u} Λ)

/-- **The assembly tower with its relations.** -/
noncomputable def asmTowerStruct : AsmStruct (asmTower κ hm hi hΛ P) P :=
  ⟨AsmTower.Rel hm hi hΛ, fun _ _ _ => trivial, fun _ x v => rel_mk hm hi hΛ _ _ _ x v, fun {ℓ ℓ'} A B hl f v =>
    rel_piAt hm hi hΛ P ⟨ℓ, ℓ', A, B⟩ _ rfl (_root_.Metalean.StructSemantics.ModelCore.imax_ne_zero hl) f v⟩

/-- **Quotient codes of the assembly tower.** -/
noncomputable def asmQuot : QuotModel (asmTower κ hm hi hΛ P) :=
  ⟨fun {ℓ} A r => quotCodeA hm hi hΛ ℓ A r, fun {ℓ} A r => quotCodeAE hm hi hΛ ℓ A r, fun {ℓ} A r => quotCodeAM hm hi hΛ ℓ A r,
    fun {ℓ} A r => quotCodeAME hm hi hΛ ℓ A r⟩

/-- A class is realised by the realizers of its representatives, at every level. -/
theorem rel_quotM {ℓ : ℕ} (A : (asmTower κ hm hi hΛ P).U ℓ) (r : (asmTower κ hm hi hΛ P).El A → (asmTower κ hm hi hΛ P).El A → Prop)
    (x : (asmTower κ hm hi hΛ P).El ((asmQuot hm hi hΛ P).quotM A r)) (v : Λ) :
    (asmTowerStruct hm hi hΛ P).Rel ((asmQuot hm hi hΛ P).quotM A r) x v ↔
      ∃ y, (asmQuot hm hi hΛ P).quotEquivM A r x = Quot.mk r y ∧ (asmTowerStruct hm hi hΛ P).Rel A y v := by
  cases ℓ with
  | zero => exact rel_mk hm hi hΛ _ _ _ x v
  | succ n => exact rel_mk hm hi hΛ _ _ _ x v

end Pm.NaturalModel.Struct3
