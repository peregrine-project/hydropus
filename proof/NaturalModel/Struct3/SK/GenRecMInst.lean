import NaturalModel.Struct3.SK.GenRecMEnv
import NaturalModel.Struct3.SK.MutB

/-!
# Blocks with several sorts through the generic theorems

* The two-sort block `M` (`MB.mBlock`: `MA | ma`, `MC | mc₀ | mc₁`) is, by definition, a block of
  `genSigM` with the flat numbering `fl s c = s + c` (`mSig_eq`, `rfl`). Its `OpenCases` and
  adequacy at both sorts are `OCM'` and `adequacy_M` (`OCMB`, `adequacy_MB`).
* A block with recursion across its two sorts, `EvT | ez | es (o : OdT)`, `OdT | os (e : EvT)`
  (`eoBlock`): `OCEO`.

Only the validity of the blocks, their levels and the flat numbering are proved here.
-/

namespace NaturalModel.Struct3.SK.GRI

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP

universe u

/-! ## The block `M` -/

/-- The flat numbering of the constructors of `M`: `ma ↦ 0`, `mc₀ ↦ 1`, `mc₁ ↦ 2`. -/
def flMB (s : Fin 2) (c : Fin (s.val + 1)) : Fin 3 := ⟨s.val + c.val, by omega⟩

abbrev mSigM : IndSig := genSigM 0 0 2 (fun s => s.val + 1) 3 flMB (fun _ => 0) (fun _ => 0)
    (fun _ => ![]) (fun _ => ![])

theorem mSig_eq : MB.mSig = mSigM := rfl

/-- The block `M`, read as a block of `genSigM` (the same term). -/
abbrev mBlockM {ζ : Sigs} : Inductive ζ mSigM := MB.mBlock

theorem mBlockM_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (mBlockM (ζ := ζ)) := MB.mBlock_wf E

def unflMB (i : Fin 3) : (s : Fin 2) × Fin (s.val + 1) :=
  if h : i.val = 0 then ⟨0, ⟨0, by omega⟩⟩ else ⟨1, ⟨i.val - 1, by omega⟩⟩

/-- **The flat numbering of `M` is the order of its minor premises.** -/
def lawMB : FlatLaw 2 (fun s => s.val + 1) 3 flMB where
  unfl := unflMB
  left i := by
    fin_cases i <;> rfl
  right s c := by
    fin_cases s <;> fin_cases c <;> rfl
  flatten x := by
    simp [List.ofFn_succ, unflMB]

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **`OpenCases` for the block `M` from the generic theorem for several sorts.** -/
theorem OCMB : OpenCases (ERM (fun {_} => mBlockM)) (HRM hm hi (fun {_} => mBlockM))
    (SR hm hi (ρG 3 (fun c => (fun _ => 0) c + (fun _ => 0) c))) (EpM iidG (fun s c => s + c))
    (canonPf (ERM (fun {_} => mBlockM))) ARM :=
  OCM' hm hi (fun {_} => mBlockM) (mBlockM_wf _) (fun _ => 0) (fun _ => rfl) lawMB
    (fun s c => s + c) (fun _ _ => rfl)

/-- **Adequacy for `M` at either sort**: the result is related by `RGtM` to a tree of the term's
value. -/
theorem adequacy_MB {s : Fin 2} {t : Expr (ζM 0 0 2 (fun s => s.val + 1) 3 flMB (fun _ => 0) (fun _ => 0)
      (fun _ => ![]) (fun _ => ![])) 0 0}
    (hty : (ERM (fun {_} => mBlockM))[.nil] ⊢ t : .ind Head.here s Fin.elim0 Fin.elim0 Fin.elim0)
    (hu : Uses (canonPf (ERM (fun {_} => mBlockM))) ARM Ctx.nil t) :
    (∃ w, Ev (ρG 3 (fun c => (fun _ => 0) c + (fun _ => 0) c))
      (erS (EpM iidG (fun s c => s + c)) (canonPf (ERM (fun {_} => mBlockM))) Ctx.nil t) w) ∧
      ∀ w, Ev (ρG 3 (fun c => (fun _ => 0) c + (fun _ => 0) c))
          (erS (EpM iidG (fun s c => s + c)) (canonPf (ERM (fun {_} => mBlockM))) Ctx.nil t) w →
        ∃ tr : Block.Tree Env.nil (MR hm hi (ρG 3 (fun c => (fun _ => 0) c + (fun _ => 0) c)))
            (HeadSem.trivial .nil (MR hm hi (ρG 3 (fun c => (fun _ => 0) c + (fun _ => 0) c))))
            mBlockM (fun i => (Fin.elim0 i : Level 0).eval ν0)
            (fun p => den (ERM (fun {_} => mBlockM))
              (MR hm hi (ρG 3 (fun c => (fun _ => 0) c + (fun _ => 0) c)))
              (HRM hm hi (fun {_} => mBlockM)) ν0 Ctx.nil (Fin.elim0 p) Fin.elim0) ⟨s, Fin.elim0⟩,
          RGtM hm hi tr w ∧
          den (ERM (fun {_} => mBlockM)) (MR hm hi (ρG 3 (fun c => (fun _ => 0) c + (fun _ => 0) c)))
              (HRM hm hi (fun {_} => mBlockM)) ν0 Ctx.nil t Fin.elim0 =
            Block.treeVal Env.nil (MR hm hi (ρG 3 (fun c => (fun _ => 0) c + (fun _ => 0) c)))
              (HeadSem.trivial .nil (MR hm hi (ρG 3 (fun c => (fun _ => 0) c + (fun _ => 0) c))))
              mBlockM _ _ (SKG hm hi (WGM hm hi (fun {_} => mBlockM))) _ tr :=
  adequacy_M hm hi (fun {_} => mBlockM) (mBlockM_wf _) (fun _ => 0) (fun _ => rfl) lawMB
    (fun s c => s + c) (fun _ _ => rfl) hty hu

/-! ## Recursion across sorts -/

/-- `EvT | ez | es (o : OdT)`, `OdT | os (e : EvT)`: flat numbers `ez ↦ 0`, `es ↦ 1`, `os ↦ 2`. -/
def flEO (s : Fin 2) (c : Fin (2 - s.val)) : Fin 3 := ⟨2 * s.val + c.val, by omega⟩

def jEO (i : Fin 3) : Nat := if i.val = 0 then 0 else 1

abbrev eoSig : IndSig := genSigM 0 0 2 (fun s => 2 - s.val) 3 flEO (fun _ => 0) jEO (fun _ _ => 0)
  (fun i _ => if i.val = 1 then 1 else 0)

/-- The block `EvT`, `OdT`. -/
@[reducible] def eoBlock {ζ : Sigs} : Inductive ζ eoSig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors _ _ :=
    { ordinary := fun f => f.elim0
      recursive := fun _ => ⟨.nil, fun i => i.elim0⟩
      targetIndices := fun i => i.elim0 }

theorem eoBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (eoBlock (ζ := ζ)) :=
  ⟨.nil, fun _ => .nil, fun _ _ => ⟨fun f => f.elim0, fun _ => ⟨.nil, fun i => i.elim0⟩,
    fun i => i.elim0⟩⟩

def unflEO (i : Fin 3) : (s : Fin 2) × Fin (2 - s.val) :=
  if h : i.val < 2 then ⟨0, ⟨i.val, by omega⟩⟩ else ⟨1, ⟨0, by omega⟩⟩

def lawEO : FlatLaw 2 (fun s => 2 - s.val) 3 flEO where
  unfl := unflEO
  left i := by
    fin_cases i <;> rfl
  right s c := by
    fin_cases s <;> fin_cases c <;> rfl
  flatten x := by
    simp [List.ofFn_succ, unflEO]

/-- **`OpenCases` for the block `EvT`, `OdT` from the generic theorem for several sorts.** -/
theorem OCEO : OpenCases (ERM (fun {_} => eoBlock)) (HRM hm hi (fun {_} => eoBlock))
    (SR hm hi (ρG 3 (fun c => (fun _ => 0) c + jEO c))) (EpM iidG (fun s c => 2 * s + c))
    (canonPf (ERM (fun {_} => eoBlock))) ARM :=
  OCM' hm hi (fun {_} => eoBlock) (eoBlock_wf _) (fun _ => 0) (fun _ => rfl) lawEO
    (fun s c => 2 * s + c) (fun _ _ => rfl)

end NaturalModel.Struct3.SK.GRI
