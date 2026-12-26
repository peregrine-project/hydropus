import Asm.Nat.NatEnvZ
import Asm.Nat.BlockInst
import NaturalModel.LitSmall.Facts

/-!
# The Metalean-level `Nat` block: an instance with every hypothesis discharged

`ρND` is `BlockInst.lean`'s environment `Lnat` (the axioms `Nat.add`, `Nat.sub`, `Nat.beq`,
`Bool`, and `Nat.rec` linked to `recT`) with `Decidable` declared as the eraser declares it.
It satisfies `NatEnv`, `BoolDecEnv` and the linking of `Nat.rec` to `recT`, so `natEnv_realises` holds with no
hypothesis left: every closed typed term of `EN` is realised by its erasure in `asmZR ρND RNat`.
At the unary numerals of Metalean's `Nat` (`natLitM`, typed in every environment by
`natLitM_typed'`), the erasure (a chain of `Nat.add · 1` from `primN 0`) realises `numeral k`
(`numeral_realises`).
-/

namespace AsmNat.Inst

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem NaturalModel.Asm
open NaturalModel.SetModel.Real
open LcnfProof.Sim (Realizer)

attribute [local instance 2000] Classical.allZFSetDefinable

/-- `Decidable` as the eraser registers it in Lean v4.36: one parameter, the constructor
`Decidable.intro` with two fields, and their projections. -/
def bodyDec : OneInductiveBody :=
  { name := "Decidable", propositional := false, ctors := [⟨"Decidable.intro", 2⟩],
    projs := [⟨"0"⟩, ⟨"1"⟩] }

/-- `Lnat` with `Decidable`. -/
def LnatD : GlobalDeclarations :=
  Lnat ++ [(decInd.mutualBlockName, .inductiveDecl ⟨.finite, 1, [bodyDec]⟩)]

/-- The parameters: `defaultFlags` over `LnatD`. -/
def ρND : RParams := ⟨defaultFlags, LnatD, fun _ _ => .box, fun _ _ => .box⟩

theorem natEnv_ND : NatEnv ρND where
  block := rfl
  guarded := rfl
  add := rfl
  sub := rfl
  beq := rfl
  bool b := by cases b <;> exact ⟨_, rfl, rfl⟩

theorem recLinked_ND : RecLinked ρND := rfl

theorem boolDec_ND : BoolDecEnv ρND.lenv where
  bool b := by cases b <;> rfl
  dec := ⟨_, _, _, rfl, rfl, rfl⟩

/-- **Every closed typed term of `EN` is realised by its erasure** in `asmZR ρND RNat`. -/
theorem natEnv_realises_ND {t A : Expr ζN 0 0} (h : EN[.nil] ⊢ t : A) :
    CompFR ρND RNat (adenR ρND RNat εN.{u} ![] A) (adenR ρND RNat εN ![] t) (er EpN t) :=
  natEnv_realises natEnv_ND boolDec_ND recLinked_ND h

theorem aden_natLitM {n : Nat} (γ : Fin n → ZFSet.{u}) :
    ∀ k, adenR ρND RNat εN γ (natLitM hN k : Expr ζN 0 n) = nm k
  | 0 => by
    simp only [natLitM, adenR, zden]
    exact (natEps_atoms hN enc).zero _ _ _ _ _
  | k + 1 => by
    simp only [natLitM, adenR, zden]
    refine ((natEps_atoms hN enc).succ _ _ _ _ _).trans ?_
    show succZ (adenR ρND RNat εN γ (natLitM hN k)) = _
    rw [aden_natLitM γ k, succZ, natOf_numeral]

/-- **The numerals**: the erasure of Metalean's unary numeral `k` realises `numeral k` at `Nat`. -/
theorem numeral_realises (k : Nat) :
    CompFR ρND RNat natZ.{u} (nm k) (er EpN (natLitM hN k : Expr ζN 0 0)) := by
  have h := natEnv_realises_ND.{u} (NaturalModel.LitSmall.natLitM_typed' (E := EN) (lps := []) hN k)
  rwa [adenR_ind_N, aden_natLitM] at h

end AsmNat.Inst
