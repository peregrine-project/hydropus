import Asm.Nat.CmpM
import EraseProof.Test.NVAData
import EraseProof.Test.NVFData

/-!
# `Nat.casesOn` on a number above the machine range

The eraser compiles `Nat.casesOn` under `nat := .machine` to
`let n := d in case (Nat.beq n 0) of [false ↦ succ_arm (Nat.sub n 1), true ↦ zero_arm]`, registering
`Bool`. For `Nat.casesOn (motive := fun _ => Nat) (2 ^ 100 + 1) 7 (fun m => Nat.add m 2)` over
Lean's declarations of `Nat.casesOn`, `Nat.rec`, `Bool` and the operations as axioms, the eraser's
run (`hpureC`) and the evaluator's run (`hrunC`) are kernel evaluations; the program evaluates under
`LBEvalP RNat` to `enc (2 ^ 100 + 2)`, the Lean value (`caseC_value`). This is a concrete run; the
general run of `visitCases` is not proved.
-/

open Lean Erasure EraseProof

namespace AsmNat.NonVacuity

open EraseProof.Test.NVL (Nat_rec tN)
open EraseProof.Test.NVA (Nat_casesOn)
open EraseProof.Test.NVF (Boolf_ctor Boolt_ctor)

/-- An axiom without universe parameters. -/
def axI (n : Name) (t : Expr) : ConstantInfo :=
  .axiomInfo { name := n, levelParams := [], type := t, isUnsafe := false }

/-- The declarations: `DN`, `Nat.beq`, `Nat.sub`, `Nat.casesOn`, `Nat.rec` and `Bool`. -/
def DC : List ConstantInfo :=
  [axI ``Nat.beq cmpTy, axI ``Nat.sub nat2Ty, .defnInfo Nat_casesOn, .recInfo Nat_rec,
   .inductInfo Bool_ind, .ctorInfo Boolf_ctor, .ctorInfo Boolt_ctor] ++ DN

/-- The view over `DC`. -/
def viewC : EnvView where
  find? := findConst DC
  isExtern _ := false
  inlineAttr? _ := none
  implementedBy? _ := none

/-- `Nat.casesOn (motive := fun _ => Nat) (2 ^ 100 + 1) 7 (fun m => Nat.add m 2)`. -/
def caseE : Expr :=
  mkAppN (.const ``Nat.casesOn (List.cons (.succ .zero) List.nil))
    #[.lam `x tN tN .default, n1.toExpr, .lit (.natVal 7),
      .lam `m tN (Expr.app (Expr.app (.const ``Nat.add List.nil) (.bvar 0)) (.lit (.natVal 2))) .default]

/-- The λ□ body of `Bool` that `register_inductive` emits. -/
def bodyBool : OneInductiveBody :=
  { name := "Bool", propositional := false, ctors := ([⟨"Bool.false", 0⟩, ⟨"Bool.true", 0⟩]),
    projs := List.nil }

/-- The λ□ environment emitted. -/
def LC : GlobalDeclarations :=
  [(kN "beq", .constantDecl ⟨none⟩), (kN "sub", .constantDecl ⟨none⟩),
    (boolInd.mutualBlockName, .inductiveDecl ⟨.finite, 0, ([bodyBool])⟩),
    (kN "pow", .constantDecl ⟨none⟩), (kN "add", .constantDecl ⟨none⟩)]

/-- The λ□ term emitted. -/
def TC : LBTerm :=
  .letIn (.named "n") n1.toLB
    (.case (boolInd, 0) (binT "beq" (.bvar 0) (primN 0))
      ([(List.nil, .app (.lambda (.named "m") (binT "add" (.bvar 0) (primN 2)))
          (binT "sub" (.bvar 0) (primN 1))),
        (List.nil, primN 7)]))

/-- The eraser's run (kernel evaluation). -/
theorem hpureC : erasePure viewC cfgM DC caseE = .ok (.untyped LC (some TC), List.nil) := by krfl

/-- The evaluator's run (kernel evaluation). -/
theorem hrunC : evalD RNat 20 LC TC = some (enc (2 ^ 100 + 2)) := by krfl

/-- The Lean value of the program. -/
theorem caseC_lean : (Nat.casesOn (motive := fun _ => Nat) (2 ^ 100 + 1) 7 (fun m => Nat.add m 2) : Nat) =
    2 ^ 100 + 2 := rfl

/-- **`Nat.casesOn` above the machine range**: the erased program evaluates under `LBEvalP RNat`
to `enc` of the Lean value, and every `LBEvalD RNat` result is that one. -/
theorem caseC_value :
    erasePure viewC cfgM DC caseE = .ok (.untyped LC (some TC), List.nil) ∧
    LcnfProof.Sim.LBEvalP RNat defaultFlags LC TC
      (enc (Nat.casesOn (motive := fun _ => Nat) (2 ^ 100 + 1) 7 (fun m => Nat.add m 2))) ∧
    ∀ w, LBEvalD RNat defaultFlags LC TC w → w = enc (2 ^ 100 + 2) :=
  ⟨hpureC, caseC_lean ▸ (evalD_sound hrunC).toP,
    fun _ hw => LBEvalD.deterministic hw (evalD_sound hrunC)⟩

end AsmNat.NonVacuity
