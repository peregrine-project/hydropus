import Asm.Nat.MachineSpec

/-!
# Three programs through the eraser and the main theorem

Declarations: `Nat` with its constructors and recursor, `Bool`, and the operations
`Nat.add`, `Nat.mul`, `Nat.pow`, `Nat.gcd`, `Nat.beq`, `Nat.sub`, `Nat.shiftLeft` as axioms of their
types (`D5`; Lean's own operations are `@[extern]` definitions, which the eraser emits as axioms
under `extern := .preferAxiom` in the same way, `OpEmit`). The programs, as expressions of the
fragment `KExp`:

* `p1 = Nat.add (Nat.pow 2 100) 1`, value `2 ^ 100 + 1 = 1267650600228229401496703205377`;
* `p2 = Nat.gcd 123456789012345678901234567890 987654321098765432109876543210`, two 30-digit
  literals above `machineMaxLiteral`, value `9000000000900000000090`;
* `p3 = Nat.rec (motive := fun _ => Nat) 1 (fun n ih => Nat.mul (Nat.succ n) ih) 25`, the factorial
  by `Nat.rec`, value `25! = 15511210043330985984000000 > 2 ^ 64`.

For each program (index `i` = 1, 2, 3), by kernel evaluation (`krfl`): the `.machine` fragment test accepts it (`hfragᵢ`), the
pure eraser over the closure emits `toLB` with the environment `Lᵢ` (`hrunᵢ`), and `evalD RNat`
computes `enc` of the value (`hevalᵢ`); the open step `MachineHyp` holds (`hypᵢ`), and the main
theorem `erase_realizes_machine` gives the source value, the λ□ value and the realisation
(`instᵢ`). So no hypothesis of the main theorem is unsatisfiable.
-/

open Lean Erasure EraseProof LcnfProof.Sim
open NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem
open NaturalModel.SetModel.Real (RParams)
open AsmNat.NonVacuity

namespace AsmNat.Machine.Inst

/-- The declarations. -/
def D5 : List ConstantInfo := [axI ``Nat.shiftLeft nat2Ty] ++ DC

/-- The view over `D5`. -/
def view5 : EnvView where
  find? := findConst D5
  isExtern _ := false
  inlineAttr? _ := none
  implementedBy? _ := none

def p1 : KExp := .op .add (.op .pow (.lit 2) (.lit 100)) (.lit 1)
def p2 : KExp :=
  .op .gcd (.lit 123456789012345678901234567890) (.lit 987654321098765432109876543210)
def p3 : KExp := .recN (.lit 1) (.op .mul (.succ (.var 1)) (.var 0)) (.lit 25)

/-- The closure the fragment test computes. -/
def Dm (p : KExp) : List ConstantInfo :=
  match collectDepsMachine view5 cfgM p.toExpr with
  | .ok d => d
  | .error _ => List.nil

/-! ## `2 ^ 100 + 1` -/

theorem hfrag1 : collectDepsMachine view5 cfgM p1.toExpr = .ok (Dm p1) := by krfl

def L1 : GlobalDeclarations := [(kN "pow", .constantDecl ⟨none⟩), (kN "add", .constantDecl ⟨none⟩)]

theorem hrun1 : erasePure view5 cfgM (Dm p1) p1.toExpr =
    .ok (.untyped L1 (some p1.toLB), List.nil) := by krfl

theorem heval1 : evalD RNat 20 L1 p1.toLB = some (enc (2 ^ 100 + 1)) := by krfl

theorem hyp1 : MachineHyp view5 cfgM (Dm p1) p1 :=
  ⟨⟨L1, List.nil, hrun1, ⟨rfl, ⟨rfl, .inl (by decide), .inl (by decide)⟩, .inl (by decide)⟩⟩⟩

theorem den1 : p1.den List.nil = 2 ^ 100 + 1 := rfl

theorem inst1 :
    SrcNatM List.nil p1.toExpr (2 ^ 100 + 1) ∧
    ∃ lenv inl tb, erasePure view5 cfgM (Dm p1) p1.toExpr = .ok (.untyped lenv (some tb), inl) ∧
      LBEvalP RNat defaultFlags lenv tb (enc (2 ^ 100 + 1)) ∧
      (∀ w, LBEvalD RNat defaultFlags lenv tb w → w = enc (2 ^ 100 + 1)) ∧
      CompR.{0} (ρOf lenv) RNat anat (natEl (2 ^ 100 + 1)) tb ∧
      CompFR.{0} (ρOf lenv) RNat natZ (nm (2 ^ 100 + 1)) tb := by
  rw [← den1]
  exact erase_realizes_machine ⟨⟨trivial, trivial⟩, trivial⟩ hfrag1 hyp1

/-! ## `Nat.gcd` of two 30-digit numbers -/

theorem hfrag2 : collectDepsMachine view5 cfgM p2.toExpr = .ok (Dm p2) := by krfl

def L2 : GlobalDeclarations :=
  [(kN "shiftLeft", .constantDecl ⟨none⟩), (kN "add", .constantDecl ⟨none⟩),
    (kN "gcd", .constantDecl ⟨none⟩)]

theorem hrun2 : erasePure view5 cfgM (Dm p2) p2.toExpr =
    .ok (.untyped L2 (some p2.toLB), List.nil) := by krfl

theorem heval2 : evalD RNat 20 L2 p2.toLB = some (enc 9000000000900000000090) := by krfl

theorem hyp2 : MachineHyp view5 cfgM (Dm p2) p2 :=
  ⟨⟨L2, List.nil, hrun2, ⟨rfl, .inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩⟩⟩

theorem den2 : p2.den List.nil = 9000000000900000000090 := by decide

theorem inst2 :
    SrcNatM List.nil p2.toExpr 9000000000900000000090 ∧
    ∃ lenv inl tb, erasePure view5 cfgM (Dm p2) p2.toExpr = .ok (.untyped lenv (some tb), inl) ∧
      LBEvalP RNat defaultFlags lenv tb (enc 9000000000900000000090) ∧
      (∀ w, LBEvalD RNat defaultFlags lenv tb w → w = enc 9000000000900000000090) ∧
      CompR.{0} (ρOf lenv) RNat anat (natEl 9000000000900000000090) tb ∧
      CompFR.{0} (ρOf lenv) RNat natZ (nm 9000000000900000000090) tb := by
  rw [← den2]
  exact erase_realizes_machine ⟨trivial, trivial⟩ hfrag2 hyp2

/-! ## The factorial of 25 by `Nat.rec` -/

theorem hfrag3 : collectDepsMachine view5 cfgM p3.toExpr = .ok (Dm p3) := by krfl

def L3 : GlobalDeclarations :=
  [(kN "add", .constantDecl ⟨none⟩), (NB, .inductiveDecl ⟨.finite, 0, ([bodyNat])⟩),
    (kN "mul", .constantDecl ⟨none⟩), (kN "rec", .constantDecl ⟨some recT⟩),
    (boolInd.mutualBlockName, .inductiveDecl ⟨.finite, 0, ([bodyBoolR])⟩),
    (kN "sub", .constantDecl ⟨none⟩), (kN "beq", .constantDecl ⟨none⟩)]

theorem hrun3 : erasePure view5 cfgM (Dm p3) p3.toExpr =
    .ok (.untyped L3 (some p3.toLB), List.nil) := by krfl

theorem heval3 : evalD RNat 200 L3 p3.toLB = some (enc 15511210043330985984000000) := by krfl

theorem caseEnv3 : CaseEnv (ρOf L3) where
  block := rfl
  guarded := rfl
  sub := rfl
  beq := rfl
  bool b := by cases b <;> exact ⟨_, rfl, rfl⟩

theorem hyp3 : MachineHyp view5 cfgM (Dm p3) p3 :=
  ⟨⟨L3, List.nil, hrun3, ⟨caseEnv3, rfl, .inl (by decide), ⟨rfl, ⟨rfl, trivial⟩, trivial⟩,
    .inl (by decide)⟩⟩⟩

theorem den3 : p3.den List.nil = 15511210043330985984000000 := by decide

theorem fact25 : (Nat.rec (motive := fun _ => Nat) 1 (fun n ih => (n + 1) * ih) 25 : Nat) =
    15511210043330985984000000 ∧ 2 ^ 64 < 15511210043330985984000000 := by decide

theorem inst3 :
    SrcNatM List.nil p3.toExpr 15511210043330985984000000 ∧
    ∃ lenv inl tb, erasePure view5 cfgM (Dm p3) p3.toExpr = .ok (.untyped lenv (some tb), inl) ∧
      LBEvalP RNat defaultFlags lenv tb (enc 15511210043330985984000000) ∧
      (∀ w, LBEvalD RNat defaultFlags lenv tb w → w = enc 15511210043330985984000000) ∧
      CompR.{0} (ρOf lenv) RNat anat (natEl 15511210043330985984000000) tb ∧
      CompFR.{0} (ρOf lenv) RNat natZ (nm 15511210043330985984000000) tb := by
  rw [← den3]
  exact erase_realizes_machine ⟨trivial, ⟨by simp [KExp.Sc], by simp [KExp.Sc]⟩, trivial⟩ hfrag3 hyp3

end AsmNat.Machine.Inst
