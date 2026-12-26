import Asm.Nat.Fuel
import Asm.Nat.Realise
import EraseProof.Test.NVLRun
import EraseProof.Test.Run

/-!
# Non-vacuity over large numbers

Two closed Lean programs over `Nat`, erased under `nat := .machine` (`extern := .preferAxiom`, the
default) by the pure path of `#erase` (`erasePure`, kernel runs `hpure1`, `hpure2`), evaluated by
`evalD RNat` in the kernel (`hrun1`, `hrun2`), hence by `LBEvalD RNat` (`evalD_sound`) and by
`LBEvalP RNat`; their results realise the Lean values:

* `Nat.add (Nat.pow 2 100) 1 = 1267650600228229401496703205377`, whose encoding is the limb spine
  `[1, 2 ^ 37]` (`enc1`);
* `Nat.gcd (Nat.mul (Nat.pow 2 100) 3) (Nat.mul (Nat.pow 2 90) 9)`, the gcd of two 31-digit
  numbers, `= 2 ^ 90 * 3 = 3713820117856140824697372672`.

The declarations are the kernel's `Nat` (`EraseProof.Test.NVL`) with the operations as `@[extern]` axioms
in the view (the eraser emits an `@[extern]` declaration as a λ□ axiom under `.preferAxiom` whether
or not it has a value). The literals are below `machineMaxLiteral`: the large numbers arise by
computation. `collectDeps` reports a Nat literal under `.machine` as outside the pure fragment, so
`#erase` routes these programs to its `Meta` path, which runs the same traversal (`visitExpr`) with
the `Meta` backend; the runs here are of the pure backend.
-/

open Lean Erasure EraseProof LcnfProof.Sim
open EraseProof.Test.NVL (tN Succ_ctor Zero_ctor Nat_ind)

namespace AsmNat.NonVacuity

/-- `Nat → Nat → Nat`. -/
def nn : Expr := .forallE `a tN (.forallE `b tN tN .default) .default

/-- An operation as an axiom of type `Nat → Nat → Nat`. -/
def ax (n : Name) : ConstantInfo :=
  .axiomInfo { name := n, levelParams := [], type := nn, isUnsafe := false }

/-- The declarations: NV-L's `Nat` and four operations. -/
def DN : List ConstantInfo :=
  [ax ``Nat.add, ax ``Nat.mul, ax ``Nat.pow, ax ``Nat.gcd, .ctorInfo Succ_ctor, .ctorInfo Zero_ctor,
    .inductInfo Nat_ind]

/-- The view: the operations are `@[extern]`. -/
def viewN : EnvView where
  find? := findConst DN
  isExtern n := n == ``Nat.add || n == ``Nat.mul || n == ``Nat.pow || n == ``Nat.gcd
  inlineAttr? _ := none
  implementedBy? _ := none

/-- `nat := .machine`, `extern := .preferAxiom`. -/
def cfgM : ErasureConfig := { nat := .machine }

theorem cfgM_nat : cfgM.nat = .machine ∧ cfgM.extern = .preferAxiom := ⟨rfl, rfl⟩

/-- The kername of `Nat.<s>`. -/
def kN (s : String) : Kername := { mp := .MPdot (.MPfile []) "Nat", id := s }

theorem kN_eq : kN "add" = toKername ``Nat.add ∧ kN "mul" = toKername ``Nat.mul ∧
    kN "pow" = toKername ``Nat.pow ∧ kN "gcd" = toKername ``Nat.gcd := ⟨rfl, rfl, rfl, rfl⟩

/-- `a op b` as a Lean expression. -/
def bin (op : Name) (a b : Expr) : Expr := mkAppN (.const op []) #[a, b]

/-- A literal. -/
def lit (n : Nat) : Expr := .lit (.natVal n)

/-- `a op b` as a λ□ term. -/
def binT (s : String) (a b : LBTerm) : LBTerm := .app (.app (.const (kN s)) a) b

/-! ## `2 ^ 100 + 1` -/

/-- The program `Nat.add (Nat.pow 2 100) 1`. -/
def e1 : Expr := bin ``Nat.add (bin ``Nat.pow (lit 2) (lit 100)) (lit 1)

/-- Its Lean value. -/
def v1 : Nat := Nat.add (Nat.pow 2 100) 1

theorem v1_eq : v1 = 1267650600228229401496703205377 := by decide

/-- The λ□ environment emitted. -/
def L1 : GlobalDeclarations := [(kN "pow", .constantDecl ⟨none⟩), (kN "add", .constantDecl ⟨none⟩)]

/-- The λ□ term emitted. -/
def T1 : LBTerm := binT "add" (binT "pow" (primN 2) (primN 100)) (primN 1)

/-- The eraser's run (kernel evaluation). -/
theorem hpure1 : erasePure viewN cfgM DN e1 = .ok (.untyped L1 (some T1), []) := by krfl

/-- The evaluator's run (kernel evaluation). -/
theorem hrun1 : evalD RNat 10 L1 T1 = some (enc v1) := by krfl

/-- The result is the limb spine `[1, 2 ^ 37]`. -/
theorem enc1 : enc v1 = limbVal [1, 2 ^ 37] := by krfl

theorem eval1 : LBEvalD RNat defaultFlags L1 T1 (enc v1) := evalD_sound hrun1

/-- **Non-vacuity, first program**: the erased program evaluates under `LBEvalP RNat` to a
realiser of its Lean value, and every `LBEvalD RNat` result realises it. -/
theorem nonvacuity1 :
    erasePure viewN cfgM DN e1 = .ok (.untyped L1 (some T1), []) ∧
    LBEvalP RNat defaultFlags L1 T1 (enc v1) ∧
    (∀ w, LBEvalD RNat defaultFlags L1 T1 w → Realises RNat defaultFlags L1 .nat v1 w) ∧
    dec (enc v1) = some 1267650600228229401496703205377 :=
  ⟨hpure1, eval1.toP, fun w hw => LBEvalD.deterministic hw eval1, by rw [dec_enc, v1_eq]⟩

/-- The operations of `T1` are axioms of `L1` and are realised at their Lean types. -/
theorem ops1 :
    Realises RNat defaultFlags L1 (.arr .nat (.arr .nat .nat)) Nat.add (natPrim ``Nat.add) ∧
    Realises RNat defaultFlags L1 (.arr .nat (.arr .nat .nat)) Nat.pow (natPrim ``Nat.pow) :=
  ⟨natPrim_add_realises rfl, natPrim_pow_realises rfl⟩

/-! ## The gcd of two 31-digit numbers -/

/-- `Nat.gcd (Nat.mul (Nat.pow 2 100) 3) (Nat.mul (Nat.pow 2 90) 9)`. -/
def e2 : Expr :=
  bin ``Nat.gcd (bin ``Nat.mul (bin ``Nat.pow (lit 2) (lit 100)) (lit 3))
    (bin ``Nat.mul (bin ``Nat.pow (lit 2) (lit 90)) (lit 9))

/-- Its Lean value. -/
def v2 : Nat := Nat.gcd (Nat.mul (Nat.pow 2 100) 3) (Nat.mul (Nat.pow 2 90) 9)

theorem v2_args : Nat.mul (Nat.pow 2 100) 3 = 3802951800684688204490109616128 ∧
    Nat.mul (Nat.pow 2 90) 9 = 11141460353568422474092118016 := by decide

theorem v2_eq : v2 = 3713820117856140824697372672 := by
  show Nat.gcd (2 ^ 90 * (2 ^ 10 * 3)) (2 ^ 90 * 9) = 2 ^ 90 * 3
  rw [Nat.gcd_mul_left]
  decide

def L2 : GlobalDeclarations :=
  [(kN "pow", .constantDecl ⟨none⟩), (kN "mul", .constantDecl ⟨none⟩),
    (kN "gcd", .constantDecl ⟨none⟩)]

def T2 : LBTerm :=
  binT "gcd" (binT "mul" (binT "pow" (primN 2) (primN 100)) (primN 3))
    (binT "mul" (binT "pow" (primN 2) (primN 90)) (primN 9))

theorem hpure2 : erasePure viewN cfgM DN e2 = .ok (.untyped L2 (some T2), []) := by krfl

theorem hrun2 : evalD RNat 20 L2 T2 = some (enc v2) := by krfl

theorem eval2 : LBEvalD RNat defaultFlags L2 T2 (enc v2) := evalD_sound hrun2

/-- **Non-vacuity, second program.** -/
theorem nonvacuity2 :
    erasePure viewN cfgM DN e2 = .ok (.untyped L2 (some T2), []) ∧
    LBEvalP RNat defaultFlags L2 T2 (enc v2) ∧
    (∀ w, LBEvalD RNat defaultFlags L2 T2 w → Realises RNat defaultFlags L2 .nat v2 w) ∧
    dec (enc v2) = some 3713820117856140824697372672 :=
  ⟨hpure2, eval2.toP, fun w hw => LBEvalD.deterministic hw eval2, by rw [dec_enc, v2_eq]⟩

end AsmNat.NonVacuity
