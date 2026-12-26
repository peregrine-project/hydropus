import NaturalModel.Struct3.ListRun2.Data
import EraseProof.Test.NVSRun

/-!
# The `ListRun2` program through the entry point of `#erase`

The run of the eraser on the program `e` of `ListRun2/Data.lean` (a `Nat` literal, a list,
`Dec`, `propext` in the closure through `hpx`), evaluated by the kernel (`krfl`, `EraseProof/Test/Run.lean`).
-/

open Lean Erasure EraseProof.Test

namespace NaturalModel.Struct3.ListRun2

/-- The traversal's `k`-th fresh local. -/
def xf (k : Nat) : FVarId := ⟨.num `_pure k⟩
def xv (k : Nat) : Expr := .fvar (xf k)
def loc (k : Nat) (x : Name) (t : Expr) : Local := ⟨xf k, x, t, none⟩


variable {st : ErasureState} {ps : PureState} {dc : Name}

/-! ## The inductives -/

def iidL : InductiveId := ⟨mutualBlockKername [`List], 0⟩
def masksL : InductiveArgMasks := [#[], #[.keep, .keep]]
def bodyL : OneInductiveBody :=
  { name := nameToString `List, propositional := false,
    ctors := [⟨nameToString `List.nil, 0⟩, ⟨nameToString `List.cons, 2⟩], projs := [] }
def iidD : InductiveId := ⟨mutualBlockKername [`Dec], 0⟩
def masksD : InductiveArgMasks := [#[.keep], #[.keep]]
def bodyD : OneInductiveBody :=
  { name := nameToString `Dec, propositional := false,
    ctors := [⟨nameToString `Dec.isFalse, 1⟩, ⟨nameToString `Dec.isTrue, 1⟩], projs := [] }
def iidB : InductiveId := ⟨mutualBlockKername [`B], 0⟩
def masksB : InductiveArgMasks := [#[], #[]]
def bodyB : OneInductiveBody :=
  { name := nameToString `B, propositional := false,
    ctors := [⟨nameToString `B.f, 0⟩, ⟨nameToString `B.t, 0⟩], projs := [] }
def iidN : InductiveId := ⟨mutualBlockKername [`Nat], 0⟩
def masksN : InductiveArgMasks := [#[], #[.keep]]
def bodyN : OneInductiveBody :=
  { name := nameToString `Nat, propositional := false,
    ctors := [⟨nameToString `Nat.zero, 0⟩, ⟨nameToString `Nat.succ, 1⟩], projs := [] }
/-! ## The constructors of `B` -/

def tB : Expr := .const `B []

/-- The hygienic binder names of the elaborated term. -/
def xh (k : Nat) : Name :=
  Name.mkNum (Name.mkStr (Name.mkStr (Name.mkNum `x.«_@»._stdin 2868719014) "_hygCtx") "_hyg") k

def eqP : Expr := .app (.app (.app (.const `Eq [.succ .zero]) tB) (.const `B.f [])) (.const `B.f [])
def notP : Expr := .app (.const `Not []) eqP

/-- The minor premises of `Dec.rec`. -/
def minF : Expr := .lam (xh 24) notP (.const `B.f []) .default
def minT : Expr := .lam (xh 31) eqP (.const `B.t []) .default

def minFL : LBTerm := .lambda (binderNameOf (xh 24)) (_root_.abstract (xf 0) (.construct iidB 0 []))
def minTL : LBTerm := .lambda (binderNameOf (xh 31)) (_root_.abstract (xf 1) (.construct iidB 1 []))

/-! ## The major premise of `Dec.rec`: `Dec.isTrue eqP hpx` -/

def majD : Expr := .app (.app (.const `Dec.isTrue []) eqP) (.const `hpx [])
def majDL : LBTerm := .app (.app (.construct iidD 1 []) .box) .box

/-! ## `Dec.rec` -/

def motD : Expr := .lam (xh 17) (.app (.const `Dec []) eqP) tB .default
def decE : Expr := mkAppN (.const `Dec.rec [.succ .zero]) #[eqP, motD, minF, minT, majD]

def minorsD : List RecMinor := [⟨`isFalse, [`h], []⟩, ⟨`isTrue, [`h], []⟩]

theorem recShape_D : recShape c_Dec_rec.numParams c_Dec_rec.numMotives c_Dec_rec.type
    ([c_Dec_isFalse, c_Dec_isTrue].map (·.numFields)) = some ([[`t]], minorsD) := by krfl

def memberD : RecMember :=
  ⟨`Dec, [`t], iidD, [(0, ⟨`isFalse, [`h], []⟩, #[.keep]), (1, ⟨`isTrue, [`h], []⟩, #[.keep])]⟩

def fixD : LBTerm := recFix 2 1 false [memberD] 0

def decL : LBTerm :=
  .letIn (binderNameOf `isFalse) minFL (.letIn (binderNameOf `isTrue) minTL (.app fixD majDL))

/-! ## The minor premise of `List.cons` and the major `[2]` -/

def tN : Expr := .const `Nat []
def tLN : Expr := .app (.const `List [.zero]) tN

def minC : Expr := .lam `_a tN (.lam `_t tLN (.lam `ih tB (.bvar 0) .default) .default) .default

def minCL : LBTerm :=
  .lambda (binderNameOf `_a) (_root_.abstract (xf 2)
    (.lambda (binderNameOf `_t) (_root_.abstract (xf 3)
      (.lambda (binderNameOf `ih) (_root_.abstract (xf 4) (.fvar (xf 4)))))))

/-- The erasure of a Nat literal under `nat := .peano`. -/
def natL : Nat → LBTerm
  | 0 => .construct iidN 0 []
  | k + 1 => .app (.construct iidN 1 []) (natL k)

def nilN : Expr := .app (.const `List.nil [.zero]) tN
def nilL : LBTerm := .app (.construct iidL 0 []) .box

def mj : Expr := .app (.app (.app (.const `List.cons [.zero]) tN) (.lit (.natVal 2))) nilN
def mjL : LBTerm := .app (.app (.app (.construct iidL 1 []) .box) (natL 2)) nilL

/-! ## The run -/

def motE : Expr := .lam (xh 9) tLN tB .default

def minorsL : List RecMinor := [⟨`nil, [], []⟩, ⟨`cons, [`head, `tail], [⟨0, 1, []⟩]⟩]

theorem recShape_L : recShape c_List_rec.numParams c_List_rec.numMotives c_List_rec.type
    ([c_List_nil, c_List_cons].map (·.numFields)) = some ([[`t]], minorsL) := by krfl

def memberL : RecMember :=
  ⟨`List, [`t], iidL, [(0, ⟨`nil, [], []⟩, #[]), (1, ⟨`cons, [`head, `tail], [⟨0, 1, []⟩]⟩, #[.keep, .keep])]⟩

def fixL : LBTerm := recFix 2 1 false [memberL] 0

/-- The erasure of `e`. -/
def eL : LBTerm :=
  .letIn (binderNameOf `nil) decL (.letIn (binderNameOf `cons) minCL (.app fixL mjL))

/-- The program `#erase` emits for `e`. -/
def p0 : Program :=
  .untyped [(mutualBlockKername [`Nat], .inductiveDecl ⟨.finite, 0, [bodyN]⟩),
    (mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩),
    (mutualBlockKername [`Dec], .inductiveDecl ⟨.finite, 1, [bodyD]⟩),
    (mutualBlockKername [`List], .inductiveDecl ⟨.finite, 1, [bodyL]⟩)] (some eL)

theorem hpure : erasePure view cfg D e = .ok (p0, []) := by krfl

/-- **`#erase`'s entry point on `e`** (a `Nat` literal, a list, `Dec`, `propext` in the closure)
returns `p0` and no constant to inline; checked by the kernel (`krfl`). -/
theorem hrun : eraseEntry view cfg e = pure (p0, []) := by
  simp only [eraseEntry, route, hcollect, hpure]

end NaturalModel.Struct3.ListRun2
