import NaturalModel.Struct3.DBRun.Data

/-!
# The parameterized structure-projection program through the entry point of `#erase`

The run of the erasure on the program `e` of `DBRun/Data.lean`, evaluated by the kernel (`krfl`,
`EraseProof/Test/Run.lean`): the constant `DB.d` is erased through its value `fun p self => self.1` to
`λ p self. proj (DB, 1, 0) self`; the parameter `p` (a proposition) is erased to `□` at the uses.
-/

open Lean Erasure EraseProof.Test

namespace NaturalModel.Struct3.DBRun

def iidB : InductiveId := ⟨mutualBlockKername [`B], 0⟩
def iidDB : InductiveId := ⟨mutualBlockKername [`DB], 0⟩
def bodyB : OneInductiveBody :=
  { name := nameToString `B, propositional := false,
    ctors := [⟨nameToString `B.f, 0⟩, ⟨nameToString `B.t, 0⟩], projs := [] }
/-- `DB`'s λ□ body as the eraser registers a structure. -/
def bodyDBE : OneInductiveBody :=
  { name := nameToString `DB, propositional := false,
    ctors := [⟨nameToString `DB.mk, 1⟩], projs := [⟨"0"⟩] }

/-- The erasure of `DB.d`'s value. -/
def bodyDBdE : LBTerm :=
  .lambda (binderNameOf `p) (.lambda (binderNameOf `self) (.proj ⟨iidDB, 1, 0⟩ (.bvar 0)))

/-- The erasure of `e`. -/
def tbDB : LBTerm :=
  .app (.app (.const (toKername `DB.d)) .box)
    (.app (.app (.construct iidDB 0 []) .box) (.construct iidB 1 []))

/-- The declarations `#erase` emits. -/
def lenvDBE : GlobalDeclarations :=
  [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩),
    (toKername `DB.d, .constantDecl ⟨some bodyDBdE⟩),
    (mutualBlockKername [`DB], .inductiveDecl ⟨.finite, 1, [bodyDBE]⟩)]

/-- The program `#erase` emits. -/
def p0 : Program := .untyped lenvDBE (some tbDB)

theorem hpure : erasePure view cfg D e = .ok (p0, []) := by krfl

/-- `#erase`'s entry point on the program returns `p0` and no constant to inline. -/
theorem hrun : eraseEntry view cfg e = pure (p0, []) := by
  simp only [eraseEntry, route, hcollect, hpure]

end NaturalModel.Struct3.DBRun
