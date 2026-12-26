import NaturalModel.Struct3.PBRun.Data

/-!
# The structure-projection program through the entry point of `#erase`

The run of the eraser on the program `e` of `PBRun/Data.lean`, evaluated by the kernel (`krfl`,
`EraseProof/Test/Run.lean`): the constant `PB.b` is erased through its value `fun self => self.2` (a Lean projection) to
`λ self. proj (PB, 0, 1) self`; `PB` is registered as a structure (projection names `0`, `1`).
-/

open Lean Erasure EraseProof.Test

namespace NaturalModel.Struct3.PBRun

def iidB : InductiveId := ⟨mutualBlockKername [`B], 0⟩
def iidPB : InductiveId := ⟨mutualBlockKername [`PB], 0⟩
def bodyB : OneInductiveBody :=
  { name := nameToString `B, propositional := false,
    ctors := [⟨nameToString `B.f, 0⟩, ⟨nameToString `B.t, 0⟩], projs := [] }
/-- `PB`'s λ□ body as the eraser registers a structure. -/
def bodyPBE : OneInductiveBody :=
  { name := nameToString `PB, propositional := false,
    ctors := [⟨nameToString `PB.mk, 2⟩], projs := [⟨"0"⟩, ⟨"1"⟩] }

/-- The erasure of `PB.b`'s value. -/
def bodyPBbE : LBTerm := .lambda (binderNameOf `self) (.proj ⟨iidPB, 0, 1⟩ (.bvar 0))

/-- The erasure of `e`. -/
def tbPB : LBTerm :=
  .app (.const (toKername `PB.b))
    (.app (.app (.construct iidPB 0 []) (.construct iidB 0 [])) (.construct iidB 1 []))

/-- The declarations `#erase` emits. -/
def lenvPBE : GlobalDeclarations :=
  [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩),
    (toKername `PB.b, .constantDecl ⟨some bodyPBbE⟩),
    (mutualBlockKername [`PB], .inductiveDecl ⟨.finite, 0, [bodyPBE]⟩)]

/-- The program `#erase` emits. -/
def p0 : Program := .untyped lenvPBE (some tbPB)

theorem hpure : erasePure view cfg D e = .ok (p0, []) := by krfl

/-- `#erase`'s entry point on the program returns `p0` and no constant to inline. -/
theorem hrun : eraseEntry view cfg e = pure (p0, []) := by
  simp only [eraseEntry, route, hcollect, hpure]

end NaturalModel.Struct3.PBRun
