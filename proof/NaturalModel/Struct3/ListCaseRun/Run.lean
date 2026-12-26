import NaturalModel.Struct3.ListCaseRun.Data

/-!
# The `List.casesOn` program through the entry point of `#erase`

The run of the eraser on the program `e` of `ListCaseRun/Data.lean`,
evaluated by the kernel (`krfl`, `EraseProof/Test/Run.lean`): the discriminant `[B.f]` registers `List` (one parameter, erased to
`□` at the constructors) and `B`; the recognized `List.casesOn` gives a λ□ `case` whose `cons`
branch binds the two fields and no induction hypothesis.
-/

open Lean Erasure EraseProof.Test

namespace NaturalModel.Struct3.ListCaseRun

def iidB : InductiveId := ⟨mutualBlockKername [`B], 0⟩
def iidL : InductiveId := ⟨mutualBlockKername [`List], 0⟩
def bodyB : OneInductiveBody :=
  { name := nameToString `B, propositional := false,
    ctors := [⟨nameToString `B.f, 0⟩, ⟨nameToString `B.t, 0⟩], projs := [] }
def bodyL : OneInductiveBody :=
  { name := nameToString `List, propositional := false,
    ctors := [⟨nameToString `List.nil, 0⟩, ⟨nameToString `List.cons, 2⟩], projs := [] }

/-- The hygienic binder names of the elaborated term. -/
def xh (k : Nat) : Name :=
  Name.mkNum (Name.mkStr (Name.mkStr (Name.mkNum `x.«_@»._stdin 3439198799) "_hygCtx") "_hyg") k

/-- The erasure of `e`. -/
def caseL : LBTerm :=
  .case (iidL, 1)
    (.app (.app (.app (.construct iidL 1 []) .box) (.construct iidB 0 []))
      (.app (.construct iidL 0 []) .box))
    [([], .construct iidB 0 []), ([binderNameOf (xh 22), binderNameOf (xh 24)], .construct iidB 1 [])]

/-- The program `#erase` emits. -/
def p0 : Program :=
  .untyped [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩),
    (mutualBlockKername [`List], .inductiveDecl ⟨.finite, 1, [bodyL]⟩)] (some caseL)

theorem hpure : erasePure view cfg D e = .ok (p0, []) := by krfl

/-- `#erase`'s entry point on the program returns `p0` and no constant to inline. -/
theorem hrun : eraseEntry view cfg e = pure (p0, []) := by
  simp only [eraseEntry, route, hcollect, hpure]

end NaturalModel.Struct3.ListCaseRun
