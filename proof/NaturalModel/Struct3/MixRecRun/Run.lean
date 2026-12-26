import NaturalModel.Struct3.MixRecRun.Data

/-!
# The program with `B.rec` and `B.casesOn` through the entry point of `#erase`

The run of the eraser on the program `e` of `MixRecRun/Data.lean`, evaluated by the kernel
(`krfl`, `EraseProof/Test/Run.lean`): the discriminant
`B.rec B.t B.f B.t` of the recognized `B.casesOn` is a direct recursor application
(`visitRec`), which registers `B` and gives the `recFix` encoding; the `casesOn` gives a
λ□ `case`.
-/

open Lean Erasure EraseProof.Test

namespace NaturalModel.Struct3.MixRecRun

variable {st : ErasureState} {ps : PureState} {dc : Name}

def iidB : InductiveId := ⟨mutualBlockKername [`B], 0⟩
def masksB : InductiveArgMasks := [#[], #[]]
def bodyB : OneInductiveBody :=
  { name := nameToString `B, propositional := false,
    ctors := [⟨nameToString `B.f, 0⟩, ⟨nameToString `B.t, 0⟩], projs := [] }
/-- The hygienic binder names of the elaborated term. -/
def xh (k : Nat) : Name :=
  Name.mkNum (Name.mkStr (Name.mkStr (Name.mkNum `x.«_@»._stdin 1087971716) "_hygCtx") "_hyg") k

def tB : Expr := .const `B []

/-! ## The discriminant `B.rec B.t B.f B.t` -/

def cT : Expr := .const `B.t []
def cF : Expr := .const `B.f []
def motR : Expr := .lam (xh 17) tB tB .default
def recE : Expr := mkAppN (.const `B.rec [.succ .zero]) #[motR, cT, cF, cT]

def minorsB : List RecMinor := [⟨`f, [], []⟩, ⟨`t, [], []⟩]

theorem recShape_B : recShape c_B_rec.numParams c_B_rec.numMotives c_B_rec.type
    ([c_B_f, c_B_t].map (·.numFields)) = some ([[`t]], minorsB) := by krfl

def memberB : RecMember :=
  ⟨`B, [`t], iidB, [(0, ⟨`f, [], []⟩, #[]), (1, ⟨`t, [], []⟩, #[])]⟩

def fixB : LBTerm := recFix 2 0 false [memberB] 0

def recL : LBTerm :=
  .letIn (binderNameOf `f) (.construct iidB 1 [])
    (.letIn (binderNameOf `t) (.construct iidB 0 []) (.app fixB (.construct iidB 1 [])))

/-! ## The `case` of `B.casesOn` -/

/-- The recognizer's answer on `B.casesOn`. -/
def ciBc : CasesInfo :=
  { declName := `B.casesOn, indName := `B, arity := 4, discrPos := 1, motivePos := 0,
    altsRange := 2...4, altNumParams := #[.ctor `B.f 0, .ctor `B.t 0] }

def altsB : Std.HashMap Name (Nat × Expr) :=
  ((∅ : Std.HashMap Name (Nat × Expr)).insert `B.f (0, cT)).insert `B.t (0, cF)

/-- The erasure of `e`: the `case` of `B.casesOn` on the `recFix` encoding of `B.rec`. -/
def caseM : LBTerm :=
  .case (iidB, 0) recL [([], .construct iidB 1 []), ([], .construct iidB 0 [])]

def motC : Expr := .lam (xh 9) tB tB .default

/-! ## The run -/

/-- The program `#erase` emits for the program. -/
def p0 : Program :=
  .untyped [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩)] (some caseM)

theorem hpure : erasePure view cfg D e = .ok (p0, []) := by krfl

/-- `#erase`'s entry point on the program returns `p0` and no constant to inline. -/
theorem hrun : eraseEntry view cfg e = pure (p0, []) := by
  simp only [eraseEntry, route, hcollect, hpure]

end NaturalModel.Struct3.MixRecRun
