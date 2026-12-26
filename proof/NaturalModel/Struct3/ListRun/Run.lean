import NaturalModel.Struct3.ListRun.Data

/-!
# A `List.rec` program through the entry point of `#erase`

The run of the entry point on `e = List.rec (motive := fun _ => B) B.t (fun _a _t ih => ih) [B.f]`
(`ListRun/Data.lean`), evaluated by the kernel (`krfl`, `EraseProof/Test/Run.lean`). `List.rec` with five arguments takes `visitRec`, which registers `List` (one
parameter), erases the minor premises `B.t` (registering `B`) and `fun _a _t ih => ih`, and the
major `[B.f]` (the parameter `B` erased to `□`), and returns the minors let-bound around the λ□
fixpoint of `List`'s block (`recFix 2 1`) applied to the major.
-/

open Lean Erasure EraseProof.Test

namespace NaturalModel.Struct3.ListRun

open EraseProof.Test.NV1 (tB cF cT B_ind Bf_ctor Bt_ctor iidB bodyB)

variable {st : ErasureState} {ps : PureState} {dc : Name}

/-! ## The inductives `List` and `B` -/

/-- The λ□ inductive of `List`. -/
def iidL : InductiveId := ⟨mutualBlockKername [`List], 0⟩

/-- The argument masks of `List`'s constructors: both fields of `List.cons` kept. -/
def masksL : InductiveArgMasks := [#[], #[.keep, .keep]]

/-- The λ□ body of `List`. -/
def bodyL : OneInductiveBody :=
  { name := nameToString `List, propositional := false,
    ctors := [⟨nameToString `List.nil, 0⟩, ⟨nameToString `List.cons, 2⟩], projs := [] }

/-! ## The minor premises -/

/-- The traversal's first three fresh locals. -/
def x0 : FVarId := ⟨.num `_pure 0⟩
def x1 : FVarId := ⟨.num `_pure 1⟩
def x2 : FVarId := ⟨.num `_pure 2⟩

/-- The erasure of the minor premise `fun _a _t ih => ih`. -/
def minCL : LBTerm :=
  .lambda (binderNameOf `_a) (_root_.abstract x0
    (.lambda (binderNameOf `_t) (_root_.abstract x1
      (.lambda (binderNameOf `ih) (_root_.abstract x2 (.fvar x2))))))

/-! ## The major premise -/

/-- `List.nil B`. -/
def nilB : Expr := .app (.const `List.nil [.zero]) tB

/-- The erasure of `List.nil B`. -/
def nilL : LBTerm := .app (.construct iidL 0 []) .box

/-- The erasure of the major `[B.f]`. -/
def mjL : LBTerm := .app (.app (.app (.construct iidL 1 []) .box) (.construct iidB 0 [])) nilL

/-! ## The run on the `List.rec` program -/

/-- The minor premises of `List.rec`, as `recShape` reads them from its type. -/
def minorsL : List RecMinor := [⟨`nil, [], []⟩, ⟨`cons, [`head, `tail], [⟨0, 1, []⟩]⟩]

/-- `recShape` on `List.rec`'s type. -/
theorem recShape_L : recShape List_rec.numParams List_rec.numMotives List_rec.type
    ([Nil_ctor, Cons_ctor].map (·.numFields)) = some ([[`t]], minorsL) := by krfl

/-- `List`'s member of the recursor's block, as `recFix` erases it. -/
def memberL : RecMember :=
  ⟨`List, [`t], iidL, [(0, ⟨`nil, [], []⟩, #[]), (1, ⟨`cons, [`head, `tail], [⟨0, 1, []⟩]⟩, #[.keep, .keep])]⟩

/-- The λ□ fixpoint of `List`'s block, as `recFix` builds it for `List.rec` (one parameter). -/
def fixL : LBTerm := recFix 2 1 false [memberL] 0

/-- The erasure of `e`: the minors let-bound around the fixpoint applied to the major. -/
def eL : LBTerm :=
  .letIn (binderNameOf `nil) (.construct iidB 1 [])
    (.letIn (binderNameOf `cons) minCL (.app fixL mjL))

/-- The program `#erase` emits for the `List.rec` term. -/
def p0 : Program :=
  .untyped [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩),
    (mutualBlockKername [`List], .inductiveDecl ⟨.finite, 1, [bodyL]⟩)] (some eL)

/-- The pure path on the term's closure returns `p0` and no constant to inline. -/
theorem hpure : erasePure view cfg D e = .ok (p0, []) := by krfl

/-- **`#erase`'s entry point on the `List.rec` term** returns `p0` and no constant to inline (kernel-checked, `krfl`). -/
theorem hrun : eraseEntry view cfg e = pure (p0, []) := by
  simp only [eraseEntry, route, hcollect, hpure]

end NaturalModel.Struct3.ListRun
