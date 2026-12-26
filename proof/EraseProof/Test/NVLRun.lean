import EraseProof.Test.NVLData
import EraseProof.Test.NV1Run

/-!
# NV-L through the entry point of `#erase`

The hypotheses `hfrag` and `hrun` of the final theorem (`MR E/ErasureFunctionProperties.v:657
erase_correct`) on NV-L (`Test/NVLData.lean`). `hcollect` computes the fragment test's closure `D`
by kernel evaluation. `hrun` is the run of the entry point; the pure path's run is evaluated by
the kernel (`krfl`, `Test/Run.lean`): `Nat.rec` with four arguments takes `visitConstApp`'s
recursor branch, `visitRec`, which registers `Nat`, erases the minor premises `B.t` (registering
`B`) and `fun n ih => ih` and the major, the literal `2`, and returns the minors let-bound around
the λ□ fixpoint of `Nat`'s block (`recFix`) applied to the major.
-/

open Lean Erasure EraseProof.Test

namespace EraseProof.Test.NVL

open EraseProof.Test.NV1 (tB cT B_ind Bf_ctor Bt_ctor iidB bodyB)

/-- The closure of `e`, in the order the fragment test returns it. -/
def D : List ConstantInfo :=
  [.ctorInfo Bt_ctor, .ctorInfo Bf_ctor, .inductInfo B_ind, .ctorInfo Succ_ctor, .ctorInfo Zero_ctor,
    .inductInfo Nat_ind, .recInfo Nat_rec]

/-- The fragment test accepts `e` and returns the closure `D`, by kernel evaluation. Reference: the
environment `Σ'` of `erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem hcollect : collectDeps view cfg e = .ok D := rfl

variable {st : ErasureState} {ps : PureState} {dc : Name}

/-! ## The inductives `Nat` and `B` -/

/-- The λ□ inductive of `Nat`. -/
def iidN : InductiveId := ⟨mutualBlockKername [`Nat], 0⟩

/-- The argument masks of `Nat`'s constructors: the field of `Nat.succ` is kept. -/
def masksN : InductiveArgMasks := [#[], #[.keep]]

/-- The λ□ body of `Nat`. -/
def bodyN : OneInductiveBody :=
  { name := nameToString `Nat, propositional := false,
    ctors := [⟨nameToString `Nat.zero, 0⟩, ⟨nameToString `Nat.succ, 1⟩], projs := [] }

/-! ## The minor premises -/

/-- The traversal's first two fresh locals. -/
def x0 : FVarId := ⟨.num `_pure 0⟩
def x1 : FVarId := ⟨.num `_pure 1⟩

/-- The erasure of the minor premise `fun n ih => ih`. -/
def minSL : LBTerm :=
  .lambda (binderNameOf `n) (_root_.abstract x0
    (.lambda (binderNameOf `ih) (_root_.abstract x1 (.fvar x1))))

/-! ## The major premise -/

/-- The erasure of a Nat literal under `nat := .peano`: λ□'s constructor chain of `Nat`. -/
def natL : Nat → LBTerm
  | 0 => .construct iidN 0 []
  | k + 1 => .app (.construct iidN 1 []) (natL k)

/-- The erasure of the major `2`. -/
def mjL : LBTerm := natL 2

/-! ## The run on NV-L -/

/-- The minor premises of `Nat.rec`, as `recShape` reads them from its type: `z` without fields, `s`
with the field `n` and one induction hypothesis about it. -/
def minorsN : List RecMinor := [⟨`zero, [], []⟩, ⟨`succ, [`n], [⟨0, 0, []⟩]⟩]

/-- `recShape` on `Nat.rec`'s type. Reference: none. -/
theorem recShape_N : recShape Nat_rec.numParams Nat_rec.numMotives Nat_rec.type
    ([Zero_ctor, Succ_ctor].map (·.numFields)) = some ([[`t]], minorsN) := by krfl

/-- `Nat`'s member of the recursor's block, as `recFix` erases it. -/
def memberN : RecMember :=
  ⟨`Nat, [`t], iidN, [(0, ⟨`zero, [], []⟩, #[]), (1, ⟨`succ, [`n], [⟨0, 0, []⟩]⟩, #[.keep])]⟩

/-- The λ□ fixpoint of `Nat`'s block, as `recFix` builds it for `Nat.rec`. -/
def fixL : LBTerm := recFix 2 0 false [memberN] 0

/-- The erasure of `e`: the minors let-bound around the fixpoint applied to the major. -/
def eL : LBTerm :=
  .letIn (binderNameOf `zero) (.construct iidB 1 [])
    (.letIn (binderNameOf `succ) minSL (.app fixL mjL))

/-- The program `#erase` emits for NV-L. -/
def p0 : Program :=
  .untyped [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩),
    (mutualBlockKername [`Nat], .inductiveDecl ⟨.finite, 0, [bodyN]⟩)] (some eL)

/-- The pure path on NV-L's closure returns `p0` and no constant to inline. Reference: `erase`
(`MR E/ErasureFunction.v:989`) and `erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem hpure : erasePure view cfg D e = .ok (p0, []) := by krfl

/-- `#erase`'s entry point on NV-L returns `p0` and no constant to inline. Reference: the
hypotheses `erase … = t'` and `erase_global_deps … = Σ'` of `erase_correct`
(`MR E/ErasureFunctionProperties.v:657`). -/
theorem hrun : eraseEntry view cfg e = pure (p0, []) := by
  simp only [eraseEntry, route, hcollect, hpure]
end EraseProof.Test.NVL
