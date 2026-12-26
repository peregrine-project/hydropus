import EraseProof.Test.NVRData
import EraseProof.Test.NV1Run

/-!
# NV-R through the entry point of `#erase`

The hypotheses `hfrag` and `hrun` of the final theorem (`MR E/ErasureFunctionProperties.v:657
erase_correct`) on NV-R (`Test/NVRData.lean`). `hcollect` computes the fragment test's closure `D`
by kernel evaluation. `hrun` is the run of the entry point; the pure path's run is evaluated by
the kernel (`krfl`, `Test/Run.lean`): `N.rec` with four arguments takes `visitConstApp`'s
recursor branch, `visitRec`, which registers `N`, erases the minor premises `B.t` (registering
`B`) and `fun n ih => ih` and the major `N.s N.z`, and returns the minors let-bound around the λ□
fixpoint of `N`'s block (`recFix`) applied to the major.
-/

open Lean Erasure EraseProof.Test

namespace EraseProof.Test.NVR

open EraseProof.Test.NV1 (tB cT B_ind Bf_ctor Bt_ctor iidB bodyB)

/-- The closure of `e`, in the order the fragment test returns it. -/
def D : List ConstantInfo :=
  [.ctorInfo Bt_ctor, .ctorInfo Bf_ctor, .inductInfo B_ind, .ctorInfo Ns_ctor, .ctorInfo Nz_ctor,
    .inductInfo N_ind, .recInfo N_rec]

/-- The fragment test accepts `e` and returns the closure `D`, by kernel evaluation. Reference: the
environment `Σ'` of `erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem hcollect : collectDeps view cfg e = .ok D := rfl

variable {st : ErasureState} {ps : PureState} {dc : Name}

/-! ## The inductives `N` and `B` -/

/-- The λ□ inductive of `N`. -/
def iidN : InductiveId := ⟨mutualBlockKername [`N], 0⟩

/-- The argument masks of `N`'s constructors: the field of `N.s` is kept. -/
def masksN : InductiveArgMasks := [#[], #[.keep]]

/-- The λ□ body of `N`. -/
def bodyN : OneInductiveBody :=
  { name := nameToString `N, propositional := false,
    ctors := [⟨nameToString `N.z, 0⟩, ⟨nameToString `N.s, 1⟩], projs := [] }

/-! ## The minor premises -/

/-- The traversal's first two fresh locals. -/
def x0 : FVarId := ⟨.num `_pure 0⟩
def x1 : FVarId := ⟨.num `_pure 1⟩

/-- The erasure of the minor premise `fun n ih => ih`. -/
def minSL : LBTerm :=
  .lambda (binderNameOf `n) (_root_.abstract x0
    (.lambda (binderNameOf `ih) (_root_.abstract x1 (.fvar x1))))

/-! ## The major premise -/

/-- The erasure of the major `N.s N.z`. -/
def mjL : LBTerm := .app (.construct iidN 1 []) (.construct iidN 0 [])

/-! ## The run on NV-R -/

/-- The minor premises of `N.rec`, as `recShape` reads them from its type: `z` without fields, `s`
with the field `n` and one induction hypothesis about it. -/
def minorsN : List RecMinor := [⟨`z, [], []⟩, ⟨`s, [`n], [⟨0, 0, []⟩]⟩]

/-- `recShape` on `N.rec`'s type. Reference: none. -/
theorem recShape_N : recShape N_rec.numParams N_rec.numMotives N_rec.type
    ([Nz_ctor, Ns_ctor].map (·.numFields)) = some ([[`t]], minorsN) := by krfl

/-- `N`'s member of the recursor's block, as `recFix` erases it. -/
def memberN : RecMember :=
  ⟨`N, [`t], iidN, [(0, ⟨`z, [], []⟩, #[]), (1, ⟨`s, [`n], [⟨0, 0, []⟩]⟩, #[.keep])]⟩

/-- The λ□ fixpoint of `N`'s block, as `recFix` builds it for `N.rec`. -/
def fixL : LBTerm := recFix 2 0 false [memberN] 0

/-- The erasure of `e`: the minors let-bound around the fixpoint applied to the major. -/
def eL : LBTerm :=
  .letIn (binderNameOf `z) (.construct iidB 1 [])
    (.letIn (binderNameOf `s) minSL (.app fixL mjL))

/-- The program `#erase` emits for NV-R. -/
def p0 : Program :=
  .untyped [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩),
    (mutualBlockKername [`N], .inductiveDecl ⟨.finite, 0, [bodyN]⟩)] (some eL)

/-- The pure path on NV-R's closure returns `p0` and no constant to inline. Reference: `erase`
(`MR E/ErasureFunction.v:989`) and `erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem hpure : erasePure view cfg D e = .ok (p0, []) := by krfl

/-- `#erase`'s entry point on NV-R returns `p0` and no constant to inline. Reference: the
hypotheses `erase … = t'` and `erase_global_deps … = Σ'` of `erase_correct`
(`MR E/ErasureFunctionProperties.v:657`). -/
theorem hrun : eraseEntry view cfg e = pure (p0, []) := by
  simp only [eraseEntry, route, hcollect, hpure]
end EraseProof.Test.NVR
