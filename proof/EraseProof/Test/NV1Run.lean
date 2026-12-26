import EraseProof.Test.NV1Data
import EraseProof.Test.Run

/-!
# The first non-vacuity instance through the entry point of `#erase`

The hypotheses `hfrag` and `hrun` of the final theorem (`MR E/ErasureFunctionProperties.v:657
erase_correct`: the program is in the fragment, and `erase … = t'`, `erase_global_deps … = Σ'`)
on the program of `Test/NV1Data.lean`. `hcollect` computes the fragment test's closure `D` of `e` by
kernel evaluation of the shipping `collectDeps`. `hrun` is the run of the entry point, which
takes the pure path over `D`, and the pure path's run (`hpure`) is evaluated by the kernel
(`krfl`, `Test/Run.lean`). The run erases the constructors, the alternatives and the `case` on
`B` in `B.neg`'s value, registers `B.neg`, and erases the term.
-/

open Lean Erasure EraseProof.Test

namespace EraseProof.Test.NV1

/-- The closure of `e`, in the order the fragment test returns it. -/
def D : List ConstantInfo :=
  [.recInfo B_rec, .defnInfo B_casesOn, .ctorInfo Bt_ctor, .ctorInfo Bf_ctor, .inductInfo B_ind,
    .defnInfo neg_def]

/-- The fragment test accepts `B.neg B.f` and returns the closure `D`, by kernel evaluation: the
hypothesis `hfrag` of the final theorem on NV-1. Reference: the environment `Σ'` of
`erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem hcollect : collectDeps view cfg e = .ok D := rfl

variable {st : ErasureState} {ps : PureState} {dc : Name}

/-! ## The inductive `B` -/

/-- The λ□ inductive of `B`. -/
def iidB : InductiveId := ⟨mutualBlockKername [`B], 0⟩

/-- The λ□ body of `B`. -/
def bodyB : OneInductiveBody :=
  { name := nameToString `B, propositional := false,
    ctors := [⟨nameToString `B.f, 0⟩, ⟨nameToString `B.t, 0⟩], projs := [] }

/-! ## Constructors and alternatives -/

/-- The free variable of the traversal's first fresh local. -/
def xb : FVarId := ⟨.num `_pure 0⟩

/-! ## The `case` on `B` -/

/-- The erasure of `B.neg`'s body: the λ□ `case` on `b`. -/
def caseNeg : LBTerm :=
  .case (iidB, 0) (.fvar xb) [([], .construct iidB 1 []), ([], .construct iidB 0 [])]

/-! ## `B.neg` -/

/-- The erasure of `B.neg`'s value. -/
def negL : LBTerm := .lambda (binderNameOf `b) (_root_.abstract xb caseNeg)

/-! ## The run on NV-1 -/

/-- The erasure of `e`. -/
def t0 : LBTerm := .app (.const (toKername `B.neg)) (.construct iidB 0 [])

/-- The program `#erase` emits for NV-1. -/
def p0 : Program :=
  .untyped [(toKername `B.neg, .constantDecl ⟨some negL⟩),
    (mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩)] (some t0)

/-- The pure path on NV-1's closure returns `p0` and no constant to inline. Reference: `erase`
(`MR E/ErasureFunction.v:989`) and `erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem hpure : erasePure view cfg D e = .ok (p0, []) := by krfl

/-- `#erase`'s entry point on NV-1 returns `p0` and no constant to inline: the hypothesis `hrun`
of the final theorem on NV-1. Reference: the hypotheses `erase … = t'` and
`erase_global_deps … = Σ'` of `erase_correct` (`MR E/ErasureFunctionProperties.v:657`). -/
theorem hrun : eraseEntry view cfg e = pure (p0, []) := by
  simp only [eraseEntry, route, hcollect, hpure]

end EraseProof.Test.NV1
