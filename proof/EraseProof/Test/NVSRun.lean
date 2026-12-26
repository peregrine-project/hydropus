import EraseProof.Test.NVSData
import EraseProof.Test.NVRRun

/-!
# A program with structural recursion through the entry point of `#erase`

The hypotheses `hfrag` and `hrun` of the final theorem (`MR E/ErasureFunctionProperties.v:657
erase_correct`) on the program of `Test/NVSData.lean`. `hcollect` computes the fragment test's closure `D`
by kernel evaluation (and `hcollect_default` shows that the default configuration, which erases
`add` through its compiled companion in the view, gives the same closure). `hrun` is the run of the
entry point; the pure path's run is evaluated by the kernel (`krfl`, `Test/Run.lean`). `e` erases
`add`, whose body erases `N.brecOn` with `N.brecOn.go` (the projection of `N.brecOn`'s value
registers `PProd`, `visitRec` on the `N.rec` of `N.brecOn.go` registers `N`, the minor premise of
`N.z` registers `PUnit`) and `add._f` with `add.match_1` and `Unit.unit` (the `casesOn` of
`add.match_1` is a λ□ `case`, both `@[inline]` definitions are marked for inlining, the projection
`x.1` of the table `N.below` is a λ□ projection of `PProd`); `N.below` occurs only in types and is
not erased. The fresh locals are numbered in the order the traversal opens them: `add`'s `n m`
(0, 1), `N.brecOn`'s (2–4), `N.brecOn.go`'s (5–7) and its minor premise's (8, 9), `add._f`'s
(10–12), `add.match_1`'s (13–16) and its alternative's (17), the alternatives of `add._f` (18–21).
The locals of a body are those of its binders on top of those of the body that refers to the
definition first (`visitMutual` erases a definition under the caller's locals).
-/

open Lean Erasure EraseProof.Test

namespace EraseProof.Test.NVS

open EraseProof.Test.NVR (tN cZ cS N_ind Nz_ctor Ns_ctor N_rec motTy mj iidN masksN bodyN)

/-- The closure of `e`, in the order the fragment test returns it. -/
def D : List ConstantInfo :=
  [.defnInfo Unit_unit, .defnInfo N_casesOn, .defnInfo Unit_def, .defnInfo add_match_1,
    .defnInfo add_f, .defnInfo N_brecOn_go, .ctorInfo PProd_mk, .recInfo PProd_rec,
    .inductInfo PProd_ind, .ctorInfo PUnit_unit, .recInfo PUnit_rec, .inductInfo PUnit_ind,
    .recInfo N_rec, .defnInfo N_below, .defnInfo N_brecOn, .ctorInfo Ns_ctor, .ctorInfo Nz_ctor,
    .inductInfo N_ind, .defnInfo add_def]

/-- The fragment test accepts `e` and returns the closure `D`, by kernel evaluation. Reference: the
environment `Σ'` of `erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem hcollect : collectDeps view cfg e = .ok D := rfl

/-- Under the default configuration (`structural := .unsafeRec`) the fragment test accepts `e` as
well and returns the same closure `D`: `add` is in the fragment through its compiled pre-definition
(`preDef?`, the value of `add._unsafe_rec` with `add` for the companion's name), whose constants
`D` holds already. -/
theorem hcollect_default : collectDeps view {} e = .ok D := by krfl

/-! ## The emitted program -/

/-- The λ□ inductives of `PProd` and `PUnit`. -/
def iidPP : InductiveId := ⟨mutualBlockKername [`PProd], 0⟩
def iidPU : InductiveId := ⟨mutualBlockKername [`PUnit], 0⟩

/-- The argument masks of `PProd.mk` (both fields kept) and `PUnit.unit` (no field). -/
def masksPP : InductiveArgMasks := [#[.keep, .keep]]
def masksPU : InductiveArgMasks := [#[]]

/-- The λ□ bodies of `PProd` (a structure: one projection per kept field) and `PUnit`. -/
def bodyPP : OneInductiveBody :=
  { name := nameToString `PProd, propositional := false, ctors := [⟨nameToString `PProd.mk, 2⟩],
    projs := [⟨"0"⟩, ⟨"1"⟩] }
def bodyPU : OneInductiveBody :=
  { name := nameToString `PUnit, propositional := false, ctors := [⟨nameToString `PUnit.unit, 0⟩],
    projs := [] }

/-- The first projection of `PProd`. -/
def projPP : ProjectionInfo := { indType := iidPP, paramCount := 2, fieldIdx := 0 }

/-- `N.z`, `N.s`, `PProd.mk`, `PUnit.unit` in λ□. -/
def zL : LBTerm := .construct iidN 0 []
def sL : LBTerm := .construct iidN 1 []
def mkL : LBTerm := .construct iidPP 0 []
def unitL : LBTerm := .construct iidPU 0 []

/-- The erasure of `e`. -/
def eL : LBTerm := .app (.app (.const (toKername `add)) NVR.mjL) NVR.mjL

/-! ## The traversal's fresh locals -/

section Tools

variable {pc : PureCtx} {st st' : ErasureState} {ps ps' : PureState} {dc : Name}
  {c : ErasureConfig} {L : LocalContext} {ls : List Local} {F : Option (Erasure.AssocMap Name FVarId)}

/-- The traversal's `k`-th fresh local. -/
def xf (k : Nat) : FVarId := ⟨.num `_pure k⟩
end Tools

/-! ## The inductives `PProd`, `N` and `PUnit` -/

variable {st : ErasureState} {ps : PureState} {dc : Name}

/-- The three registered inductives, as the traversal reads them. -/
structure Reg (st : ErasureState) : Prop where
  pp : st.inductives[`PProd]? = some (iidPP, masksPP)
  n : st.inductives[`N]? = some (iidN, masksN)
  pu : st.inductives[`PUnit]? = some (iidPU, masksPU)

/-! ## `N.brecOn.go` -/

/-- The erasure of the minor premise of `N.z` in `N.brecOn.go`. -/
def mzL : LBTerm := .app (.app (.app (.app mkL .box) .box) (.app (.app (.fvar (xf 7)) zL) unitL)) unitL

/-- The erasure of the body of the minor premise of `N.s`. -/
def msBL : LBTerm :=
  .app (.app (.app (.app mkL .box) .box)
    (.app (.app (.fvar (xf 7)) (.app sL (.fvar (xf 8)))) (.fvar (xf 9)))) (.fvar (xf 9))

/-- The erasure of the minor premise of `N.s` in `N.brecOn.go`. -/
def msL : LBTerm :=
  .lambda (binderNameOf `n) (_root_.abstract (xf 8)
    (.lambda (binderNameOf `n_ih) (_root_.abstract (xf 9) msBL)))

/-- The erasure of `N.brecOn.go`'s body: the minor premises let-bound around NV-R's fixpoint of
`N`'s block, applied to `t`. -/
def goBL : LBTerm :=
  .letIn (binderNameOf `z) mzL (.letIn (binderNameOf `s) msL (.app NVR.fixL (.fvar (xf 6))))

/-- The erasure of `N.brecOn.go`'s value. -/
def goVL : LBTerm :=
  .lambda (binderNameOf `motive) (_root_.abstract (xf 5) (.lambda (binderNameOf `t)
    (_root_.abstract (xf 6) (.lambda (binderNameOf `F_1) (_root_.abstract (xf 7) goBL)))))

/-! ## `N.brecOn` -/

/-- The erasure of `N.brecOn`'s value. -/
def brecOnVL : LBTerm :=
  .lambda (binderNameOf `motive) (_root_.abstract (xf 2) (.lambda (binderNameOf `t)
    (_root_.abstract (xf 3) (.lambda (binderNameOf `F_1) (_root_.abstract (xf 4)
      (.proj projPP
        (.app (.app (.app (.const (toKername `N.brecOn.go)) .box) (.fvar (xf 3))) (.fvar (xf 4)))))))))

/-! ## `Unit.unit` and `add.match_1` -/

/-- The erasure of the first alternative, `h_1 Unit.unit`. -/
def alt1L : LBTerm := .app (.fvar (xf 15)) (.const (toKername `Unit.unit))

/-- The erasure of the second alternative, `fun n => h_2 n`, under its field. -/
def alt2L : LBTerm := .app (.fvar (xf 16)) (.bvar 0)

/-- The erasure of `add.match_1`'s body: the λ□ `case` on `m`. -/
def caseM : LBTerm :=
  .case (iidN, 0) (.fvar (xf 14)) [([], alt1L), ([binderNameOf (hyg "n" 22)], alt2L)]

/-- The erasure of `add.match_1`'s value. -/
def matchVL : LBTerm :=
  .lambda (binderNameOf `motive) (_root_.abstract (xf 13) (.lambda (binderNameOf (hyg "m" 8))
    (_root_.abstract (xf 14) (.lambda (binderNameOf `h_1) (_root_.abstract (xf 15)
      (.lambda (binderNameOf `h_2) (_root_.abstract (xf 16) caseM)))))))

/-! ## `add._f` -/

/-- The erasures of the alternatives. -/
def h1L : LBTerm :=
  .lambda (binderNameOf `_) (_root_.abstract (xf 18)
    (.lambda (binderNameOf (hyg "x" 23)) (_root_.abstract (xf 19) (.fvar (xf 10)))))
def h2L : LBTerm :=
  .lambda (binderNameOf `k) (_root_.abstract (xf 20)
    (.lambda (binderNameOf (hyg "x" 23)) (_root_.abstract (xf 21)
      (.app sL (.proj projPP (.fvar (xf 21)))))))

/-- The erasure of `add._f`'s body. -/
def fBL : LBTerm :=
  .app (.app (.app (.app (.app (.const (toKername `add.match_1)) .box) (.fvar (xf 11))) h1L) h2L)
    (.fvar (xf 12))

/-- The erasure of `add._f`'s value. -/
def fVL : LBTerm :=
  .lambda (binderNameOf `n) (_root_.abstract (xf 10) (.lambda (binderNameOf `m)
    (_root_.abstract (xf 11) (.lambda (binderNameOf `f) (_root_.abstract (xf 12) fBL)))))

/-! ## `add` and the term -/

/-- The erasure of `add`'s body. -/
def aBL : LBTerm :=
  .app (.app (.app (.const (toKername `N.brecOn)) .box) (.fvar (xf 1)))
    (.app (.const (toKername `add._f)) (.fvar (xf 0)))

/-- The erasure of `add`'s value. -/
def addVL : LBTerm :=
  .lambda (binderNameOf `n) (_root_.abstract (xf 0) (.lambda (binderNameOf `m)
    (_root_.abstract (xf 1) aBL)))

/-! ## The run on NV-S -/

/-- The constants `#erase` marks for inlining on NV-S: the `@[inline]` definitions it erases,
the last first. -/
def inl0 : List Kername := [toKername `Unit.unit, toKername `add.match_1]

/-- The program `#erase` emits for NV-S. -/
def p0 : Program :=
  .untyped [(toKername `add, .constantDecl ⟨some addVL⟩),
    (toKername `add._f, .constantDecl ⟨some fVL⟩),
    (toKername `add.match_1, .constantDecl ⟨some matchVL⟩),
    (toKername `Unit.unit, .constantDecl ⟨some unitL⟩),
    (toKername `N.brecOn, .constantDecl ⟨some brecOnVL⟩),
    (toKername `N.brecOn.go, .constantDecl ⟨some goVL⟩),
    (mutualBlockKername [`PUnit], .inductiveDecl ⟨.finite, 0, [bodyPU]⟩),
    (mutualBlockKername [`N], .inductiveDecl ⟨.finite, 0, [bodyN]⟩),
    (mutualBlockKername [`PProd], .inductiveDecl ⟨.finite, 2, [bodyPP]⟩)] (some eL)

/-- The pure path on NV-S's closure returns `p0` and `inl0`. Reference: `erase`
(`MR E/ErasureFunction.v:989`) and `erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem hpure : erasePure view cfg D e = .ok (p0, inl0) := by krfl

/-- `#erase`'s entry point on NV-S returns `p0` and `inl0`. Reference: the hypotheses
`erase … = t'` and `erase_global_deps … = Σ'` of `erase_correct`
(`MR E/ErasureFunctionProperties.v:657`). -/
theorem hrun : eraseEntry view cfg e = pure (p0, inl0) := by
  simp only [eraseEntry, route, hcollect, hpure]

end EraseProof.Test.NVS
