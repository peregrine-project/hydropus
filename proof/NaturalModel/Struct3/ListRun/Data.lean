import EraseProof.Test.NVLRun

/-!
# NV-LB: a recursor with a parameter, the program

    inductive B | f | t
    #erase (List.rec (motive := fun _ => B) B.t (fun (_a : B) (_t : List B) (ih : B) => ih) [B.f] : B)
      config {nat := .peano}     -- evaluates to B.t

`B` is NV-1's; `List` is `Init`'s. The declarations of `List`, `List.nil`, `List.cons`, `List.rec`
are Lean v4.36.0's, printed with `repr` from the environment (the generator is
`LcnfProof/wip/VDEC-STRUCT-listgen.lean.txt`). Newest first: `P = [List.rec, List.cons, List.nil,
List, B.rec, B.f, B.t, B]`; the term `e`; the view (`P` as a list, no attributes); the
configuration `nat := .peano`.
-/

open Lean Erasure

namespace NaturalModel.Struct3.ListRun

open EraseProof.Test
open EraseProof.Test.NV1 (tB cF cT B_ind Bf_ctor Bt_ctor B_rec)

def List_ind : InductiveVal :=
  { name := `List, levelParams := [`u], type := (Lean.Expr.forallE `α (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u))) (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u))) (Lean.BinderInfo.default)),
    numParams := 1, numIndices := 0, all := [`List], ctors := [`List.nil, `List.cons],
    numNested := 0, isRec := true, isUnsafe := false, isReflexive := false }

def Nil_ctor : ConstructorVal :=
  { name := `List.nil, levelParams := [`u], type := (Lean.Expr.forallE `α (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u))) (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 0)) (Lean.BinderInfo.implicit)),
    induct := `List, cidx := 0, numParams := 1, numFields := 0,
    isUnsafe := false }

def Cons_ctor : ConstructorVal :=
  { name := `List.cons, levelParams := [`u], type := (Lean.Expr.forallE `α (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u))) (Lean.Expr.forallE `head (Lean.Expr.bvar 0) (Lean.Expr.forallE `tail (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 1)) (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 2)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit)),
    induct := `List, cidx := 1, numParams := 1, numFields := 2,
    isUnsafe := false }

def List_rec : RecursorVal :=
  { name := `List.rec, levelParams := [`u_1, `u], type := (Lean.Expr.forallE `α (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u))) (Lean.Expr.forallE `motive (Lean.Expr.forallE `t (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 0)) (Lean.Expr.sort (Lean.Level.param `u_1)) (Lean.BinderInfo.default)) (Lean.Expr.forallE `nil (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.param `u]) (Lean.Expr.bvar 1))) (Lean.Expr.forallE `cons (Lean.Expr.forallE `head (Lean.Expr.bvar 2) (Lean.Expr.forallE `tail (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 3)) (Lean.Expr.forallE `tail_ih (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0)) (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.param `u]) (Lean.Expr.bvar 5)) (Lean.Expr.bvar 2)) (Lean.Expr.bvar 1))) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.Expr.forallE `t (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 3)) (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit)) (Lean.BinderInfo.implicit)),
    all := [`List], numParams := 1, numIndices := 0, numMotives := 1,
    numMinors := 2, rules := [{ ctor := `List.nil, nfields := 0, rhs := (Lean.Expr.lam `α (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u))) (Lean.Expr.lam `motive (Lean.Expr.forallE `t (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 0)) (Lean.Expr.sort (Lean.Level.param `u_1)) (Lean.BinderInfo.default)) (Lean.Expr.lam `nil (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.param `u]) (Lean.Expr.bvar 1))) (Lean.Expr.lam `cons (Lean.Expr.forallE `head (Lean.Expr.bvar 2) (Lean.Expr.forallE `tail (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 3)) (Lean.Expr.forallE `tail_ih (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0)) (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.param `u]) (Lean.Expr.bvar 5)) (Lean.Expr.bvar 2)) (Lean.Expr.bvar 1))) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.Expr.bvar 1) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) }, { ctor := `List.cons, nfields := 2, rhs := (Lean.Expr.lam `α (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u))) (Lean.Expr.lam `motive (Lean.Expr.forallE `t (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 0)) (Lean.Expr.sort (Lean.Level.param `u_1)) (Lean.BinderInfo.default)) (Lean.Expr.lam `nil (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.param `u]) (Lean.Expr.bvar 1))) (Lean.Expr.lam `cons (Lean.Expr.forallE `head (Lean.Expr.bvar 2) (Lean.Expr.forallE `tail (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 3)) (Lean.Expr.forallE `tail_ih (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0)) (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.param `u]) (Lean.Expr.bvar 5)) (Lean.Expr.bvar 2)) (Lean.Expr.bvar 1))) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.Expr.lam `head (Lean.Expr.bvar 3) (Lean.Expr.lam `tail (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 4)) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 1)) (Lean.Expr.bvar 0)) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `List.rec [Lean.Level.param `u_1, Lean.Level.param `u]) (Lean.Expr.bvar 5)) (Lean.Expr.bvar 4)) (Lean.Expr.bvar 3)) (Lean.Expr.bvar 2)) (Lean.Expr.bvar 0))) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) }],
    k := false, isUnsafe := false }

/-- The program, newest first. -/
def P : List ConstantInfo :=
  [.recInfo List_rec, .ctorInfo Cons_ctor, .ctorInfo Nil_ctor, .inductInfo List_ind,
    .recInfo B_rec, .ctorInfo Bf_ctor, .ctorInfo Bt_ctor, .inductInfo B_ind]

/-- `List B`. -/
def tLB : Expr := .app (.const `List [.zero]) tB
/-- The motive `fun _ => B`. -/
def motL : Expr := .lam `x tLB tB .default
/-- The minor premise of `List.cons`, `fun _a _t ih => ih`. -/
def minC : Expr := .lam `_a tB (.lam `_t tLB (.lam `ih tB (.bvar 0) .default) .default) .default
/-- The major `[B.f]`. -/
def mj : Expr := mkAppN (.const `List.cons [.zero]) #[tB, cF, .app (.const `List.nil [.zero]) tB]

/-- The erased term `@List.rec.{1, 0} B (fun _ => B) B.t (fun _a _t ih => ih) [B.f]`. -/
def e : Expr := mkAppN (.const `List.rec [.succ .zero, .zero]) #[tB, motL, cT, minC, mj]

/-- The view `#erase` reads: `P` as a list, no attributes. -/
def view : EnvView where
  find? := findConst P
  isExtern _ := false
  inlineAttr? _ := none
  implementedBy? _ := none

/-- The configuration `nat := .peano`. -/
def cfg : ErasureConfig := { nat := .peano }

/-- The closure of `e`, in the order the fragment test returns it. -/
def D : List ConstantInfo :=
  [.ctorInfo Bt_ctor, .ctorInfo Bf_ctor, .inductInfo B_ind, .ctorInfo Cons_ctor, .ctorInfo Nil_ctor,
    .inductInfo List_ind, .recInfo List_rec]

/-- The fragment test accepts `e` and returns the closure `D`, by kernel evaluation. -/
theorem hcollect : collectDeps view cfg e = .ok D := rfl

end NaturalModel.Struct3.ListRun
