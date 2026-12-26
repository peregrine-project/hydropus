import EraseProof.Test.NVSRun

/-!
# A structure projection: the program

    inductive B | f | t
    structure PB where
      a : B
      b : B
    #erase (PB.b (PB.mk B.f B.t) : B) config {nat := .peano}

The closure `D` (7 constants) and the term `e` are printed with `repr` from Lean's environment
after elaborating the source as `#erase` does (generator `LcnfProof/wip/VDEC-STRUCT-pb-gen.lean.txt`).
-/

open Lean Erasure

namespace NaturalModel.Struct3.PBRun

open EraseProof.Test

def c_B_t : ConstructorVal := { toConstantVal := { name := `B.t, levelParams := [], type := Lean.Expr.const `B [] }, induct := `B, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }
def c_B_f : ConstructorVal := { toConstantVal := { name := `B.f, levelParams := [], type := Lean.Expr.const `B [] }, induct := `B, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
def c_B : InductiveVal := { toConstantVal := { name := `B, levelParams := [], type := Lean.Expr.sort (Lean.Level.succ (Lean.Level.zero)) }, numParams := 0, numIndices := 0, all := [`B], ctors := [`B.f, `B.t], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
def c_PB_mk : ConstructorVal := { toConstantVal := { name := `PB.mk, levelParams := [], type := Lean.Expr.forallE `a (Lean.Expr.const `B []) (Lean.Expr.forallE `b (Lean.Expr.const `B []) (Lean.Expr.const `PB []) (Lean.BinderInfo.default)) (Lean.BinderInfo.default) }, induct := `PB, cidx := 0, numParams := 0, numFields := 2, isUnsafe := false }
def c_PB_rec : RecursorVal := { toConstantVal := { name := `PB.rec, levelParams := [`u], type := Lean.Expr.forallE `motive (Lean.Expr.forallE `t (Lean.Expr.const `PB []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.forallE `mk (Lean.Expr.forallE `a (Lean.Expr.const `B []) (Lean.Expr.forallE `b (Lean.Expr.const `B []) (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `PB.mk []) (Lean.Expr.bvar 1)) (Lean.Expr.bvar 0))) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.Expr.forallE `t (Lean.Expr.const `PB []) (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 0)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit) }, all := [`PB], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1, rules := [{ ctor := `PB.mk, nfields := 2, rhs := Lean.Expr.lam `motive (Lean.Expr.forallE `t (Lean.Expr.const `PB []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.lam `mk (Lean.Expr.forallE `a (Lean.Expr.const `B []) (Lean.Expr.forallE `b (Lean.Expr.const `B []) (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `PB.mk []) (Lean.Expr.bvar 1)) (Lean.Expr.bvar 0))) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.Expr.lam `a (Lean.Expr.const `B []) (Lean.Expr.lam `b (Lean.Expr.const `B []) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 1)) (Lean.Expr.bvar 0)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default) }], k := false, isUnsafe := false }
def c_PB : InductiveVal := { toConstantVal := { name := `PB, levelParams := [], type := Lean.Expr.sort (Lean.Level.succ (Lean.Level.zero)) }, numParams := 0, numIndices := 0, all := [`PB], ctors := [`PB.mk], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
def c_PB_b : DefinitionVal := { toConstantVal := { name := `PB.b, levelParams := [], type := Lean.Expr.forallE `self (Lean.Expr.const `PB []) (Lean.Expr.const `B []) (Lean.BinderInfo.default) }, value := Lean.Expr.lam `self (Lean.Expr.const `PB []) (Lean.Expr.proj `PB 1 (Lean.Expr.bvar 0)) (Lean.BinderInfo.default), hints := Lean.ReducibilityHints.abbrev, safety := Lean.DefinitionSafety.safe, all := [`PB.b] }
def D : List ConstantInfo := [.ctorInfo c_B_t, .ctorInfo c_B_f, .inductInfo c_B, .ctorInfo c_PB_mk, .recInfo c_PB_rec, .inductInfo c_PB, .defnInfo c_PB_b]
def e : Expr := Lean.Expr.app (Lean.Expr.const `PB.b []) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `PB.mk []) (Lean.Expr.const `B.f [])) (Lean.Expr.const `B.t []))

/-- The view `#erase` reads, over the closure. -/
def view : EnvView where
  find? := findConst D
  isExtern _ := false
  inlineAttr? _ := none
  implementedBy? _ := none

/-- The configuration `nat := .peano`. -/
def cfg : ErasureConfig := { nat := .peano }

/-- The fragment test accepts `e` and returns the closure `D`, by kernel evaluation. -/
theorem hcollect : collectDeps view cfg e = .ok D := rfl

end NaturalModel.Struct3.PBRun
