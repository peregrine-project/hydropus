import EraseProof.Test.NVSRun

/-!
# A projection of a structure with a parameter: the program

    inductive B | f | t
    structure DB (p : Prop) where
      d : B
    #erase (DB.d (DB.mk (p := ∀ q : Prop, q) B.t) : B) config {nat := .peano}

The closure `D` (7 constants) and the term `e` are printed with `repr` from Lean's environment
after elaborating the source as `#erase` does (generator `LcnfProof/wip/VDEC-STRUCT-db-gen.lean.txt`).
-/

open Lean Erasure

namespace NaturalModel.Struct3.DBRun

open EraseProof.Test

def c_B_t : ConstructorVal := { toConstantVal := { name := `B.t, levelParams := [], type := Lean.Expr.const `B [] }, induct := `B, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }
def c_B_f : ConstructorVal := { toConstantVal := { name := `B.f, levelParams := [], type := Lean.Expr.const `B [] }, induct := `B, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
def c_B : InductiveVal := { toConstantVal := { name := `B, levelParams := [], type := Lean.Expr.sort (Lean.Level.succ (Lean.Level.zero)) }, numParams := 0, numIndices := 0, all := [`B], ctors := [`B.f, `B.t], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
def c_DB_mk : ConstructorVal := { toConstantVal := { name := `DB.mk, levelParams := [], type := Lean.Expr.forallE `p (Lean.Expr.sort (Lean.Level.zero)) (Lean.Expr.forallE `d (Lean.Expr.const `B []) (Lean.Expr.app (Lean.Expr.const `DB []) (Lean.Expr.bvar 1)) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit) }, induct := `DB, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false }
def c_DB_rec : RecursorVal := { toConstantVal := { name := `DB.rec, levelParams := [`u], type := Lean.Expr.forallE `p (Lean.Expr.sort (Lean.Level.zero)) (Lean.Expr.forallE `motive (Lean.Expr.forallE `t (Lean.Expr.app (Lean.Expr.const `DB []) (Lean.Expr.bvar 0)) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.forallE `mk (Lean.Expr.forallE `d (Lean.Expr.const `B []) (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `DB.mk []) (Lean.Expr.bvar 2)) (Lean.Expr.bvar 0))) (Lean.BinderInfo.default)) (Lean.Expr.forallE `t (Lean.Expr.app (Lean.Expr.const `DB []) (Lean.Expr.bvar 2)) (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 0)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit)) (Lean.BinderInfo.implicit) }, all := [`DB], numParams := 1, numIndices := 0, numMotives := 1, numMinors := 1, rules := [{ ctor := `DB.mk, nfields := 1, rhs := Lean.Expr.lam `p (Lean.Expr.sort (Lean.Level.zero)) (Lean.Expr.lam `motive (Lean.Expr.forallE `t (Lean.Expr.app (Lean.Expr.const `DB []) (Lean.Expr.bvar 0)) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.lam `mk (Lean.Expr.forallE `d (Lean.Expr.const `B []) (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `DB.mk []) (Lean.Expr.bvar 2)) (Lean.Expr.bvar 0))) (Lean.BinderInfo.default)) (Lean.Expr.lam `d (Lean.Expr.const `B []) (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 0)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default) }], k := false, isUnsafe := false }
def c_DB : InductiveVal := { toConstantVal := { name := `DB, levelParams := [], type := Lean.Expr.forallE `p (Lean.Expr.sort (Lean.Level.zero)) (Lean.Expr.sort (Lean.Level.succ (Lean.Level.zero))) (Lean.BinderInfo.default) }, numParams := 1, numIndices := 0, all := [`DB], ctors := [`DB.mk], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
def c_DB_d : DefinitionVal := { toConstantVal := { name := `DB.d, levelParams := [], type := Lean.Expr.forallE `p (Lean.Expr.sort (Lean.Level.zero)) (Lean.Expr.forallE `self (Lean.Expr.app (Lean.Expr.const `DB []) (Lean.Expr.bvar 0)) (Lean.Expr.const `B []) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit) }, value := Lean.Expr.lam `p (Lean.Expr.sort (Lean.Level.zero)) (Lean.Expr.lam `self (Lean.Expr.app (Lean.Expr.const `DB []) (Lean.Expr.bvar 0)) (Lean.Expr.proj `DB 0 (Lean.Expr.bvar 0)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default), hints := Lean.ReducibilityHints.abbrev, safety := Lean.DefinitionSafety.safe, all := [`DB.d] }
def D : List ConstantInfo := [.ctorInfo c_B_t, .ctorInfo c_B_f, .inductInfo c_B, .ctorInfo c_DB_mk, .recInfo c_DB_rec, .inductInfo c_DB, .defnInfo c_DB_d]
def e : Expr := Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `DB.d []) (Lean.Expr.forallE `q (Lean.Expr.sort (Lean.Level.zero)) (Lean.Expr.bvar 0) (Lean.BinderInfo.default))) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `DB.mk []) (Lean.Expr.forallE `q (Lean.Expr.sort (Lean.Level.zero)) (Lean.Expr.bvar 0) (Lean.BinderInfo.default))) (Lean.Expr.const `B.t []))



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

end NaturalModel.Struct3.DBRun
