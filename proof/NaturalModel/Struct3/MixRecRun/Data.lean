import EraseProof.Test.NVSRun

/-!
# A recursor reached directly and through `casesOn`: the program

    inductive B | f | t
    #erase (B.casesOn (motive := fun _ => B) (B.rec (motive := fun _ => B) B.t B.f B.t) B.t B.f : B)
      config {nat := .peano}

The closure `D` (5 constants) and the term `e` are printed with `repr` from Lean's environment
after elaborating the source as `#erase` does (generator `LcnfProof/wip/VDEC-STRUCT-mixrec-gen.lean.txt`).
-/

open Lean Erasure

namespace NaturalModel.Struct3.MixRecRun

open EraseProof.Test

def c_B_t : ConstructorVal := { toConstantVal := { name := `B.t, levelParams := [], type := Lean.Expr.const `B [] }, induct := `B, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }
def c_B_f : ConstructorVal := { toConstantVal := { name := `B.f, levelParams := [], type := Lean.Expr.const `B [] }, induct := `B, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
def c_B : InductiveVal := { toConstantVal := { name := `B, levelParams := [], type := Lean.Expr.sort (Lean.Level.succ (Lean.Level.zero)) }, numParams := 0, numIndices := 0, all := [`B], ctors := [`B.f, `B.t], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
def c_B_rec : RecursorVal := { toConstantVal := { name := `B.rec, levelParams := [`u], type := Lean.Expr.forallE `motive (Lean.Expr.forallE `t (Lean.Expr.const `B []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.forallE `f (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `B.f [])) (Lean.Expr.forallE `t (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `B.t [])) (Lean.Expr.forallE `t (Lean.Expr.const `B []) (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit) }, all := [`B], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2, rules := [{ ctor := `B.f, nfields := 0, rhs := Lean.Expr.lam `motive (Lean.Expr.forallE `t (Lean.Expr.const `B []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.lam `f (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `B.f [])) (Lean.Expr.lam `t (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `B.t [])) (Lean.Expr.bvar 1) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default) }, { ctor := `B.t, nfields := 0, rhs := Lean.Expr.lam `motive (Lean.Expr.forallE `t (Lean.Expr.const `B []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.lam `f (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `B.f [])) (Lean.Expr.lam `t (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `B.t [])) (Lean.Expr.bvar 0) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default) }], k := false, isUnsafe := false }
def c_B_casesOn : DefinitionVal := { toConstantVal := { name := `B.casesOn, levelParams := [`u], type := Lean.Expr.forallE `motive (Lean.Expr.forallE `t (Lean.Expr.const `B []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.forallE `t (Lean.Expr.const `B []) (Lean.Expr.forallE `f (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `B.f [])) (Lean.Expr.forallE `t (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `B.t [])) (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 2)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit) }, value := Lean.Expr.lam `motive (Lean.Expr.forallE `t (Lean.Expr.const `B []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.lam `t (Lean.Expr.const `B []) (Lean.Expr.lam `f (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `B.f [])) (Lean.Expr.lam `t (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `B.t [])) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `B.rec [Lean.Level.param `u]) (Lean.Expr.bvar 3)) (Lean.Expr.bvar 1)) (Lean.Expr.bvar 0)) (Lean.Expr.bvar 2)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit), hints := Lean.ReducibilityHints.abbrev, safety := Lean.DefinitionSafety.safe, all := [`B.casesOn] }
def D : List ConstantInfo := [.ctorInfo c_B_t, .ctorInfo c_B_f, .inductInfo c_B, .recInfo c_B_rec, .defnInfo c_B_casesOn]
def e : Expr := Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `B.casesOn [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.lam (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 1087971716) "_hygCtx") "_hyg") 9) (Lean.Expr.const `B []) (Lean.Expr.const `B []) (Lean.BinderInfo.default))) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `B.rec [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.lam (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 1087971716) "_hygCtx") "_hyg") 17) (Lean.Expr.const `B []) (Lean.Expr.const `B []) (Lean.BinderInfo.default))) (Lean.Expr.const `B.t [])) (Lean.Expr.const `B.f [])) (Lean.Expr.const `B.t []))) (Lean.Expr.const `B.t [])) (Lean.Expr.const `B.f [])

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

end NaturalModel.Struct3.MixRecRun
