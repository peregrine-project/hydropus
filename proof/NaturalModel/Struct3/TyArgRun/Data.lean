import EraseProof.Test.NVSRun

/-!
# A type-valued variable in argument position: the program

    inductive B | f | t
    #erase ((fun (α : Type) => (fun (_ : Type) (y : B) => y) α B.t) B : B) config {nat := .peano}

The closure `D` (3 constants) and the term `e` are printed with `repr` from Lean's environment
after elaborating the source as `#erase` does (generator `LcnfProof/wip/VDEC-STRUCT-tyarg-gen.lean.txt`).
-/

open Lean Erasure

namespace NaturalModel.Struct3.TyArgRun

open EraseProof.Test

def c_B_t : ConstructorVal := { toConstantVal := { name := `B.t, levelParams := [], type := Lean.Expr.const `B [] }, induct := `B, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }
def c_B_f : ConstructorVal := { toConstantVal := { name := `B.f, levelParams := [], type := Lean.Expr.const `B [] }, induct := `B, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
def c_B : InductiveVal := { toConstantVal := { name := `B, levelParams := [], type := Lean.Expr.sort (Lean.Level.succ (Lean.Level.zero)) }, numParams := 0, numIndices := 0, all := [`B], ctors := [`B.f, `B.t], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
def D : List ConstantInfo := [.ctorInfo c_B_t, .ctorInfo c_B_f, .inductInfo c_B]
def e : Expr := Lean.Expr.app (Lean.Expr.lam `α (Lean.Expr.sort (Lean.Level.succ (Lean.Level.zero))) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.lam (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 1887437317) "_hygCtx") "_hyg") 17) (Lean.Expr.sort (Lean.Level.succ (Lean.Level.zero))) (Lean.Expr.lam `y (Lean.Expr.const `B []) (Lean.Expr.bvar 0) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.Expr.bvar 0)) (Lean.Expr.const `B.t [])) (Lean.BinderInfo.default)) (Lean.Expr.const `B [])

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

end NaturalModel.Struct3.TyArgRun
