import EraseProof.Test.NVSRun

/-!
# `MixRecRun`'s program over Lean's `Bool`

    #erase (@Bool.casesOn (fun _ => Bool) (@Bool.rec (fun _ => Bool) true false true) true false : Bool)
      config {nat := .peano}

The closure `D` (5 constants) and the term `e` are printed with `repr` from Lean's environment
after elaborating the source as `#erase` does (generator `LcnfProof/wip/VDEC-STRUCT-boolmix-gen.lean.txt`).
`#erase` declares `Bool` and emits a `case` on the `recFix` encoding of `Bool.rec`; its value is
`construct (Bool, 0) 1` (`LcnfProof/wip/VDEC-STRUCT-boolmix-gen.out.txt`).
-/

open Lean Erasure

namespace NaturalModel.Struct3.BoolMixRun

open EraseProof.Test

def c_Bool_true : ConstructorVal := { toConstantVal := { name := `Bool.true, levelParams := [], type := Lean.Expr.const `Bool [] }, induct := `Bool, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }
def c_Bool_false : ConstructorVal := { toConstantVal := { name := `Bool.false, levelParams := [], type := Lean.Expr.const `Bool [] }, induct := `Bool, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
def c_Bool : InductiveVal := { toConstantVal := { name := `Bool, levelParams := [], type := Lean.Expr.sort (Lean.Level.succ (Lean.Level.zero)) }, numParams := 0, numIndices := 0, all := [`Bool], ctors := [`Bool.false, `Bool.true], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
def c_Bool_rec : RecursorVal := { toConstantVal := { name := `Bool.rec, levelParams := [`u], type := Lean.Expr.forallE `motive (Lean.Expr.forallE `t (Lean.Expr.const `Bool []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.forallE `false (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Bool.false [])) (Lean.Expr.forallE `true (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.true [])) (Lean.Expr.forallE `t (Lean.Expr.const `Bool []) (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit) }, all := [`Bool], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2, rules := [{ ctor := `Bool.false, nfields := 0, rhs := Lean.Expr.lam `motive (Lean.Expr.forallE `t (Lean.Expr.const `Bool []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.lam `false (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Bool.false [])) (Lean.Expr.lam `true (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.true [])) (Lean.Expr.bvar 1) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default) }, { ctor := `Bool.true, nfields := 0, rhs := Lean.Expr.lam `motive (Lean.Expr.forallE `t (Lean.Expr.const `Bool []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.lam `false (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Bool.false [])) (Lean.Expr.lam `true (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.true [])) (Lean.Expr.bvar 0) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default) }], k := false, isUnsafe := false }
def c_Bool_casesOn : DefinitionVal := { toConstantVal := { name := `Bool.casesOn, levelParams := [`u], type := Lean.Expr.forallE `motive (Lean.Expr.forallE `t (Lean.Expr.const `Bool []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.forallE `t (Lean.Expr.const `Bool []) (Lean.Expr.forallE `false (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.false [])) (Lean.Expr.forallE `true (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Bool.true [])) (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 2)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit) }, value := Lean.Expr.lam `motive (Lean.Expr.forallE `t (Lean.Expr.const `Bool []) (Lean.Expr.sort (Lean.Level.param `u)) (Lean.BinderInfo.default)) (Lean.Expr.lam `t (Lean.Expr.const `Bool []) (Lean.Expr.lam `false (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.false [])) (Lean.Expr.lam `true (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Bool.true [])) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `Bool.rec [Lean.Level.param `u]) (Lean.Expr.bvar 3)) (Lean.Expr.bvar 1)) (Lean.Expr.bvar 0)) (Lean.Expr.bvar 2)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.default)) (Lean.BinderInfo.implicit), hints := Lean.ReducibilityHints.abbrev, safety := Lean.DefinitionSafety.safe, all := [`Bool.casesOn] }
def D : List ConstantInfo := [.ctorInfo c_Bool_true, .ctorInfo c_Bool_false, .inductInfo c_Bool, .recInfo c_Bool_rec, .defnInfo c_Bool_casesOn]
def e : Expr := Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `Bool.casesOn [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.lam (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 3692288595) "_hygCtx") "_hyg") 11) (Lean.Expr.const `Bool []) (Lean.Expr.const `Bool []) (Lean.BinderInfo.default))) (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `Bool.rec [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.lam (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 3692288595) "_hygCtx") "_hyg") 21) (Lean.Expr.const `Bool []) (Lean.Expr.const `Bool []) (Lean.BinderInfo.default))) (Lean.Expr.const `Bool.true [])) (Lean.Expr.const `Bool.false [])) (Lean.Expr.const `Bool.true []))) (Lean.Expr.const `Bool.true [])) (Lean.Expr.const `Bool.false [])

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

/-- The λ□ name `#erase` gives `Bool`. -/
def iidBool : InductiveId := ⟨mutualBlockKername [`Bool], 0⟩

end NaturalModel.Struct3.BoolMixRun
