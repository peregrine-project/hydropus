import Middle.Inline.Hyd.Fast.Big
import Middle.Inline.Spec.Example

/-!
# Tests of the class of the back end, and of the reasons of a refusal

Run from `proof/Middle` after `lake build Middle.Inline.Hyd.Fast.Big Middle.Inline.Spec.Example`: `lake env lean ../../tests/usage/ClassWhy.lean`. Small λpure
programs at the bounds of the class (`Middle/Inline/Big/Class.lean`). For each: `classB`, the gate, and the reasons of `classWhy`. The class and the gate must
agree here, and a program outside the class must have the expected reason.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.PassB (mkDecl letV mainName)
open Middle.Inline.Big Middle.Inline.Hyd
open Middle.Inline.Spec.Example (v)

namespace ClassWhyTest

/-- `main` builds an object with the number `i` and `n` fields, and returns 7. -/
def wide (i n : Nat) : Array (Decl .impure) :=
  #[mkDecl mainName ([]) (letV (v 0) (.lit (.nat 7)) (letV (v 1) (.ctor ⟨`T.mk, i, n, 0, 0⟩ (Array.replicate n (.fvar (v 0)))) (.return (v 0))))]

def lit (n : Nat) : Array (Decl .impure) := #[mkDecl mainName ([]) (letV (v 0) (.lit (.nat n)) (.return (v 0)))]

/-- `main := f 7`, with the declarations `ds`. -/
def call (f : Name) (ds : List (Decl .impure)) : Array (Decl .impure) :=
  (mkDecl mainName ([]) (letV (v 0) (.lit (.nat 7)) (letV (v 1) (.fap f #[.fvar (v 0)]) (.return (v 1)))) :: ds).toArray

def ident (f : Name) : Decl .impure := mkDecl f ([v 0]) (.return (v 0))

/-- `want`: a part of the reason; `none`: the program is of the class. -/
def check (title : String) (ds : Array (Decl .impure)) (want : Option String) : IO Unit := do
  let c := classB true ds
  let g := Middle.Inline.Tag.rcCheckB .br ds
  let why := "; ".intercalate (classWhy true ds)
  let good := match want with
    | none => c && g && why.isEmpty
    | some w => !c && !g && (why.splitOn w).length == 2
  IO.println s!"{title}: class {c}, gate {g}{if why.isEmpty then "" else s!": {(why.take 160).toString}"}"
  unless good do throw <| IO.userError s!"{title}: expected {want}"

#eval check "255 fields" (wide 0 255) none
#eval check "256 fields" (wide 0 256) (some "`T.mk` has 256 fields")
#eval check "constructor 244" (wide 244 1) none
#eval check "constructor 245" (wide 245 1) (some "`T.mk` has the number 245")
#eval check "2^63 - 1" (lit (2 ^ 63 - 1)) none
#eval check "2^63" (lit (2 ^ 63)) (some "a literal of 2^63 or more")
#eval check "a function" (call `f (List.replicate 1 (ident `f))) none
#eval check "no function" (call `f List.nil) (some "no function for `f`")
#eval check "a function twice" (call `f (List.replicate 2 (ident `f))) (some "two functions have the same name")
#eval check "no main" #[ident `f] (some "without parameters")

end ClassWhyTest
