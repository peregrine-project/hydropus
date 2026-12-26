import Middle.Glob.Sim
import EraseProof.Test.Run

/-!
# Non-vacuity of `globDs`: a program with a selected constant

`dsX`: a constant `C := S Z` (one allocating constructor), a function `F x := (x, C)`, and the entry
`main := F Z`. The pass selects `C` (`kOf dsX = [C]`); in `globDs dsX`, `F` takes the leading
parameter `gOf C`, the use `fap C []` is the copy of that parameter, and the entry evaluates `C`
once before its body. Both programs evaluate the entry to `(Z, S Z)` (kernel runs), and
`globDs_evalDecl` relates the two results. `dsY` adds a declaration that reads no constant and
is translated without the leading parameter.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Glob.Example

open LcnfProof.Impure
open LcnfProof.PassB (mkDecl letV mainName progOfDecls)

def cI (c n : Nat) : CtorInfo := { name := `T, cidx := c, size := n, usize := 0, ssize := 0 }

def v (s : String) : FVarId := ⟨.str .anonymous s⟩

def dC : Decl .impure :=
  mkDecl `C [] (letV (v "a") (.ctor (cI 0 0) #[]) (letV (v "b") (.ctor (cI 1 1) #[.fvar (v "a")])
    (.return (v "b"))))

def dF : Decl .impure :=
  mkDecl `F [v "x"] (letV (v "y") (.fap `C #[]) (letV (v "r") (.ctor (cI 2 2)
    #[.fvar (v "x"), .fvar (v "y")]) (.return (v "r"))))

def dM : Decl .impure :=
  mkDecl mainName [] (letV (v "z") (.ctor (cI 0 0) #[]) (letV (v "q") (.fap `F #[.fvar (v "z")])
    (.return (v "q"))))

def dsX : Array (Decl .impure) := #[dC, dF, dM]

/-- The value `(Z, S Z)`. -/
def resX : IVal :=
  .ctor (cI 2 2) [.ctor (cI 0 0) [] [], .ctor (cI 1 1) [.ctor (cI 0 0) [] []] []] []

theorem okB_dsX : okB dsX = true := by decide +kernel

theorem kOf_dsX : kOf dsX = [`C] := by decide +kernel

theorem src_dsX : evalDecl (progOfDecls dsX) 20 mainName = .ok resX := by krfl

theorem tgt_dsX : evalDecl (progOfDecls (globDs dsX)) 20 mainName = .ok resX := by krfl

/-- The translated `F` has the leading parameter. -/
theorem arity_F : (progOfDecls (globDs dsX)).arity? `F = some 2 := by krfl

/-- `globDs_evalDecl` on the instance. -/
theorem glob_dsX : ∃ m w', evalDecl (progOfDecls (globDs dsX)) m mainName = .ok w' ∧
    GRel dsX resX w' :=
  globDs_evalDecl src_dsX

/-! ## A declaration that reads no constant keeps its parameters

`dsY`: `dsX` with `H x := (x, x)` called by the entry on the result of `F`. `H` reaches no
constant, so it is not in `eOf dsY` and keeps its one parameter; `F` gets the leading parameter. -/

def dH : Decl .impure :=
  mkDecl `H [v "x"] (letV (v "r") (.ctor (cI 2 2) #[.fvar (v "x"), .fvar (v "x")]) (.return (v "r")))

def dMY : Decl .impure :=
  mkDecl mainName [] (letV (v "z") (.ctor (cI 0 0) #[]) (letV (v "q") (.fap `F #[.fvar (v "z")])
    (letV (v "s") (.fap `H #[.fvar (v "q")]) (.return (v "s")))))

def dsY : Array (Decl .impure) := #[dC, dF, dH, dMY]

theorem kOf_dsY : kOf dsY = [`C] := by decide +kernel

theorem eOf_dsY : eOf dsY = [`F] := by decide +kernel

theorem arity_FY : (progOfDecls (globDs dsY)).arity? `F = some 2 := by krfl

theorem arity_HY : (progOfDecls (globDs dsY)).arity? `H = some 1 := by krfl

/-- The value `((Z, S Z), (Z, S Z))`. -/
def resY : IVal := .ctor (cI 2 2) [resX, resX] []

theorem src_dsY : evalDecl (progOfDecls dsY) 20 mainName = .ok resY := by krfl

theorem tgt_dsY : evalDecl (progOfDecls (globDs dsY)) 20 mainName = .ok resY := by krfl

theorem glob_dsY : ∃ m w', evalDecl (progOfDecls (globDs dsY)) m mainName = .ok w' ∧
    GRel dsY resY w' :=
  globDs_evalDecl src_dsY

end Middle.Glob.Example
