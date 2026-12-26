import Hydropus.Backend

/-!
# Test: what is not written, and what clang does not accept

Run from `proof/Middle` after `lake build hydropus`: `lake env lean ../../tests/usage/PrintTest.lean`. The modules are made by hand; the compiler
makes none of the bad ones.

* A module that calls or defines a function whose name begins with `llvm.` is refused before a text is written (`printableB`).
* A module that uses a value before its definition is `printableB`, since the readers do not ask for dominance. LLVM's verifier refuses it,
  so `clang` must be called with the verifier.
-/

open PureVeir.Compiler Hydropus

/-- A module with the function `f : i64 → i64` with the operations `ops` and the result `r`. -/
def module (f : String) (ops : Array MOp) : MModule :=
  { funcs := [{ name := f, params := [.i 64], ret := .i 64,
                blocks := [{ label := "entry", args := [("a", .i 64)], ops, term := .ret ("r", .i 64) }] }] }

def codeOf (m : MModule) : Code := ⟨m.print, .pure (some m), fun _ => .number⟩

def add (r x y : String) : MOp := .binop r "add" (.i 64) x y

def good : MModule := module "f" #[add "y" "a" "a", add "r" "y" "a"]
def early : MModule := module "f" #[add "r" "y" "a", add "y" "a" "a"]
def intrinsic : MModule := module "f" (.singleton (.call "r" (.i 64) "llvm.ctpop.i64" (.cons ("a", .i 64) .nil)))
def defined : MModule := module "llvm.foo" #[add "r" "a" "a"]
def address : MModule := module "f" #[.addressof "p" "llvm.foo", .load "r" (.i 64) "p"]

def refused (c : Code) : Bool := match checkPrintable c with
  | .ok _ => false
  | .error _ => true

#guard !refused (codeOf good) && !refused (codeOf early)
#guard refused (codeOf intrinsic) && refused (codeOf defined) && refused (codeOf address)
-- a text that is not that of the module
#guard refused { codeOf good with text := "" }

-- the addresses of `load` and `store` are not assumed to be aligned
#guard llOp (.load "r" (.i 64) "p") == "%r = load i64, ptr %p, align 1"
#guard llOp (.store "v" (.i 64) "p") == "store i64 %v, ptr %p, align 1"

/-- What the compilation of `m` says: the linker has no `main` for these modules, so an error of clang is told apart by its text. -/
def clangSays (m : MModule) : IO String := IO.FS.withTempDir fun dir => do
  match ← (writeExe { translator := .builtin } (codeOf m) (dir / "prog")).run with
  | .ok _ => return "ok"
  | .error e => return toString e

def has (s w : String) : Bool := (s.splitOn w).length > 1

#eval show IO Unit from do
  let e ← clangSays early
  unless has e "does not dominate" do throw <| IO.userError s!"clang accepts a use before the definition: {e}"
  let g ← clangSays good
  if has g "dominate" || has g "unknown argument" || has g "not found" then throw <| IO.userError s!"clang refuses a good module: {g}"
  IO.println s!"use before the definition: {(e.take 160).toString}\ngood module: {(g.take 160).toString}"
