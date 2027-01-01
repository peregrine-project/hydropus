import Hydropus.Backend

/-!
# Test: what is not written, and what clang does not accept

Run from `proof/Middle` after `lake build hydropus`: `lake env lean ../../tests/usage/PrintTest.lean`. The modules are made by hand; the compiler
makes none of the bad ones.

* A module that calls a function whose name begins with `llvm.` is refused before a text is written (`printableB`). One that defines it is refused for `mlir` only.
* A module that uses a value before its definition is `printableB`, since the readers do not ask for dominance. VeIR does not build it, so it does not get to `clang`: the
  functions that write take a code that `acceptCode` has accepted. (`clang` is called with LLVM's verifier, which would refuse it too.)
-/

open PureVeir.Compiler Hydropus

/-- A module with the function `f : i64 → i64` with the operations `ops` and the result `r`. -/
def module (f : String) (ops : Array MOp) : MModule :=
  { funcs := [{ name := f, params := [.i 64], ret := .i 64,
                blocks := [{ label := "entry", args := [("a", .i 64)], ops, term := .ret ("r", .i 64) }] }] }

def codeOf (m : MModule) : Code := { text := m.print, module? := .pure (some m), kind := fun _ => .number }

def add (r x y : String) : MOp := .binop r "add" (.i 64) x y

def good : MModule := module "f" #[add "y" "a" "a", add "r" "y" "a"]
def early : MModule := module "f" #[add "r" "y" "a", add "y" "a" "a"]
def intrinsic : MModule := module "f" (.singleton (.call "r" (.i 64) "llvm.ctpop.i64" (.cons ("a", .i 64) .nil)))
def defined : MModule := module "llvm.foo" #[add "r" "a" "a"]
def address : MModule := module "f" #[.addressof "p" "llvm.foo", .load "r" (.i 64) "p"]

def refused (t : Target) (c : Code) : Bool := match checkPrintable t c with
  | .ok _ => false
  | .error _ => true

def targets : List Target := [.mlir, .llvm, .exe]

#guard targets.all fun t => !refused t (codeOf good)
-- the text of the MLIR module is written for a module of a theorem only, and the theorem has the premise that VeIR builds it
#guard targets.map (refused · (codeOf early)) == [false, true, true]
#guard Hydropus.Print.printableB (llvmModule false early)
-- a call or an address of a function that the module does not define keeps its name, so LLVM would take its own function
#guard targets.all fun t => refused t (codeOf intrinsic) && refused t (codeOf address)
-- a function that the module defines has the name `hyd.llvm.foo` in the LLVM IR, so only the text of the MLIR module is refused
#guard targets.map (refused · (codeOf defined)) == [true, false, false]
#guard badNames (llvmModule false defined) == .nil
-- the refusal says which function to rename
/-- The message of the refusal, if there is one. -/
def message (t : Target) (m : MModule) : String := match checkPrintable t (codeOf m) with
  | .ok _ => ""
  | .error e => toString e

#guard (message .mlir defined).contains "rename `llvm.foo`"
#guard targets.all fun t => (message t (module "a\"b" #[add "r" "a" "a"])).contains "does not take the name `a\"b`"
#guard badNames good == .nil && badNames defined == .cons "llvm.foo" .nil
-- a text that is not that of the module
#guard targets.all fun t => refused t { codeOf good with text := "" }

-- the names of the number functions of the run-time system are kept only if the module has these functions: a function of the program has the prefix otherwise
#guard ((llvmModule true (module "pg_nat_len" #[add "r" "a" "a"])).funcs.map (·.name)) == ["pg_nat_len"]
#guard ((llvmModule false (module "pg_nat_len" #[add "r" "a" "a"])).funcs.map (·.name)) == ["hyd.pg_nat_len"]

-- the addresses of `load` and `store` are not assumed to be aligned
#guard llOp (.load "r" (.i 64) "p") == "%r = load i64, ptr %p, align 1"
#guard llOp (.store "v" (.i 64) "p") == "store i64 %v, ptr %p, align 1"

/-! VeIR builds the module that is printed as LLVM IR: a premise of `Hydropus.Rename.llvmModule_alike`, which `checkPrintable` computes. Here it is computed for some programs and for
both modules. They are read back from the MLIR text. -/

open Middle.RouteRR.RcM in
/-- VeIR builds the module `m` and the one that is printed as LLVM IR. -/
def bothBuild (own : Bool) (m : MModule) : Bool := (buildModule m).isSome && (buildModule (llvmModule own m)).isSome

#guard bothBuild false good && bothBuild true (module "pg_nat_len" #[add "r" "a" "a"])

run_meta do
  for f in ["lpure/Nat.sexp", "lpure/Closure.sexp", "lpure/Names.sexp", "NestSum.ast"] do
    for big in [true, false] do
      let a ← answer { numbers := if big then .any else .small } (.file s!"../../tests/usage/{f}") (.mlir none)
      if let some (e, _) := a.error? then throwError "{f}: {e}"
      let some m := Hydropus.Print.readMlir a.out | throwError "{f}: the reader does not take the text"
      unless bothBuild big m do throwError "{f}: VeIR does not build the module under the new names"

/-- What the compilation of `m` says: the linker has no `main` for these modules, so an error of clang is told apart by its text. -/
def clangSays (m : MModule) : IO String := IO.FS.withTempDir fun dir => do
  match ← (do writeExe {} (← acceptCode {} .exe (codeOf m)) (dir / "prog") : M Unit).run with
  | .ok _ => return "ok"
  | .error e => return toString e

def has (s w : String) : Bool := (s.splitOn w).length > 1

#eval show IO Unit from do
  let e ← clangSays early
  unless has e "VeIR does not build" do throw <| IO.userError s!"a use before the definition is not refused: {e}"
  let g ← clangSays good
  if has g "dominate" || has g "unknown argument" || has g "not found" then throw <| IO.userError s!"clang refuses a good module: {g}"
  IO.println s!"use before the definition: {(e.take 160).toString}\ngood module: {(g.take 160).toString}"
