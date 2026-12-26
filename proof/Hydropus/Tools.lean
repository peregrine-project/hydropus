import Hydropus.Compile
import Hydropus.Llvm
import Hydropus.Result

/-!
# From the text to an executable

The module is translated to LLVM IR (`Config.translator`), compiled by `clang`, and linked with the run-time system
`runtime/hydropus_rt.c` and with Lean's run-time system by `leanc` of the present Lean. The C file is part of this module
(`include_str`), so that a user's project needs no path to it. The LLVM IR of the default translator reads back as the module
(`Hydropus.Print.readLlvm_llvmText`); nothing else here is covered by a theorem.

The tools can be set by the environment variables `HYDROPUS_MLIR_TRANSLATE` and `HYDROPUS_CLANG`.
-/

open Lean

namespace Hydropus

/-- The source of the run-time system. Lake does not see a change of the C file: after one, change this file too (run-time
system with `HYDROPUS_RESULT`). -/
def runtimeSource : String := include_str "../../runtime/hydropus_rt.c"

/-- What can go wrong, with the exit codes of the shell tool. -/
inductive Failure where
  /-- The program is refused: exit code 1. -/
  | refused (r : Refusal)
  /-- A tool is missing: exit code 3. -/
  | missing (tool hint : String)
  /-- A tool or the compiled program fails: exit code 4. -/
  | failed (what output : String)

/-- The exit code of the shell tool. -/
def Failure.code : Failure → UInt32
  | .refused _ => 1
  | .missing .. => 3
  | .failed .. => 4

instance : ToString Failure where
  toString
    | .refused r => s!"Hydropus refuses the program. {r}"
    | .missing t h => s!"`{t}` is not found. {h}"
    | .failed w o => if o.trimAscii.isEmpty then s!"{w} failed" else s!"{w} failed:\n{(o.take 2000).toString}"

/-- The result of a step. -/
abbrev M := ExceptT Failure IO

/-- The first of the programs that starts; the environment variable `var` names another one. -/
def findTool (var : String) (names : List String) : IO (Option String) := do
  let names := match ← IO.getEnv var with
    | some p => if p.isEmpty then names else List.cons p List.nil
    | none => names
  for n in names do
    try
      if (← IO.Process.output { cmd := n, args := #["--version"] }).exitCode == 0 then return some n
    catch _ => continue
  return none

/-- Runs a tool and gives its standard output. -/
def call (cmd : String) (args : Array String) : M String := do
  let o ← IO.Process.output { cmd, args }
  if o.exitCode == 0 then return o.stdout
  throw (.failed cmd (o.stderr ++ o.stdout))

/-- A module, as text and as data. -/
structure Code where
  /-- The text in the LLVM dialect. -/
  text : String
  /-- The module of which it is the text. It is computed once: the check before the text is written and the printer both read it. -/
  module? : Thunk (Option PureVeir.Compiler.MModule)
  /-- What the result is, for `main`. -/
  kind : Unit → Kind

/-- The code of a compiled program. A Lean program has the type `Nat`, so its result is a number. -/
def Output.code (c : Config) (o : Output) (kind : Unit → Kind := fun _ => .number) : Code :=
  ⟨o.text, Thunk.mk fun _ => moduleOf c o.pure, kind⟩

/-- The module of the theorem `LBoxEntry.lbox_veir_correct` for the λpure program of a λ□ file. It counts no references: the
memory is not reused. -/
def lboxCode (ds : Array (Lean.Compiler.LCNF.Decl .impure)) : Except Refusal Code :=
  let roots := List.cons LcnfProof.PassB.mainName List.nil
  match PureVeir.Compiler.compileProg (PureVeir.Proof.IProg.ofDeclsP (E2E.NatW.wrapDs ds)) roots with
  | .ok C => .ok ⟨C.module.print, Thunk.pure (some C.module),fun _ => kindOf ds⟩
  | .error e => .error ⟨"code generator", toString e⟩

/-- LLVM IR of a module, written to `file`. `mlir-translate` gets the text as VeIR prints it. -/
def writeLlvm (c : Config) (code : Code) (file : System.FilePath) : M Unit := do
  match c.translator with
  | .builtin => match code.module?.get with
    | some m => IO.FS.writeFile file (llvmText m)
    | none => throw (.refused ⟨"code generator", "no module"⟩)
  | .mlir =>
    let names : List String := ["mlir-translate", "mlir-translate-18", "mlir-translate-19", "mlir-translate-20",
      "mlir-translate-21"]
    let some tool ← findTool "HYDROPUS_MLIR_TRANSLATE" names
      | throw (.missing "mlir-translate" ("It is part of MLIR (Debian and Ubuntu: `mlir-18-tools`), and HYDROPUS_MLIR_TRANSLATE " ++
          "can name it. The default, `translator := .builtin`, does without it."))
    let (ctx, op) ← match PureVeirTest.VeirCheck.parseModule code.text with
      | .ok r => pure r
      | .error e => throw (.failed "the reader of VeIR" e)
    let tmp := file.toString ++ ".veir.mlir"
    IO.FS.writeFile tmp (← PureVeirTest.VeirCheck.printVeir ctx op)
    discard <| call tool #["--mlir-to-llvmir", tmp, "-o", file.toString]
    IO.FS.removeFile tmp

/-- The executable of a module, written to `file`. -/
def writeExe (c : Config) (code : Code) (file : System.FilePath) : M Unit := do
  let bin := (← match c.leanRoot with | some r => pure (System.FilePath.mk r) | none => Lean.findSysroot) / "bin"
  -- Under `lake` the plain name `clang` is the one of the Lean toolchain, which has no headers of the C library.
  let names : List String := ["clang-21", "clang-20", "clang-19", "clang-18", "/usr/bin/clang", "/usr/local/bin/clang", "clang"]
  let some clang ← findTool "HYDROPUS_CLANG" names
    | throw (.missing "clang" "Version 18 or later is needed. HYDROPUS_CLANG can name it.")
  let leanc := (bin / "leanc").toString
  let inc := (bin / ".." / "include").toString
  ExceptT.mk <| IO.FS.withTempDir fun dir => ExceptT.run (m := IO) do
    let f := fun (n : String) => (dir / n).toString
    writeLlvm c code (f "prog.ll")
    IO.FS.writeFile (f "rt.c") runtimeSource
    -- without the option clang does not run LLVM's verifier, and compiles a text that uses a value before its definition
    let prog : Array String := #["-O2", "-Wno-override-module", "-fverify-intermediate-code", "-c", f "prog.ll", "-o", f "prog.o"]
    let rt : Array String := #["-O2", "-I", inc] ++ (code.kind ()).flags ++ #["-c", f "rt.c", "-o", f "rt.o"]
    let link : Array String := #["-o", file.toString, f "prog.o", f "rt.o"]
    discard <| call clang prog
    discard <| call clang rt
    discard <| call leanc link

/-- Compiles and runs a module, and gives what it prints. -/
def runCode (c : Config) (code : Code) : M String :=
  ExceptT.mk <| IO.FS.withTempDir fun dir => ExceptT.run (m := IO) do
    let exe := dir / "prog"
    writeExe c code exe
    let o ← IO.Process.output { cmd := exe.toString }
    if o.exitCode == 0 then return o.stdout.trimAscii.toString
    throw (.failed "the compiled program" (if o.stderr.isEmpty then
      s!"exit code {o.exitCode}: the stack may be full (HYDROPUS_STACK_MB sets its size)" else o.stderr))

end Hydropus
