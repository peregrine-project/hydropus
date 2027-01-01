import Hydropus.Accept

/-!
# Writing and running the code of a program

These functions take a code that `acceptCode` has accepted for their target (`Accepted`), so no other code gets to `clang`. The LLVM IR of the default translator reads back as the module
(`Hydropus.Print.readLlvm_llvmText`), up to the suffix that `llvmModule` puts on some labels and the prefix that it puts on the symbols of the program (`undo_llvmModule`);
nothing else here is covered by a theorem.
-/

open Lean

namespace Hydropus

/-- LLVM IR of a module, written to `file`. `mlir-translate` gets the text as VeIR prints it. With both printers the functions of the program have the symbols of
`tagModule`; the printer of Hydropus also changes labels (`llvmModule`). -/
def writeLlvm (c : Config) {t : Target} (h : t ≠ .mlir) (a : Accepted c t) (file : System.FilePath) : M Unit := do
  match c.translator with
  | .builtin => IO.FS.writeFile file (a.text.llvm h)
  | .mlir =>
    let names : List String := ["mlir-translate", "mlir-translate-18", "mlir-translate-19", "mlir-translate-20",
      "mlir-translate-21"]
    let some tool ← findTool "HYDROPUS_MLIR_TRANSLATE" names
      | throw (.missing "mlir-translate" ("It is part of MLIR (Debian and Ubuntu: `mlir-18-tools`), and HYDROPUS_MLIR_TRANSLATE " ++
          "can name it. The default, `translator := .builtin`, does without it."))
    let some m := a.code.module?.get | throw (.refused ⟨"code generator", "no module"⟩)
    let (ctx, op) ← match PureVeirTest.VeirCheck.parseModule (tagModule a.code.big m).print with
      | .ok r => pure r
      | .error e => throw (.failed "the reader of VeIR" e)
    let tmp := file.toString ++ ".veir.mlir"
    IO.FS.writeFile tmp (← PureVeirTest.VeirCheck.printVeir ctx op)
    discard <| call tool #["--mlir-to-llvmir", tmp, "-o", file.toString]
    IO.FS.removeFile tmp

/-- The object file `file.o` of a library and its header `file.h`. The two parts, the module and the run-time system, are linked to one object, in which only the
functions of the library are symbols for others: so a program can use several libraries. -/
def linkLib (clang : String) (layout : Layout) (file : System.FilePath) (parts : Array String) (whole : String) : M Unit := do
  let names : List String := ["objcopy", "llvm-objcopy", "llvm-objcopy-18"]
  let some objcopy ← findTool "HYDROPUS_OBJCOPY" names
    | throw (.missing "objcopy" "It is part of the GNU binutils. HYDROPUS_OBJCOPY can name it.")
  discard <| call clang (#["-r", "-nostdlib", "-o", whole] ++ parts)
  let keep := layout.symbols.toArray.map (s!"--keep-global-symbol={·}")
  discard <| call objcopy (keep ++ #[whole, file.toString ++ ".o"])
  IO.FS.writeFile (file.toString ++ ".h") layout.header

/-- The executable of a module, written to `file`. A module with its own functions for large numbers is linked with the run-time system and the
kernels alone; another one also with Lean's run-time system, by `leanc`. With `lib` it is an object file with functions. -/
def writeExe (c : Config) (a : Accepted c .exe) (file : System.FilePath) (lib : Bool := false) : M Unit := do
  let code := a.code
  -- Under `lake` the plain name `clang` is the one of the Lean toolchain, which has no headers of the C library.
  let names : List String := ["clang-21", "clang-20", "clang-19", "clang-18", "/usr/bin/clang", "/usr/local/bin/clang", "clang"]
  let some clang ← findTool "HYDROPUS_CLANG" names
    | throw (.missing "clang" "Version 18 or later is needed. HYDROPUS_CLANG can name it.")
  -- the linker with its options, and the options for the C file
  let (linker, linkArgs, rtArgs) ← if code.big then
      let kernels := c.kernels.toArray
      pure (clang, kernels.push "-lpthread", #["-DHYDROPUS_OWN_NUMBERS=1", s!"-DHYDROPUS_KERNELS={if kernels.isEmpty then 1 else 0}"])
    else do
      let bin := (← match c.leanRoot with | some r => pure (System.FilePath.mk r) | none => Lean.findSysroot) / "bin"
      pure ((bin / "leanc").toString, #[], #["-I", (bin / ".." / "include").toString])
  ExceptT.mk <| IO.FS.withTempDir fun dir => ExceptT.run (m := IO) do
    let f := fun (n : String) => (dir / n).toString
    writeLlvm c (by decide) a (f "prog.ll")
    IO.FS.writeFile (f "rt.c") runtimeSource
    IO.FS.writeFile (f "hydropus_io.c") ioSource
    if code.io == .data then
      IO.FS.writeFile (f "hydropus_entry.c") entrySource
      IO.FS.writeFile (f "hydropus_lib.c") libSource
      IO.FS.writeFile (f "hydropus_types.h") code.layout.types
    -- without the option clang does not run LLVM's verifier, and compiles a text that uses a value before its definition
    -- an object file for others is position independent
    let pic : Array String := if lib then #["-fPIC"] else #[]
    let ioFlags := if lib then #["-DHYDROPUS_IO=4"] else code.io.flags
    let prog : Array String := #["-O2"] ++ pic ++ #["-Wno-override-module", "-fverify-intermediate-code", "-c", f "prog.ll", "-o", f "prog.o"]
    let rt : Array String := #["-O2"] ++ pic ++ rtArgs ++ (code.kind ()).flags ++ ioFlags ++ #["-c", f "rt.c", "-o", f "rt.o"]
    let link : Array String := #["-o", file.toString, f "prog.o", f "rt.o"] ++ linkArgs
    discard <| call clang prog
    discard <| call clang rt
    if lib then linkLib clang code.layout file (#[f "prog.o", f "rt.o"] ++ c.kernels.toArray) (f "whole.o") else discard <| call linker link

/-- Compiles and runs a module, and gives what it prints. -/
def runCode (c : Config) (a : Accepted c .exe) : M String :=
  ExceptT.mk <| IO.FS.withTempDir fun dir => ExceptT.run (m := IO) do
    let exe := dir / "prog"
    writeExe c a exe
    let o ← IO.Process.output { cmd := exe.toString }
    if o.exitCode == 0 then return o.stdout.trimAscii.toString
    throw (.failed "the compiled program" (if o.stderr.isEmpty then
      s!"exit code {o.exitCode}: the stack may be full (HYDROPUS_STACK_MB sets its size)" else o.stderr))

end Hydropus
