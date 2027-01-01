import HydropusRuntime
import Hydropus.Compile
import Hydropus.Print.Labels
import Hydropus.Result

/-!
# The code of a program, and the tools

The module is translated to LLVM IR (`Config.translator`), compiled by `clang`, and linked with the run-time system
`runtime/hydropus_rt.c`. A module without its own functions for large numbers is linked with Lean's run-time system too, by `leanc` of the present Lean. The C files are texts in the module
`HydropusRuntime`, so that a user's project needs no path to it. Here is what these steps work on (`Code`) and how they call a tool; `Hydropus/Accept.lean` decides whether a code is
written, and `Hydropus/Write.lean` has the steps.

The tools can be set by the environment variables `HYDROPUS_MLIR_TRANSLATE` and `HYDROPUS_CLANG`.
-/

open Lean

namespace Hydropus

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
  /-- The module has its own functions for numbers of `2^63` or more (`Output.big`). -/
  big : Bool := false
  /-- The driver of the executable (`Config.io`). -/
  io : InputMode := .none
  /-- The types for the driver, with `io := .data`. -/
  layout : Layout := { types := "" }

/-- The code of a compiled program. A Lean program has the type `Nat`, so its result is a number, or the driver knows its type. -/
def Output.code (c : Config) (o : Output) (kind : Unit → Kind := fun _ => .number) : Code :=
  { text := o.text, module? := Thunk.mk fun _ => moduleOf c o, kind, big := o.big, io := c.io }

/-- The options of the C file for the driver. -/
def InputMode.flags : InputMode → Array String
  | .none => #[]
  | .function => #["-DHYDROPUS_IO=1"]
  | .program => #["-DHYDROPUS_IO=2"]
  | .data => #["-DHYDROPUS_IO=3"]

/-- The module of the theorem `LBoxEntry.lbox_veir_correct` for the λpure program of a λ□ file, by the emitter of that theorem (`emitCN`). It
counts no references: the memory is not reused. The command takes it for a program that the route with counts refuses. -/
def lboxCode (ds : Array (Lean.Compiler.LCNF.Decl .impure)) (kind : Unit → Kind) : Except Refusal Code :=
  match E2E.NatE2E.emitCN ds with
  | .ok C => .ok { text := C.module.print, module? := Thunk.pure (some C.module), kind }
  | .error e => .error ⟨"code generator", toString e⟩

end Hydropus
