import Hydropus.ArrOption
import Hydropus.Print.LlvmRead
import Hydropus.Tools

/-!
# Whether the command writes or runs the code of a program

`acceptCode` decides this for `run`, `exe`, `lib`, `mlir`, `llvm` and `validate`, on every route: from Lean terms with both fronts, with arrays and strings, for the stronger theorems, and
from λ□ and λpure files. The functions that write or run a program (`Hydropus/Write.lean`) take a value of `Accepted`, which `acceptCode` alone makes, and the answers of `validate` that a
theorem applies need one too. So if `acceptCode` refuses a program for `run`, then `validate` refuses it with the same text (`Failure`).

What `acceptCode` does not decide: whether `clang`, `mlir-translate` or the run itself fails, and the usage of the commands: `run` refuses a function with arguments and a program with input
or output, which `validate` accepts, since `exe` takes them.
-/

open PureVeir.Compiler

namespace Hydropus

/-- What is made of the code. -/
inductive Target where
  /-- The text of the module in the LLVM dialect. -/
  | mlir
  /-- The LLVM IR. -/
  | llvm
  /-- A program that runs: it has a driver in C, which prints the result. -/
  | exe
  deriving DecidableEq, Repr

/-- What an action makes of the code. `validate` says what `run` does. -/
def Action.target : Action → Target
  | .mlir _ => .mlir
  | .llvm _ => .llvm
  | .run | .exe _ | .lib _ | .validate => .exe
  | .erase _ | .eval | .astBox | .astPure | .passes => .exe

/-- The actions that write or run the code of a program. -/
def Action.writes : Action → Bool
  | .mlir _ | .llvm _ | .exe _ | .lib _ | .run => true
  | .validate | .erase _ | .eval | .astBox | .astPure | .passes => false

/-- The functions of the module whose names LLVM or the readers of the text do not take. -/
def badNames (m : MModule) : List String := (m.funcs.filter fun f => !Hydropus.Print.globOk f.name).map (·.name)

/-- A module that the readers take back has none, so the question for these names refuses no further program. -/
theorem badNames_nil {m : MModule} (h : Hydropus.Print.printableB m = true) : badNames m = List.nil := by
  unfold badNames
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro f hf
  have h1 := List.all_eq_true.1 h f hf
  unfold Hydropus.Print.funcOk at h1
  simp [(Bool.and_eq_true_iff.1 h1).1]

/-- What to do about such names, for a message. -/
def badNamesWhy (ns : List String) : String :=
  let (own, others) := ns.partition ("llvm.".toList.isPrefixOf ·.toList)
  let quote (l : List String) := ", ".intercalate (l.map (s!"`{·}`"))
  ". ".intercalate ((if own.isEmpty then .nil else .cons s!"a name that begins with `llvm.` belongs to LLVM, which would take its own function: \
      rename {quote own}" .nil) ++
    if others.isEmpty then .nil else .cons s!"the text format does not take the name {quote others}" .nil)

/-- **The text can be written**: the module is inside what the verified readers take back. For `.mlir` this is the module of the theorem: `m.print` reads as `m` with signed
constants (`Hydropus.Print.readMlir_print`). For the others it is the module with the symbols of the LLVM IR: `llvmText (llvmModule own m)` reads as `llvmModule own m` with signed
constants (`Hydropus.Print.readLlvm_llvmText`). There a function of the program has the prefix `hyd.`, so its name may begin with `llvm.`. VeIR must also build this module: this is a
premise of `Hydropus.Rename.llvmModule_alike`, which says that it runs as the module of the theorem. That VeIR builds the module of the theorem is part of the theorems. -/
def checkPrintable (t : Target) (code : Code) : Except Refusal Unit :=
  match code.module?.get with
  | none => .error ⟨"printer", "no module"⟩
  | some m =>
    let w := if t = .mlir then m else llvmModule code.big m
    if !(badNames w).isEmpty then .error ⟨"the names of the functions", badNamesWhy ((badNames w).map dropTag)⟩ else
    if m.print != code.text then .error ⟨"printer", "the text is not the print of the module"⟩
    else if !Hydropus.Print.printableB w then .error ⟨"printer", "the module is outside what the verified readers take back (`printableB`)"⟩
    else if t ≠ .mlir && (Middle.RouteRR.RcM.buildModule w).isNone then .error ⟨"printer", "VeIR does not build the module with the names of the LLVM IR (`buildModule`)"⟩
    else .ok ()

/-- **What is known of a code that is written as LLVM IR or runs**: the text of the theorem is the print of a module `m`, the verified reader takes the LLVM IR back, and VeIR builds the
module of the LLVM IR. -/
theorem checkPrintable_llvm {t : Target} {code : Code} (ht : t ≠ .mlir) (h : checkPrintable t code = .ok ()) : ∃ m b', code.module?.get = some m ∧ m.print = code.text ∧
    Hydropus.Print.printableB (llvmModule code.big m) = true ∧ Middle.RouteRR.RcM.buildModule (llvmModule code.big m) = some b' := by
  unfold checkPrintable at h
  split at h
  · cases h
  · rename_i m hm
    simp only [ht, if_false] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i h1 h2 h3
    obtain ⟨b', hb⟩ : ∃ b', Middle.RouteRR.RcM.buildModule (llvmModule code.big m) = some b' := by
      cases e : Middle.RouteRR.RcM.buildModule (llvmModule code.big m) with
      | some b => exact ⟨b, rfl⟩
      | none => simp [e, ht] at h3
    exact ⟨m, b', hm, by simpa using h1, by simpa using h2, hb⟩

/-- A code whose text can be written for the target `t`. -/
structure Printed (t : Target) where
  code : Code
  «ok» : checkPrintable t code = .ok ()

/-- `checkPrintable`, with its result in the type. -/
def printed (t : Target) (code : Code) : Except Refusal (Printed t) :=
  match h : checkPrintable t code with
  | .ok () => .ok ⟨code, h⟩
  | .error r => .error r

/-- **The LLVM IR of a code**, by the printer of Hydropus. The case without a module does not occur (`checkPrintable_llvm`). -/
def Printed.llvm {t : Target} (p : Printed t) (_ : t ≠ .mlir) : String :=
  match p.code.module?.get with
  | some m => llvmText (llvmModule p.code.big m)
  | none => ""

/-- What a driver needs of a module: its own number functions. The gate `rcCheckB` covers the calls of the driver too (`IO/Counted.lean`). -/
def checkIO (c : Config) (o : Output) : Except Refusal Unit :=
  if c.io == .none || o.big then .ok () else
    .error ⟨"option `io`", s!"the driver needs the module with its own number functions{
      match o.why with | some m => s!", which is refused: {m}" | none => " (option `numbers := .any`)"}"⟩

/-- **The code of a program that the command writes or runs**, for the target `t`. Only `acceptCode` and `acceptOutput` make it. -/
structure Accepted (c : Config) (t : Target) where
  private mk ::
  text : Printed t

/-- The code. -/
def Accepted.code {c : Config} {t : Target} (a : Accepted c t) : Code := a.text.code

/-- **The decision**: the code is accepted for the target, or the answer of every command. For a program that runs, its result must be known to be a number, unless the driver knows the
type (`Config.io`); and a module that gets the kernels of the option `kernels` must call kernels. `mlir` and `llvm` have no driver, and write the module of a program with
another result too. -/
def acceptCode (c : Config) (t : Target) (code : Code) : M (Accepted c t) := do
  let text ← match printed t code with
    | .ok p => pure p
    | .error r => throw (.refused r)
  if t ≠ .mlir && c.translator == .mlir then
    let some m := code.module?.get | throw (.refused ⟨"printer", "no module"⟩)
    if let .error e := PureVeirTest.VeirCheck.parseModule (tagModule code.big m).print then throw (.failed "the reader of VeIR" e)
  if t = .exe then
    if code.io == .none then
      if let some w := (code.kind ()).noNumber then throw (.refused ⟨"the result of the program", w⟩)
    if let some k := c.kernels then
      unless code.big do throw (.refused ⟨"option `kernels`", "the module of this program has no functions for large numbers of its own, and calls no kernels"⟩)
      unless ← System.FilePath.pathExists k do throw (.missing k "It is the object file of the option `kernels`.")
  return ⟨text⟩

/-- `acceptCode` for an output: also the primitives on arrays (`arrOK`) and the driver (`checkIO`) have the module that they need. -/
def acceptOutput (c : Config) (t : Target) (o : Output) (kind : Unit → Kind := fun _ => .number) (layout : Layout := { types := "" }) : M (Accepted c t) := do
  if let .error r := arrOK o >>= checkIO c then throw (.refused r)
  acceptCode c t { o.code c kind with layout }

end Hydropus
