import Lean

/-!
# The options of Hydropus, and what the commands exchange with the compiler

`Hydropus.Config` is the one structure of options, for the command `#hydropus` and for the shell tool. The defaults are the
options of the theorem `Middle.Inline.Hyd.leanVeirHyd_text` (`Config.route_default`, `Hydropus/Compile.lean`).

This module imports only Lean. The compiler is `Hydropus.answer` (`Hydropus/Backend.lean`), of the type `Backend`.
-/

namespace Hydropus

/-- The compiler reads the tag `Middle.FrontProg.EqDef.etaCopyExt` of the user's environment, which does not know the modules of the
compiler. This tag, which no definition has, stands for it (`Hydropus/Load.lean`): this module is imported by the user's environment and by
the compiler. -/
initialize noCopies : Lean.TagDeclarationExtension ← Lean.mkTagDeclarationExtension

/-- `noCopies` as the initialiser of the other tag. -/
def initNoCopies : IO Lean.TagDeclarationExtension := pure noCopies

/-- Where the compiler starts from. Each front has a correctness theorem (`Hydropus/Correct.lean`). -/
inductive Front where
  /-- The terms that the kernel of Lean checks. The theorem is `Hydropus.compile_correct`. -/
  | kernel
  /-- The output of the first phase of Lean's compiler, with the definitions that Lean compiles. The theorem is
  `Hydropus.compile_correct_compiler`. It relates this output to the kernel term by a check, which accepts fewer programs than the front
  compiles. It allows that the program overflows 63 bits, and it uses the axiom `Cardinal.exists_inaccessibles`. -/
  | compiler
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What turns the module into LLVM IR, for `llvm`, `exe` and `run`. -/
inductive Translator where
  /-- The program `mlir-translate` of LLVM. No theorem is about it. -/
  | mlir
  /-- A printer of Hydropus itself (`Hydropus/Llvm.lean`). It needs no `mlir-translate`. A verified reader gives the module back from its text
  (`Hydropus.Print.readLlvm_llvmText`). -/
  | builtin
  deriving Repr, BEq, DecidableEq, Inhabited

/-- How the result of a λpure file of Peregrine is a number. A program in Lean and a λ□ file do not use it. -/
inductive PureResult where
  /-- The value of the program is a number. -/
  | value
  /-- The value of the program is a unary number, as Rocq's `nat`: the constructors `O` and `S`. -/
  | unary
  /-- The program is a function, and the result is its value at `n`. -/
  | apply (n : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- **The options of Hydropus.** The defaults are those of the correctness theorem. -/
structure Config where
  /-- Where the compiler starts from: `.kernel`, the terms that the kernel checks, or `.compiler`, the output of the first
  phase of Lean's compiler. -/
  front : Front := .kernel
  /-- The optional passes. With `false` the options `inline`, `loops`, `reuse` and `tagNat` have no effect. -/
  optimize : Bool := true
  /-- The inliner and the specialisation of calls to known functions. -/
  inline : Bool := true
  /-- Calls of a function to itself in tail position are jumps. -/
  loops : Bool := true
  /-- The memory of a dead constructor is used for the next one. -/
  reuse : Bool := true
  /-- Arithmetic on small numbers works on the tagged machine word. -/
  tagNat : Bool := true
  /-- A panic, such as the one of `xs[i]!` at a wrong index, is `default`, which it is by definition in Lean's logic. The kernel
  checks each changed definition. The message is not printed. With `false` a program that mentions a panic is refused. -/
  panicAsDefault : Bool := true
  /-- What makes LLVM IR from the module: `.builtin`, a printer of Hydropus, or `.mlir`, the program `mlir-translate`. -/
  translator : Translator := .builtin
  /-- Computes the premises of the correctness theorem before a program is compiled (`exe`, `mlir`, `llvm`), and refuses the program if
  one is false. Without it `validate` tells whether they hold. The text is the same with and without it. -/
  checked : Bool := false
  /-- One more fuel for the check of the typed environment, which is a premise of the theorem: it is tried after 300 and 3000 where
  these do not decide. It is the option `fuel` of the driver `#rcb_emit`. With `front := .compiler` it takes the place of 300. -/
  envFuel : Option Nat := none
  /-- The number of steps after which `eval` gives up. -/
  fuel : Nat := 100000
  /-- The directory of the Lean toolchain, for `leanc` and `lean.h`. Without it `lean --print-prefix` is asked. The shell tool sets it. -/
  leanRoot : Option String := none
  /-- For a λpure file of Peregrine: its value is a number (`.value`), a unary number (`.unary`), or it is a function that is
  applied to `n` (`.apply n`). -/
  result : PureResult := .value
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Requests and answers -/

/-- What is compiled. -/
inductive Input where
  /-- A closed term over the environment. -/
  | term (e : Lean.Expr)
  /-- A λ□ file, or a λpure file of Peregrine (`peregrine lean-ir`); the text tells which. -/
  | file (path : String)

/-- What to do. The words are those of the commands. -/
inductive Action where
  /-- Compile, run, and give the value. -/
  | run
  /-- An executable. -/
  | exe (file : String)
  /-- The module in the LLVM dialect: the text of the theorem. -/
  | mlir (file : Option String)
  /-- LLVM IR. -/
  | llvm (file : Option String)
  /-- The λ□ program, as a file for Peregrine. -/
  | erase (file : Option String)
  /-- The value, by the evaluator for λ□. -/
  | eval
  /-- The program in λ□, as the compiler uses it. -/
  | astBox
  /-- The program in λpure. -/
  | astPure
  /-- The checks of the theorem. -/
  | validate

/-- What comes back. -/
structure Answer where
  /-- The result: a value or a text. -/
  out : String := ""
  /-- Facts that a user should know, such as a result outside the theorems. -/
  warnings : Array String := #[]
  /-- Sizes and times, for `trace.hydropus` and `--verbose`. -/
  trace : Array String := #[]
  /-- The message and the exit code when the request fails. -/
  error? : Option (String × UInt32) := none
  deriving Inhabited

/-- The type of the compiler. -/
abbrev Backend := Config → Input → Action → Lean.CoreM Answer

end Hydropus
