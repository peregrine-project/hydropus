import Lean
import Middle.Inline.Hyd.EtaOption

/-!
# The options of Hydropus, and what the commands exchange with the compiler

`Hydropus.Config` is the one structure of options, for the command `#hydropus` and for the shell tool. The defaults are the
options of the theorem `Middle.Inline.Hyd.leanVeirHyd_text` (`Config.route_default`, `Hydropus/Array.lean`).

This module imports only Lean and the option `hydropus.eta`. The compiler is `Hydropus.answer` (`Hydropus/Backend.lean`), of the type `Backend`.
-/

namespace Hydropus

/-- The compiler reads the tag `Middle.FrontProg.EqDef.etaCopyExt` of the user's environment, which does not know the modules of the
compiler. This tag, which no definition has, stands for it (`Hydropus/Load.lean`): this module is imported by the user's environment and by
the compiler. -/
initialize noCopies : Lean.TagDeclarationExtension ← Lean.mkTagDeclarationExtension

/-- `noCopies` as the initialiser of the other tag. -/
def initNoCopies : IO Lean.TagDeclarationExtension := pure noCopies

/-- Where the compiler starts from. Each front has a correctness theorem (`Hydropus/EndTheorems.lean`). -/
inductive Front where
  /-- The terms that the kernel of Lean checks. The theorem is `Hydropus.kernel_correct`. -/
  | kernel
  /-- The output of the first phase of Lean's compiler, with the definitions that Lean compiles. The theorem is
  `Hydropus.compiler_correct`. It relates this output to the kernel term by a check, which accepts fewer programs than the front
  compiles. It uses the axiom `Cardinal.exists_inaccessibles`. -/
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

/-- How the result of a λ□ file or of a λpure file of Peregrine is a number. A program in Lean does not use it. -/
inductive PureResult where
  /-- The value of the program is a number. For a λ□ file whose value the compiler knows to be a unary number this is `.unary`. -/
  | value
  /-- The value of the program is a unary number, as Rocq's `nat`: the constructors `O` and `S`. -/
  | unary
  /-- The value of the program is a Boolean, and `true` is 1. For λ□ files only. -/
  | bool
  /-- The program is a function, and the result is its value at `n`. In a λpure file `n` is a machine number; in a λ□ file the argument and
  the value are unary numbers. -/
  | apply (n : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What the module does with numbers of `2^63` or more. -/
inductive Numbers where
  /-- The module has its own functions for them, over an allocator and seven kernels, and the theorem is about numbers of any size
  (`Middle.Inline.Hyd.Route.CorrectPart`). Lean's run-time system and GMP are not linked. A program that the check of this module refuses gets the module of
  `.small`, with a warning. -/
  | any
  /-- The module calls Lean's run-time system. In the model of the theorem these calls fail, so the theorem says nothing about a run that makes such
  a number (`Middle.Inline.Hyd.Route.Correct`). -/
  | small
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What the executable does beside printing a value. The correctness theorem is `Hydropus.kernel_correct`, for `.function` its part `uses` and for
the others its part `driver`. It speaks about the calls that the driver makes, and not about its C code. -/
inductive InputMode where
  /-- The program is a number, and the executable prints it. -/
  | none
  /-- The program is a function `Nat → Nat`, and the executable takes its argument on the command line and prints the value. -/
  | function
  /-- The program is a `Hydropus.IO.Prog Nat` (`proof/Hydropus/IO/Prog.lean`), and the executable performs its operations: it prints
  numbers and reads them from the standard input. -/
  | program
  /-- The program has arguments and a result of first-order types (`proof/Hydropus/Entry`). The command takes this mode by itself for a term that is no
  number; it is no option. With `checked` also `Hydropus.class_correct` is tried. -/
  | data
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What the driver in C gets for a program with the mode `data` (`Hydropus/Entry/Layout.lean`). -/
structure Layout where
  /-- The file `hydropus_types.h`: the constructors of the types, or the functions of a library. -/
  types : String
  /-- The header of a library. -/
  header : String := ""
  /-- The symbols of a library in C. -/
  symbols : List String := []
  deriving Inhabited

/-- **The options of Hydropus.** The defaults are those of the correctness theorem. -/
structure Config where
  /-- Where the compiler starts from: `.kernel`, the terms that the kernel checks, or `.compiler`, the output of the first
  phase of Lean's compiler. -/
  front : Front := .kernel
  /-- The optional passes. With `false` the options `instances`, `closedFix`, `inline`, `loops`, `borrowLast`, `reuse` and `tagNat` have no effect. -/
  optimize : Bool := true
  /-- An operation of a type class whose instance is known is called directly: with `Mod Nat := ⟨f⟩` the call `Mod.mod a b` is `f a b`. -/
  instances : Bool := true
  /-- A recursive function that uses no variable from outside is a constant of the program, and no closure is made for it. -/
  closedFix : Bool := true
  /-- The inliner and the specialisation of calls to known functions. -/
  inline : Bool := true
  /-- With `inline`: code that several branches share is not copied into them if this makes a second copy of a recursive call that comes back to the code after it. The processor
  predicts the branches after such a call by its place in the code. With it the list of passes has `contify`: a function with such a call that several branches end with becomes one
  join point of them. -/
  joinCall : Bool := true
  /-- Calls of a function to itself in tail position are jumps. -/
  loops : Bool := true
  /-- A last call of a loop that only reads its argument, by a function that the loop does not call, is an ordinary call. So the loop borrows
  the argument, and counts none of its cells. -/
  borrowLast : Bool := true
  /-- The memory of a dead constructor is used for the next one. -/
  reuse : Bool := true
  /-- Arithmetic on small numbers works on the tagged machine word. -/
  tagNat : Bool := true
  /-- Numbers of `2^63` or more: functions of the module itself (`.any`), or Lean's run-time system (`.small`). -/
  numbers : Numbers := .any
  /-- With `numbers := .any`: an object file with the seven kernels (`mpn_add_n_loop_owned` and the others) that is linked in place of those of
  `runtime/hydropus_rt.c`. The theorem assumes of either that they meet `KernelRuns`. -/
  kernels : Option String := none
  /-- A panic, such as the one of `xs[i]!` at a wrong index, is `default`, which it is by definition in Lean's logic. The kernel
  checks each changed definition. The message is not printed. With `false` a program that mentions a panic is refused. -/
  panicAsDefault : Bool := true
  /-- With the front `.kernel`, a function `f` is replaced by `g` where a theorem says `@f = @g` (`@[csimp]`, `@[hydropus_impl]`). With `false` the
  Lean definitions are compiled as they are, and the value is equal to the term by definition. -/
  replace : Bool := true
  /-- Lean's kernel does not compute a function by recursion on a relation that is not a measure in `Nat`, or a `partial_fixpoint`. In the program of
  the theorem such a function computes by this number of unfoldings of its equation, a replacement with a proof. If the program calls it
  with a deeper recursion, the theorem says nothing about the program. With `0` there are no unfoldings, and the theorem says nothing about any call of
  such a function. The compiled code does not depend on this number. Only `front := .kernel` uses it. -/
  unfold : Nat := 1000
  /-- `.function` and `.program` make an executable with input and output, for `exe` only. -/
  io : InputMode := .none
  /-- What makes LLVM IR from the module: `.builtin`, a printer of Hydropus, or `.mlir`, the program `mlir-translate`. -/
  translator : Translator := .builtin
  /-- Computes the premises of the correctness theorem before a program is compiled (`exe`, `mlir`, `llvm`), and refuses the program if
  one is false. Without it `validate` tells whether they hold. The text is the same with and without it.

  For a program with arguments, and for one with input and output, it also asks for the stronger theorem
  (`Hydropus.class_correct`), in `validate` too. That takes minutes for some programs (`timeLimit`). -/
  checked : Bool := false
  /-- The seconds after which the search for the premises of `Hydropus.class_correct` stops. Then the command says so:
  with the option `guarantee` it refuses the program, else it goes on with the theorem that needs less. Where neither `guarantee` nor `checked` asks for the search
  (`validate`), it stops after 30 seconds at the latest. A program whose proofs use `omega` can need half an hour. A step of the search that began before the limit gets as
  much time again, so the search ends after twice the limit at the latest.

  The same number of seconds is the limit of each other check of a premise: that of the typed environment (`checked`, `validate`), of the translation of nested types,
  and of the hypotheses for `front := .compiler`. A check that has not ended then does not hold, and the command says that it is not known. In an editor the
  work on it goes on in the background until it ends (`Hydropus/Limit.lean`). -/
  timeLimit : Nat := 300
  /-- Refuses each program for which the compiler cannot guarantee the result: a program is compiled only if a theorem without an open premise
  covers it (`Hydropus.class_correct`; for nested types `Hydropus.kernel_correct` with a computed value). Then also that the program has a value is proved, which
  `checked` leaves open. The program is compiled without replacements and unfoldings. For `front := .kernel`, without input and output. -/
  guarantee : Bool := false
  /-- One more fuel for the check of the typed environment, which is a premise of the theorem: it is tried after 300 and 3000 where
  these do not decide. It is the option `fuel` of the driver `#rcb_emit`. With `front := .compiler` it takes the place of 300. -/
  envFuel : Option Nat := none
  /-- Compiles a program although a proof that it uses contains `sorry`. The statement of such a theorem may be false, and a value of the
  program may lack a property that its type promises. The command names the theorems. -/
  allowSorry : Bool := false
  /-- The number of steps after which `eval` gives up. -/
  fuel : Nat := 100000
  /-- The directory of the Lean toolchain, for `leanc` and `lean.h`. Without it `lean --print-prefix` is asked. The shell tool sets it. -/
  leanRoot : Option String := none
  /-- For a λ□ file or a λpure file of Peregrine: its value is a number (`.value`), a unary number (`.unary`), a Boolean (`.bool`, for λ□
  only), or it is a function that is applied to `n` (`.apply n`). -/
  result : PureResult := .value
  /-- The names of passes on λpure, or of the optional ones on λ□, that are left out: `hydropus --passes` prints the list. An unknown name is an error. The theorems hold for every choice.
  Programs with arrays, byte arrays or strings have the same list, in which the passes leave the functions of these types as they are. -/
  without : List String := []
  /-- With `trace.hydropus` or `--verbose`: a line for each run of an optional pass on λ□ or a pass on λpure, with the size of the program, the calls, the calls of closures, the partial
  applications and the allocations in its text before and after the pass, and the time. The passes run once more for this. The compiled code does not depend on it. -/
  passStats : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Requests and answers -/

/-- What is compiled. -/
inductive Input where
  /-- A closed term over the environment. -/
  | term (e : Lean.Expr)
  /-- The term that `Hydropus.Entry.programOf` or `Hydropus.Entry.libraryOf` makes for programs with first-order types, for `exe`, `run` and `lib`. `args` is the
  number of the arguments. -/
  | data (e : Lean.Expr) (layout : Layout) (args : Nat)
  /-- A λ□ file, or a λpure file of Peregrine (`peregrine lean-ir`); the text tells which. -/
  | file (path : String)

/-- What to do. The words are those of the commands. -/
inductive Action where
  /-- Compile, run, and give the value. -/
  | run
  /-- An executable. -/
  | exe (file : String)
  /-- An object file `file.o` with functions, and the header `file.h`. -/
  | lib (file : String)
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
  /-- The list of the optional passes on λ□ and of the passes on λpure for the options, with a sentence for each. It reads no input. -/
  | passes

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
