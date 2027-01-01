import Hydropus.Print.LlvmFindings
import Hydropus.Print.MlirProof
import Hydropus.Print.RenameLink
import LBBoundary.Parse.Program
import LBoxEntry.RouteEq
import LcnfProof.PassBN.FuelS
import Middle.Inline.Hyd.Front
import Middle.Inline.Hyd.Runtimes
import Middle.Inline.Hyd.Text
import Middle.RouteRR.RcB.Front
import Middle.RouteRR.RcM.Ref
import Middle.RouteRR.RcR.Front
import Middle.Typed.Full

/-!
# Hydropus

The main theorems of the compiler. Complete programs to which they are applied are in `proof/HydropusExtra.lean`.

**The driver's default route** (the checked inliner, loops for self tail calls, masked resets, `Nat` functions on tagged
words) is that of `Middle.Inline.Hyd.leanVeirHyd_text`: a text of that route for the program of the compiler `compileK4E` is
the print of a module that is correct. The driver writes `Middle.Inline.Hyd.Route.frontText`, which runs that compiler after
the cheap checks of the source; `Middle.Inline.Hyd.Prep.prep_value` is its theorem. It speaks about the user's program and about the prepared
one that is compiled, with the premises that the driver does not always compute: the check `prepCheckD`, the bound on the run, and the value
of the prepared program.

`leanVeirHyd_of_front` states the theorem for all options, `typedVeirHyd_of_front` for typed sources without an evaluation as
a premise, `leanVeirCntHyd_of_front` for a number runtime that frees.

**The reader of λ□ programs** gives back each program without free variables that the printer writes:
`LBBoundary.Parse.programOf_programSX` on S-expressions, `LBBoundary.Parse.parse_print` on text.
-/
