import Hydropus.Print.LlvmFindings
import Hydropus.Print.MlirProof
import LBBoundary.Parse.Program
import LBoxEntry.RouteEq
import LcnfProof.PassBN.FuelS
import Middle.ComposeK.Iface18.EndCmp
import Middle.ComposeK.Iface19.EndCF
import Middle.ComposeK.Iface19.EndLit
import Middle.ComposeK.Iface19.EndRB
import Middle.ComposeK.PrimBits.Value
import Middle.ComposeK.PrimP1.EndGcd
import Middle.ComposeK.PrimP1.Log2.End
import Middle.Inline.Hyd.Front
import Middle.Inline.Hyd.Runtimes
import Middle.Inline.Hyd.Text
import Middle.ComposeK.Own.End
import Middle.RouteRR.RcB.Front
import Middle.RouteRR.RcM.Ref
import Middle.RouteRR.RcR.Front
import Middle.Typed.Full

/-!
# Hydropus

The main theorems of the compiler, and complete programs to which they are applied.

**The driver's default route** (the checked inliner, loops for self tail calls, masked resets, `Nat` functions on tagged
words) is that of `Middle.Inline.Hyd.leanVeirHyd_text`: a text of that route for the program of the compiler `compileK4E` is
the print of a module that is correct. The driver writes `Middle.Inline.Hyd.Route.frontText`, which runs that compiler after
the cheap checks of the source; `Middle.Inline.Hyd.Prep.prep_value` is its theorem. It speaks about the user's program and about the prepared
one that is compiled, with the premises that the driver does not always compute: the check `prepCheckD`, the bound on the run, and the value
of the prepared program.

`leanVeirHyd_of_front` states the theorem for all options, `typedVeirHyd_of_front` for typed sources without an evaluation as
a premise, `leanVeirCntHyd_of_front` for a number runtime that frees. The programs `gcd` and `log2`, which use Lean's
`Nat.gcd` and `Nat.log2`, are `Middle.Prim.Gcd.lean_veir_gcd` and `Middle.Prim.Log2.lean_veir_log2`; those of
`Nat.land`, `Nat.lor`, `Nat.xor` and `Nat.shiftRight` are `Middle.Prim.Bits.lean_veir_land`, `lean_veir_lor`,
`lean_veir_xor` and `lean_veir_shiftRight`.

**The reader of λ□ programs** gives back each program without free variables that the printer writes:
`LBBoundary.Parse.programOf_programSX` on S-expressions, `LBBoundary.Parse.parse_print` on text.
-/
