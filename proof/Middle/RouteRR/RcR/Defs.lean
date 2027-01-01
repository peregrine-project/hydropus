import Middle.RouteRR.RcM.Front
import PureVeir.Proof.RcRlink.FrontS
import PureVeir.Proof.Gate.Full
import PureVeir.Proof.Gate.UniqRun

/-!
# The emitter with borrowing, reset and reuse as the last step of the route: definitions

`compileProgRCBR` of the kind `K : Kd` (`Kd.br`: masked resets), with the built module. The linked side `RcRt` and the built module `VBuilt`
are shared with the other emitters.

* `srcDs ds`: the program that the emitter gets: the wrapped program after pure-veir's pass `nmP`, in which a closure takes one argument at a time and
  no name is bound twice. (The emitters of `Rc0` and `RcB` have another one, `Rc0.srcDs`.)
* `cntR K ds`: the counted program of the passes.
* `rcCheckX fc ds X`: the check of `ds` and of a counted program `X`, with the fuel `fc`.
* `rcCheckR0 K ds`: the same for the counted program of the passes, with the fuel that this program needs (`fuelR`): the gate.
* `emitBuildRCR0 K ds`: the emitter, then `buildModule`.
* `VeirNumMR0`: the conclusion.

No check speaks of the sizes of objects: the emitted reset and reuse read the number of fields from the header.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren
open E2E.NatW E2E.NatE2E

namespace Middle.RouteRR.RcR

open Middle.RouteRR.Rc0 (RcRt eV)
open Middle.RouteRR.RcM (VBuilt buildC)

/-- **The program that the emitter gets**: the front's program with its wrappers, after `nmP`. The pass changes no result (`callDecl_srcB`) and has no
condition. -/
def srcDs (ds : Array (Decl .impure)) : List (Decl .impure) := Uniq.nmP (wrapDs ds)

/-- The counted program that the passes of the emitter give for `ds`. -/
def cntR (K : Kd) (ds : Array (Decl .impure)) : Cnt := cntOf eV LcnfProof.PassB.mainName (srcDs ds) K

/-- The fuel of the gate: the depth of the counted program. So no program is refused because a body is deep. -/
def fuelR (X : Cnt) : Nat := Gate.depP X.dr

/-- **The check of the λpure program and of the counted program `X`.** -/
def rcCheckX (fc : Nat) (ds : Array (Decl .impure)) (X : Cnt) : Bool :=
  rcCheckR fc eV LcnfProof.PassB.mainName (srcDs ds) X

/-- **The gate**: the check of the counted program of the passes, and the check of the emitted functions. -/
def rcCheckR0 (K : Kd) (ds : Array (Decl .impure)) : Bool :=
  let X := cntR K ds
  rcCheckR (fuelR X) eV LcnfProof.PassB.mainName (srcDs ds) X && rcOutR LcnfProof.PassB.mainName X

/-- **The emitter with reset and reuse, and `buildModule`.** -/
def emitBuildRCR0 (K : Kd) (ds : Array (Decl .impure)) : Option VBuilt :=
  match emitR eV LcnfProof.PassB.mainName (srcDs ds) K with
  | .ok C => buildC C
  | .error _ => none

/-- **The conclusion**: VeIR's run of the built module returns the box of `n` and every heap object that the run
allocated is freed, or the model of the module with reuse fails at every fuel and level. A cell that is used again is
one object. The model runs the module's own `lean_nat_overflow_mul` (`ovfOf`) and fails where that does not return the
box of a product below `2^63` with only dead new objects. It fails also where an object gets its `2^32`-th reference:
`pg_inc` then asks the allocator for `2^64 - 1` bytes. -/
def VeirNumMR0 (rt : RcRt) (l : Nat) (X : Cnt) (q : VBuilt) (n : Nat) : Prop :=
  (∃ r, interpretSym (q.M rt) E2E.rootSym #[] (q.m₀ rt l) = .ok r ∧ RunFreed n (q.m₀ rt l) r) ∨
  ∀ fi fuel lv, ∃ op, @knotRCN (ovfOf (q.M rt)) E2E.Tm fi
    (fueled (fuel + 4) (tableIR LcnfProof.PassB.mainName X)) lv E2E.rootSym #[] (q.m₀ rt l) = .fail op

end Middle.RouteRR.RcR
