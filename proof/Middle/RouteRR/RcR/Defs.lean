import Middle.RouteRR.RcM.Front
import PureVeir.Proof.RcRlink.FrontS

/-!
# The emitter with borrowing, reset and reuse as the last step of the route: definitions

`compileProgRCBR` of the kind `K : Kd` (`Kd.br`: masked resets), with the built module. The emitted program `srcDs`, the
linked side `RcRt` and the built module `VBuilt` are shared with the other emitters.

* `cntR K ds`: the counted program of the passes. They are `partial`: compiled code evaluates it, the kernel does not.
* `rcCheckX fc fs A ds X`: the check of `ds` and of a counted program `X`, with a table `A` of the sizes. For given
  `X` and `A` the kernel computes it.
* `rcCheckR0 K ds`: the same for the counted program of the passes and the table that `solve` finds: the gate.
* `emitBuildRCR0 K ds`: the emitter, then `buildModule`.
* `BudgetR ds`: every run of the evaluator with sizes costs less than `2^32` references.
* `VeirNumMR0`: the conclusion.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren
open E2E.NatW E2E.NatE2E

namespace Middle.RouteRR.RcR

open Middle.RouteRR.Rc0 (RcRt eV srcDs)
open Middle.RouteRR.RcM (VBuilt buildC)

/-- The counted program that the passes of the emitter give for `ds`. -/
def cntR (K : Kd) (ds : Array (Decl .impure)) : Cnt := cntOf eV LcnfProof.PassB.mainName (srcDs ds) K

/-- **The check of the λpure program and of the counted program `X`**, with the table `A` of the sizes. -/
def rcCheckX (fc fs : Nat) (A : Tab) (ds : Array (Decl .impure)) (X : Cnt) : Bool :=
  rcCheckT fc fs A eV LcnfProof.PassB.mainName (srcDs ds) X

/-- **The gate**: the check of the counted program of the passes, with the table that `solve` finds, and the check of
the emitted functions. The fuel bounds the depth of a body; at 1000 the program `va_magma` is rejected for its size. -/
def rcCheckR0 (K : Kd) (ds : Array (Decl .impure)) : Bool :=
  let X := cntR K ds
  rcCheckS 100000 100000 200 eV LcnfProof.PassB.mainName (srcDs ds) X && rcOutR LcnfProof.PassB.mainName X

/-- **The emitter with reset and reuse, and `buildModule`.** -/
def emitBuildRCR0 (K : Kd) (ds : Array (Decl .impure)) : Option VBuilt :=
  match emitR eV LcnfProof.PassB.mainName (srcDs ds) K with
  | .ok C => buildC C
  | .error _ => none

/-- The references of every run, bounded: the counters are 32-bit words. Resets and reuses are charged. -/
def BudgetR (ds : Array (Decl .impure)) : Prop := BudgetS eV LcnfProof.PassB.mainName (srcDs ds)

/-- A computation, at the fuel `n`, that gives `BudgetR ds`. -/
def budgetR0B (n : Nat) (ds : Array (Decl .impure)) : Bool := budgetB n eV LcnfProof.PassB.mainName (srcDs ds)

theorem budgetR0B_sound {n : Nat} {ds : Array (Decl .impure)} (h : budgetR0B n ds = true) : BudgetR ds :=
  budgetB_sound h

/-- **The conclusion**: VeIR's run of the built module returns the box of `n` and every heap object that the run
allocated is freed, or the model of the module with reuse fails at every fuel and level. A cell that is used again is
one object. The model runs the module's own `lean_nat_overflow_mul` (`ovfOf`) and fails where that does not return the
box of a product below `2^63` with only dead new objects. -/
def VeirNumMR0 (rt : RcRt) (l : Nat) (X : Cnt) (q : VBuilt) (n : Nat) : Prop :=
  (∃ r, interpretSym (q.M rt) E2E.rootSym #[] (q.m₀ rt l) = .ok r ∧ RunFreed n (q.m₀ rt l) r) ∨
  ∀ fi fuel lv, ∃ op, @knotRCN (ovfOf (q.M rt)) E2E.Tm fi
    (fueled (fuel + 4) (tableIR LcnfProof.PassB.mainName X)) lv E2E.rootSym #[] (q.m₀ rt l) = .fail op

end Middle.RouteRR.RcR
