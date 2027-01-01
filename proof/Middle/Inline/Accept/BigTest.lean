import Middle.Inline.Accept.ReadsOK

/-!
# Tests of the check of the field offsets

By evaluation, no theorems. A function of the class reads the field `i` of its argument. Up to `i = 268435454` the text has `gepB` and `buildModule` gives a module; from
`268435455` on the offset does not fit in 32 bits, so `gepB` is false and `buildModule` gives none. So `gepB` cannot be left out of `modW_class`.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.PassB (mkDecl letV mainName)
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs)
open Middle.RouteRR.RcM (buildC)

namespace Middle.Inline.Accept

/-- The main function calls a function that reads the field `i` of its argument. -/
def readField (i : Nat) : Array (Decl .impure) :=
  let v (n : Nat) : FVarId := ⟨.num `v n⟩
  #[mkDecl mainName List.nil (letV (v 0) (.lit (.nat 7)) (letV (v 1) (.fap `f #[.fvar (v 0)]) (.return (v 1)))),
    mkDecl `f (List.cons (v 0) List.nil) (letV (v 1) (.oproj i (v 0)) (.return (v 1)))]

/-- The class, `gepB`, `modW`, and whether `buildModule` gives a module, for the module with its own number functions; `none`: the emitter refuses the program. -/
def readFieldB (i : Nat) : Option (Bool × Bool × Bool × Bool) :=
  let r : Route := ({} : Hydropus.Config).route
  match emitR eV mainName (srcDs (readField i)) r.kind with
  | .error _ => none
  | .ok C =>
    let B := bigC r.direct r.natTag r.loops C
    some (classB r.natTag (readField i), gepB B.module, modW B.module, (buildC B).isSome)

#guard readFieldB 0 = some (true, true, true, true)
#guard readFieldB 268435454 = some (true, true, true, true)
#guard readFieldB 268435455 = some (true, false, false, false)

/-! ## `printableB` is no consequence of the other premises

A function named `llvm.foo`: the class, `noKernels`, `noOwn` and `gepB` hold, and `printableB` is false, so `emit` does not write the module for numbers of any size
(`big_printable`). With the name `foo` all five are true. -/

/-- The class, `noKernels`, `noOwn`, `gepB` and `printableB` of the printed module, for a call of a function named `f`; `none`: the emitter refuses the program. -/
def printB (f : Name) : Option (Bool × Bool × Bool × Bool × Bool) :=
  let c : Hydropus.Config := {}
  let ds := callName f
  match emitR eV mainName (srcDs ds) c.route.kind with
  | .error _ => none
  | .ok C => some (classB c.route.natTag ds, noKernels ds, noOwn ds, gepB (bigC c.route.direct c.route.natTag c.route.loops C).module,
      Hydropus.Print.printableB (printedC c C).module)

#guard printB `foo = some (true, true, true, true, true)
#guard printB `llvm.foo = some (true, true, true, true, false)

end Middle.Inline.Accept
