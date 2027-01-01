import Middle.Inline.Accept.ReadsOK
import Middle.Inline.Accept.KernOK

/-!
# The pass `kernels` on programs with `Prim.subShift` and `Prim.subMulAddShift`

For each program, with the pass in the route or run by hand: the class and `noKernels` hold after the passes, the model answers every call, the module is the one for numbers of
any size, and its text names neither C function. **Without the pass** (`without := ["kernels"]`, `optimize := false`) `emit` refuses that module, since the model does not answer
the call (`Accept.kernels_unanswered`), and writes the simple one, with the reason in `o.why`.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.PassB (mkDecl letV mainName)
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcLink PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Gate PureVeir.Proof.RcRlink
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.Inline.Hyd.Kern (kernW)
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs)

namespace Middle.Inline.Accept.KernTest

def v (n : Nat) : FVarId := ⟨.num `v n⟩

/-- The call of the operation `f` on numbers. -/
def callK (f : Name) (ns : Array Nat) : Array (Decl .impure) :=
  let last : Code .impure := letV (v 9) (.fap f (ns.mapIdx fun i _ => .fvar (v i))) (.return (v 9))
  #[mkDecl mainName List.nil ((ns.mapIdx fun i n => (i, n)).foldr (fun p k => letV (v p.1) (.lit (.nat p.2)) k) last)]

/-- A closure over `f` with the first number, applied to the others. -/
def closK (f : Name) (n : Nat) (ns : Array Nat) : Array (Decl .impure) :=
  let last : Code .impure := letV (v 8) (.pap f #[.fvar (v 7)]) (letV (v 9) (.fvar (v 8) (ns.mapIdx fun i _ => .fvar (v i))) (.return (v 9)))
  #[mkDecl mainName List.nil (letV (v 7) (.lit (.nat n)) ((ns.mapIdx fun i n => (i, n)).foldr (fun p k => letV (v p.1) (.lit (.nat p.2)) k) last))]

/-- The comparison of the variables 0 and 2. -/
def isZero : LetDecl .impure where
  fvarId := v 3
  binderName := `x
  type := .const `UInt8 List.nil
  value := .fap ``Nat.beq #[.fvar (v 0), .fvar (v 2)]

/-- `go n a = if n = 0 then a else go (n - 1) (f …)`, where the arguments of `f` are `a` and then `n`: the optimiser does not compute it. -/
def loopK (f : Name) (ar n a : Nat) : Array (Decl .impure) :=
  let step : Code .impure := letV (v 4) (.lit (.nat 1)) (letV (v 5) (.fap ``Nat.sub #[.fvar (v 0), .fvar (v 4)])
    (letV (v 6) (.fap f ((Array.replicate ar (.fvar (v 0))).set! 0 (.fvar (v 1)))) (letV (v 7) (.fap `go #[.fvar (v 5), .fvar (v 6)]) (.return (v 7)))))
  #[mkDecl mainName List.nil (letV (v 0) (.lit (.nat n)) (letV (v 1) (.lit (.nat a)) (letV (v 2) (.fap `go #[.fvar (v 0), .fvar (v 1)]) (.return (v 2))))),
    mkDecl `go (List.cons (v 0) (List.cons (v 1) List.nil)) (letV (v 2) (.lit (.nat 0)) (.let isZero (.cases ⟨`UInt8, LcnfProof.PassB.tobjTy, v 3,
        #[.ctorAlt (E2E.NatW.boolAltInfo false) step, .ctorAlt (E2E.NatW.boolAltInfo true) (.return (v 1))]⟩)))]

/-- The number that the program returns. -/
def value (ds : Array (Decl .impure)) : Option Nat :=
  match LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) 400 mainName with
  | .ok (.num n) => some n
  | _ => none

/-- The text names one of the two C functions. -/
def namesC (s : String) : Bool := (s.splitOn "prim_sub").length > 1

/-- The class and `noKernels` after the passes, the calls that the model does not answer, and of the output `big`, and whether the text names a C function. -/
def look (c : Hydropus.Config) (ds : Array (Decl .impure)) : Option (Bool × Bool × List String × Bool × Bool) :=
  let ds' := c.route.pureDs ds
  match emitR eV mainName (srcDs ds') c.route.kind, Hydropus.emit c ds with
  | .ok C, .ok o => some (classB c.route.natTag ds', noKernels ds', unansweredOn c.route ds' C, o.big, namesC o.text)
  | _, _ => none

def good : Option (Bool × Bool × List String × Bool × Bool) := some (true, true, List.nil, true, false)

/-! ## The values stay -/

#guard value (callK `Prim.subShift #[100, 4, 3]) = some 12
#guard value (kernW {} (callK `Prim.subShift #[100, 4, 3])) = some 12
#guard value (kernW {} (callK `Prim.subMulAddShift #[20, 7, 5, 3, 2])) = some 17
#guard value (kernW {} (closK `Prim.subShift 100 #[4, 3])) = some 12
#guard value (kernW {} (closK `Prim.subMulAddShift 20 #[7, 5, 3, 2])) = some 17
#guard value (loopK `Prim.subShift 3 3 (10 ^ 15)) = value (kernW {} (loopK `Prim.subShift 3 3 (10 ^ 15)))
#guard value (loopK `Prim.subMulAddShift 5 3 (10 ^ 15)) = value (kernW {} (loopK `Prim.subMulAddShift 5 3 (10 ^ 15)))
#guard (value (loopK `Prim.subMulAddShift 5 3 (10 ^ 15))).isSome

/-! ## The module for numbers of any size, without the optimiser and with it -/

#guard look plain (kernW {} (callK `Prim.subShift #[100, 4, 3])) = good
#guard look plain (kernW {} (callK `Prim.subMulAddShift #[20, 7, 5, 3, 2])) = good
#guard look plain (kernW {} (closK `Prim.subShift 100 #[4, 3])) = good
#guard look plain (kernW {} (closK `Prim.subMulAddShift 20 #[7, 5, 3, 2])) = good
#guard look plain (kernW {} (loopK `Prim.subShift 3 3 (10 ^ 15))) = good
#guard look {} (kernW {} (loopK `Prim.subShift 3 3 (10 ^ 15))) = good
#guard look {} (kernW {} (loopK `Prim.subMulAddShift 5 3 (10 ^ 15))) = good
#guard look { io := .function } (kernW {} (loopK `Prim.subMulAddShift 5 3 (10 ^ 15))) = good

/-- After the passes the main function reaches one of the two functions of `Hyd/Kern.lean`. -/
def called (c : Hydropus.Config) (ds : Array (Decl .impure)) : Bool :=
  let R := reachD mainName (srcA (c.route.pureDs ds))
  R.contains Hyd.Kern.nSS || R.contains Hyd.Kern.nSM

/-! The optimiser puts the two short functions in the place of their calls. The emitter does not write a function that nothing calls. -/

#guard called plain (kernW {} (loopK `Prim.subMulAddShift 5 3 (10 ^ 15)))
#guard !called {} (kernW {} (loopK `Prim.subShift 3 3 (10 ^ 15)))
#guard !called {} (kernW {} (loopK `Prim.subMulAddShift 5 3 (10 ^ 15)))

/-! ## The premise of `noKernels_kern`, also for a second run -/

#guard ready (loopK `Prim.subShift 3 3 (10 ^ 15))
#guard ready (kernW {} (loopK `Prim.subShift 3 3 (10 ^ 15)))
#guard ready (({} : Hydropus.Config).route.pureDs (kernW {} (closK `Prim.subShift 100 #[4, 3])))
#guard !ready ((callK `Prim.subShift #[100, 4, 3]).push (mkDecl Hyd.Kern.nSM List.nil (.return (v 0))))

/-! ## The route has the pass -/

#guard look {} (loopK `Prim.subShift 3 3 (10 ^ 15)) = good
#guard look {} (loopK `Prim.subMulAddShift 5 3 (10 ^ 15)) = good
#guard look {} (closK `Prim.subMulAddShift 20 #[7, 5, 3, 2]) = good
#guard look { io := .function } (loopK `Prim.subShift 3 3 (10 ^ 15)) = good
#guard !called {} (loopK `Prim.subShift 3 3 (10 ^ 15))
#guard hasKernels ({} : Hydropus.Config).route

/-! ## Without the pass -/

/-- The options without the pass, and those without the optimiser. -/
def noPass : Hydropus.Config := { without := ["kernels"] }
def noOpt : Hydropus.Config := { optimize := false }

#guard look noPass (loopK `Prim.subShift 3 3 (10 ^ 15)) = some (true, false, List.cons "prim_sub_shift" List.nil, false, true)
#guard look noOpt (loopK `Prim.subShift 3 3 (10 ^ 15)) = some (true, false, List.cons "prim_sub_shift" List.nil, false, true)
#guard look noPass (loopK `Prim.subMulAddShift 5 3 (10 ^ 15)) = some (true, false, List.cons "prim_sub_mul_add_shift" List.nil, false, true)
#guard look { noPass with io := .function } (loopK `Prim.subShift 3 3 (10 ^ 15)) = some (true, false, List.cons "prim_sub_shift" List.nil, false, true)

/-- Why the module for numbers of any size is refused. -/
def why (c : Hydropus.Config) (ds : Array (Decl .impure)) : Option String := (Hydropus.emit c ds).toOption.bind (·.why)

#guard why noPass (loopK `Prim.subShift 3 3 (10 ^ 15)) = some (unansweredMsg (List.cons "prim_sub_shift" List.nil))
#guard why noOpt (loopK `Prim.subShift 3 3 (10 ^ 15)) = some (unansweredMsg (List.cons "prim_sub_shift" List.nil))
#guard why { noPass with io := .function } (loopK `Prim.subShift 3 3 (10 ^ 15)) = some (unansweredMsg (List.cons "prim_sub_shift" List.nil))
#guard why {} (loopK `Prim.subShift 3 3 (10 ^ 15)) = none

/-! ## A program without a kernel, and one where a name is taken, stay -/

#guard (kernW {} (callK ``Nat.add #[1, 2])).size = 1
#guard (kernW {} ((callK `Prim.subShift #[100, 4, 3]).push (mkDecl Hyd.Kern.nSM List.nil (.return (v 0))))).size = 2

end Middle.Inline.Accept.KernTest
