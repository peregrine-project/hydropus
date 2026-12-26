import PureVeirTest.RtWitness
import Middle.FrontProg.Closed.BigLit
import Middle.RtHandlers.TypedGen
import PureVeir.Proof.PrimArith
import PureVeir.Proof.PrimFixed
import PureVeir.Proof.UIntPassB.Spec64
import PureVeir.Proof.PrimCall

/-!
# The builtins with an emitted function

`xPrimsN`, `xPrimsW`, `xPrims`: the `Nat`, `UInt8`, `UInt16`, `UInt32`, `UInt64` and `USize`
builtins of `specPrims`, each with the function the emitter writes for it. `primsXB`: the check
that every builtin with a function in a module is in `xPrims`, with that function.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure PureVeir.RtHandlers PureVeir

namespace Middle.RtHandlers

/-- The `Nat` builtins, the fixed-width builtins of the specification of the builtins and pass B with fixed-width integers, and the `USize`
builtins, with the emitter's functions for them. -/
def xPrimsN : List (Lean.Name × MFunc) :=
  [(``Nat.add, addFn (mangle (nameStr ``Nat.add))), (``Nat.mul, mulFn (mangle (nameStr ``Nat.mul))),
   (``Nat.decEq, cmpFn (mangle (nameStr ``Nat.decEq)) 0 "lean_nat_big_eq"),
   (``Nat.beq, cmpFn (mangle (nameStr ``Nat.beq)) 0 "lean_nat_big_eq"),
   (``Nat.decLt, cmpFn (mangle (nameStr ``Nat.decLt)) 6 "lean_nat_big_lt"),
   (``Nat.blt, cmpFn (mangle (nameStr ``Nat.blt)) 6 "lean_nat_big_lt"),
   (``Nat.decLe, cmpFn (mangle (nameStr ``Nat.decLe)) 7 "lean_nat_big_le"),
   (``Nat.ble, cmpFn (mangle (nameStr ``Nat.ble)) 7 "lean_nat_big_le"),
   (``Nat.sub, subFn (mangle (nameStr ``Nat.sub))),
   (``Nat.div, divFn (mangle (nameStr ``Nat.div)) "udiv" "c11" "lean_nat_big_div"),
   (``Nat.mod, divFn (mangle (nameStr ``Nat.mod)) "urem" "v9" "lean_nat_big_mod"),
   (``Nat.shiftRight, shrFn (mangle (nameStr ``Nat.shiftRight))),
   (``UInt8.add, uBinFn (mangle (nameStr ``UInt8.add)) 8 "add"),
   (``UInt8.sub, uBinFn (mangle (nameStr ``UInt8.sub)) 8 "sub"),
   (``UInt8.mul, uBinFn (mangle (nameStr ``UInt8.mul)) 8 "mul"),
   (``UInt8.xor, uBinFn (mangle (nameStr ``UInt8.xor)) 8 "xor"),
   (``UInt16.add, uBinFn (mangle (nameStr ``UInt16.add)) 16 "add"),
   (``UInt32.add, uBinFn (mangle (nameStr ``UInt32.add)) 32 "add"),
   (``UInt64.add, uBinFn (mangle (nameStr ``UInt64.add)) 64 "add"),
   (``UInt64.mul, uBinFn (mangle (nameStr ``UInt64.mul)) 64 "mul"),
   (``UInt8.div, uDivFn (mangle (nameStr ``UInt8.div)) 8 true),
   (``UInt64.mod, uDivFn (mangle (nameStr ``UInt64.mod)) 64 false),
   (``UInt64.decEq, uCmpFn (mangle (nameStr ``UInt64.decEq)) 64 0),
   (``UInt32.decLt, uCmpFn (mangle (nameStr ``UInt32.decLt)) 32 6),
   (``UInt64.shiftLeft, uShlFn (mangle (nameStr ``UInt64.shiftLeft)) 64),
   (``UInt64.sub, uBinFn (mangle (nameStr ``UInt64.sub)) 64 "sub"),
   (``UInt64.div, uDivFn (mangle (nameStr ``UInt64.div)) 64 true),
   (``UInt64.land, uBinFn (mangle (nameStr ``UInt64.land)) 64 "and"),
   (``UInt64.lor, uBinFn (mangle (nameStr ``UInt64.lor)) 64 "or"),
   (``UInt64.xor, uBinFn (mangle (nameStr ``UInt64.xor)) 64 "xor"),
   (``UInt64.shiftRight, uShrFn (mangle (nameStr ``UInt64.shiftRight)) 64),
   (``UInt64.decLt, uCmpFn (mangle (nameStr ``UInt64.decLt)) 64 6),
   (``UInt64.decLe, uCmpFn (mangle (nameStr ``UInt64.decLe)) 64 7),
   (``UInt64.complement, uNotFn (mangle (nameStr ``UInt64.complement)) 64),
   (``UInt64.neg, uNegFn (mangle (nameStr ``UInt64.neg)) 64),
   (``UInt8.toNat, toNatFn (mangle (nameStr ``UInt8.toNat)) 8),
   (``UInt16.toNat, toNatFn (mangle (nameStr ``UInt16.toNat)) 16),
   (``UInt32.toNat, toNatFn (mangle (nameStr ``UInt32.toNat)) 32),
   (``UInt8.ofNat, ofNatFn (mangle (nameStr ``UInt8.ofNat)) 8 "lean_uint8_of_big_nat"),
   (``UInt16.ofNat, ofNatFn (mangle (nameStr ``UInt16.ofNat)) 16 "lean_uint16_of_big_nat"),
   (``UInt32.ofNat, ofNatFn (mangle (nameStr ``UInt32.ofNat)) 32 "lean_uint32_of_big_nat"),
   (``UInt64.ofNat, ofNat64Fn (mangle (nameStr ``UInt64.ofNat)) "lean_uint64_of_big_nat"),
   (``UInt64.toNat, toNat64Fn (mangle (nameStr ``UInt64.toNat)) "lean_big_uint64_to_nat"),
   (``Nat.pow, callFn (mangle (nameStr ``Nat.pow)) "lean_nat_pow"),
   (``Nat.shiftLeft, callFn (mangle (nameStr ``Nat.shiftLeft)) "lean_nat_shiftl"),
   (``USize.mul, uBinFn (mangle (nameStr ``USize.mul)) 64 "mul"),
   (``USize.sub, uBinFn (mangle (nameStr ``USize.sub)) 64 "sub"),
   (``USize.ofNat, ofNat64Fn (mangle (nameStr ``USize.ofNat)) "lean_usize_of_big_nat"),
   (``USize.toNat, toNat64Fn (mangle (nameStr ``USize.toNat)) "lean_big_usize_to_nat"),
   (``USize.add, uBinFn (mangle (nameStr ``USize.add)) 64 "add"),
   (``USize.div, uDivFn (mangle (nameStr ``USize.div)) 64 true),
   (``USize.mod, uDivFn (mangle (nameStr ``USize.mod)) 64 false),
   (``USize.land, uBinFn (mangle (nameStr ``USize.land)) 64 "and"),
   (``USize.lor, uBinFn (mangle (nameStr ``USize.lor)) 64 "or"),
   (``USize.xor, uBinFn (mangle (nameStr ``USize.xor)) 64 "xor"),
   (``USize.shiftLeft, uShlFn (mangle (nameStr ``USize.shiftLeft)) 64),
   (``USize.shiftRight, uShrFn (mangle (nameStr ``USize.shiftRight)) 64),
   (``USize.decEq, uCmpFn (mangle (nameStr ``USize.decEq)) 64 0),
   (``USize.decLt, uCmpFn (mangle (nameStr ``USize.decLt)) 64 6),
   (``USize.decLe, uCmpFn (mangle (nameStr ``USize.decLe)) 64 7),
   (``USize.complement, uNotFn (mangle (nameStr ``USize.complement)) 64),
   (``USize.neg, uNegFn (mangle (nameStr ``USize.neg)) 64),
   (``Nat.gcd, callFn (mangle (nameStr ``Nat.gcd)) "lean_nat_gcd"),
   (``Nat.log2, call1Fn (mangle (nameStr ``Nat.log2)) "lean_nat_log2"),
   (``Nat.land, landFn (mangle (nameStr ``Nat.land))),
   (``Nat.lor, lorFn (mangle (nameStr ``Nat.lor))),
   (``Nat.xor, xorFn (mangle (nameStr ``Nat.xor)))]

/-- The other `UInt8`, `UInt16`, `UInt32` builtins of `specPrims` (`primLitW`), with the emitter's
functions for them. -/
def xPrimsW : List (Lean.Name × MFunc) :=
  [(``UInt8.mod, uDivFn (mangle (nameStr ``UInt8.mod)) 8 false),
   (``UInt8.land, uBinFn (mangle (nameStr ``UInt8.land)) 8 "and"),
   (``UInt8.lor, uBinFn (mangle (nameStr ``UInt8.lor)) 8 "or"),
   (``UInt8.shiftLeft, uShlFn (mangle (nameStr ``UInt8.shiftLeft)) 8),
   (``UInt8.shiftRight, uShrFn (mangle (nameStr ``UInt8.shiftRight)) 8),
   (``UInt8.decEq, uCmpFn (mangle (nameStr ``UInt8.decEq)) 8 0),
   (``UInt8.decLt, uCmpFn (mangle (nameStr ``UInt8.decLt)) 8 6),
   (``UInt8.decLe, uCmpFn (mangle (nameStr ``UInt8.decLe)) 8 7),
   (``UInt8.complement, uNotFn (mangle (nameStr ``UInt8.complement)) 8),
   (``UInt8.neg, uNegFn (mangle (nameStr ``UInt8.neg)) 8),
   (``UInt16.sub, uBinFn (mangle (nameStr ``UInt16.sub)) 16 "sub"),
   (``UInt16.mul, uBinFn (mangle (nameStr ``UInt16.mul)) 16 "mul"),
   (``UInt16.div, uDivFn (mangle (nameStr ``UInt16.div)) 16 true),
   (``UInt16.xor, uBinFn (mangle (nameStr ``UInt16.xor)) 16 "xor"),
   (``UInt16.mod, uDivFn (mangle (nameStr ``UInt16.mod)) 16 false),
   (``UInt16.land, uBinFn (mangle (nameStr ``UInt16.land)) 16 "and"),
   (``UInt16.lor, uBinFn (mangle (nameStr ``UInt16.lor)) 16 "or"),
   (``UInt16.shiftLeft, uShlFn (mangle (nameStr ``UInt16.shiftLeft)) 16),
   (``UInt16.shiftRight, uShrFn (mangle (nameStr ``UInt16.shiftRight)) 16),
   (``UInt16.complement, uNotFn (mangle (nameStr ``UInt16.complement)) 16),
   (``UInt16.neg, uNegFn (mangle (nameStr ``UInt16.neg)) 16),
   (``UInt16.decEq, uCmpFn (mangle (nameStr ``UInt16.decEq)) 16 0),
   (``UInt16.decLt, uCmpFn (mangle (nameStr ``UInt16.decLt)) 16 6),
   (``UInt16.decLe, uCmpFn (mangle (nameStr ``UInt16.decLe)) 16 7),
   (``UInt32.sub, uBinFn (mangle (nameStr ``UInt32.sub)) 32 "sub"),
   (``UInt32.mul, uBinFn (mangle (nameStr ``UInt32.mul)) 32 "mul"),
   (``UInt32.div, uDivFn (mangle (nameStr ``UInt32.div)) 32 true),
   (``UInt32.xor, uBinFn (mangle (nameStr ``UInt32.xor)) 32 "xor"),
   (``UInt32.mod, uDivFn (mangle (nameStr ``UInt32.mod)) 32 false),
   (``UInt32.land, uBinFn (mangle (nameStr ``UInt32.land)) 32 "and"),
   (``UInt32.lor, uBinFn (mangle (nameStr ``UInt32.lor)) 32 "or"),
   (``UInt32.shiftLeft, uShlFn (mangle (nameStr ``UInt32.shiftLeft)) 32),
   (``UInt32.shiftRight, uShrFn (mangle (nameStr ``UInt32.shiftRight)) 32),
   (``UInt32.complement, uNotFn (mangle (nameStr ``UInt32.complement)) 32),
   (``UInt32.neg, uNegFn (mangle (nameStr ``UInt32.neg)) 32),
   (``UInt32.decEq, uCmpFn (mangle (nameStr ``UInt32.decEq)) 32 0),
   (``UInt32.decLe, uCmpFn (mangle (nameStr ``UInt32.decLe)) 32 7)]

/-- The builtins of `xPrimsN` and `xPrimsW`, with the emitter's functions for them. -/
def xPrims : List (Lean.Name × MFunc) := xPrimsN ++ xPrimsW

/-- Every builtin of `specPrims` with a function in `fns` is in `xPrims`, with its function. -/
def primsXB (fns : List MFunc) : Bool :=
  specPrims.all fun g =>
    match fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) with
    | none => true
    | some fn => decide ((g, fn) ∈ xPrims)

end Middle.RtHandlers
