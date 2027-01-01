import Middle.Inline.Arr.ImplN
import Middle.Inline.Arr.ImplO
import Middle.Inline.Arr.ImplS
import Middle.Inline.Arr.ImplW

/-!
# The equations

`f._hydropus_eq : @f = @g` says that the function `g`, which has code, is Lean's function `f`. The front `.kernel` finds it by its name
(`Repl.replace`) and puts `g` in place of `f`; Lean's kernel checks the proof that the program has the same value. The front `.compiler` puts `g` in
place of an `@[extern]` function `f` (`implIn`, `Front.lean`).

**The environment of the user has to contain this module**, since the replacements are made there. So it imports only modules that need no more than Lean's
core library, and no word becomes reserved by it. `Hydropus/Command.lean` imports it, and the shell tool adds it to the imports of a file.

If `g` belongs to an operation of a primitive type (`primImpls`) it is linked to a builtin: the records are in `RecA.lean` and `RecB.lean`. The other
functions here are ordinary code over the operations or over numbers. The equations of words and characters are not needed for a correct program, but the
definitions of Lean compute the powers `2 ^ w` in each run. That of `Nat.log2` is in `ImplN.lean`.
-/

namespace Middle.Inline.Arr

/-! ## Words and characters -/

theorem _root_.UInt8.ofNat._hydropus_eq : @UInt8.ofNat = @ImplW.ofNat8 := ImplW.ofNat8_eq
theorem _root_.UInt16.ofNat._hydropus_eq : @UInt16.ofNat = @ImplW.ofNat16 := ImplW.ofNat16_eq
theorem _root_.UInt32.ofNat._hydropus_eq : @UInt32.ofNat = @ImplW.ofNat32 := ImplW.ofNat32_eq
theorem _root_.UInt64.ofNat._hydropus_eq : @UInt64.ofNat = @ImplW.ofNat64 := ImplW.ofNat64_eq
theorem _root_.UInt8.ofNatLT._hydropus_eq : @UInt8.ofNatLT = @ImplW.ofLT8 := ImplW.ofLT8_eq
theorem _root_.UInt16.ofNatLT._hydropus_eq : @UInt16.ofNatLT = @ImplW.ofLT16 := ImplW.ofLT16_eq
theorem _root_.UInt32.ofNatLT._hydropus_eq : @UInt32.ofNatLT = @ImplW.ofLT32 := ImplW.ofLT32_eq
theorem _root_.UInt64.ofNatLT._hydropus_eq : @UInt64.ofNatLT = @ImplW.ofLT64 := ImplW.ofLT64_eq
theorem _root_.Char.ofNat._hydropus_eq : @Char.ofNat = @ImplW.charOfNat := ImplW.charOfNat_eq

/-! ## Arrays

`Array.size` has no equation: propositions mention it, so a replacement would change types; its own definition has the code of the operation. -/

theorem _root_.Array.push._hydropus_eq : @Array.push = @ImplK.push := ImplK.push_eq
theorem _root_.Array.get!Internal._hydropus_eq : @Array.get!Internal = @Impl.getB := Impl.getB_eq
theorem _root_.Array.getInternal._hydropus_eq : @Array.getInternal = @ImplK.getI := ImplK.getI_eq
theorem _root_.Array.set._hydropus_eq : @Array.set = @ImplK.set := ImplK.set_eq
theorem _root_.Array.set!._hydropus_eq : @Array.set! = @ImplK.setB := ImplK.setB_eq
theorem _root_.Array.pop._hydropus_eq : @Array.pop = @ImplK.pop := ImplK.pop_eq
theorem _root_.Array.replicate._hydropus_eq : @Array.replicate = @Impl.rep := Impl.rep_eq
theorem _root_.Array.mkEmpty._hydropus_eq : @Array.mkEmpty = @Impl.empty := Impl.mkEmpty_eq
theorem _root_.Array.emptyWithCapacity._hydropus_eq : @Array.emptyWithCapacity = @Impl.empty := Impl.emptyWithCapacity_eq
/-- `#[x, y]` is `[x, y].toArray`. -/
theorem _root_.List.toArray._hydropus_eq : @List.toArray = @ImplK.ofList := ImplK.ofList_eq

/-! Code that opens an array, or builds one from its contents. -/

theorem _root_.Array.mk._hydropus_eq : @Array.mk = @ImplK.ofList := ImplO.mk_eq
theorem _root_.Array.toList._hydropus_eq : @Array.toList = @ImplO.toL := ImplO.toL_eq
theorem _root_.Array.casesOn._hydropus_eq : @Array.casesOn = @ImplO.casesA := ImplO.casesA_eq
theorem ImplO.consA._hydropus_eq : @ImplO.consA = @ImplK.ofList := ImplO.mk_eq

/-! ## Byte arrays

`ByteArray.copySlice`, `ByteArray.decEq` and the functions that take a proof or a machine word as the index are ordinary code over the operations. -/

theorem _root_.ByteArray.get!._hydropus_eq : @ByteArray.get! = @ImplB.getB := ImplB.getB_eq
theorem _root_.ByteArray.get._hydropus_eq : @ByteArray.get = @ImplB.get := ImplB.get_eq
theorem _root_.ByteArray.uget._hydropus_eq : @ByteArray.uget = @ImplB.uget := ImplB.uget_eq
theorem _root_.ByteArray.push._hydropus_eq : @ByteArray.push = @ImplB.push := ImplB.push_eq
theorem _root_.ByteArray.set!._hydropus_eq : @ByteArray.set! = @ImplB.setB := ImplB.setB_eq
theorem _root_.ByteArray.set._hydropus_eq : @ByteArray.set = @ImplB.set := ImplB.set_eq
theorem _root_.ByteArray.uset._hydropus_eq : @ByteArray.uset = @ImplB.uset := ImplB.uset_eq
theorem _root_.ByteArray.emptyWithCapacity._hydropus_eq : @ByteArray.emptyWithCapacity = @ImplB.empty := ImplB.empty_eq
theorem _root_.ByteArray.append._hydropus_eq : @ByteArray.append = @ImplB.append := ImplB.append_eq
theorem _root_.ByteArray.extract._hydropus_eq : @ByteArray.extract = @ImplB.extract := ImplB.extract_eq
theorem _root_.ByteArray.copySlice._hydropus_eq : @ByteArray.copySlice = @ImplB.copySlice := ImplB.copySlice_eq
theorem _root_.ByteArray.decEq._hydropus_eq : @ByteArray.decEq = @ImplB.decEq := ImplB.decEq_eq

/-! Code that opens a byte array, or builds one from its contents. -/

theorem _root_.ByteArray.mk._hydropus_eq : @ByteArray.mk = @ImplO.mkB := ImplO.mkB_eq
theorem _root_.ByteArray.data._hydropus_eq : @ByteArray.data = @ImplO.dataB := ImplO.dataB_eq
theorem _root_.ByteArray.casesOn._hydropus_eq : @ByteArray.casesOn = @ImplO.casesB := ImplO.casesB_eq
theorem ImplO.consB._hydropus_eq : @ImplO.consB = @ImplO.mkB := ImplO.mkB_eq

end Middle.Inline.Arr
