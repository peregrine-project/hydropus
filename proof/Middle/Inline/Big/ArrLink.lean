import Middle.Inline.Big.ArrRt

/-!
# From the contract that a verified kernel meets to the premise of the theorem of the command

`ArrExt` asks for each kernel on arrays that a text names the `KernelSpec` of its primitive: on words with allowed bits, under the guard on memories
(`guardOracle`). A verified compiler proves a contract of machine code, `Meets I k c` of pure-veir's directory `Link`. Its theorem `link_holds` gives from this and
from `Linked` (what is assumed between machine and VeIR) the contract `OracleMeets` of the linked function, with the frame: no byte changes outside of the regions that
are written, so no other object. `sha256Spec_of_meets` there gives a `KernelSpec` for the block step of SHA-256. **This file has the rest of the way**, and does not
state a contract of machine code again:

* `arrExt_of`: for every entry of the table a `KernelSpec` on a larger domain is enough.
* `arrExt_sha`: the premise `h` is the conclusion of `sha256Spec_of_meets` at `f = shaF`, word for word.

`Hydropus/IO/ReturnsLink.lean` uses the modules of `Link`: there linked code that meets its contract also returns.
-/

open Veir Veir.Data PureVeir PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Mpn (guardOracle)

namespace Middle.Inline.Big

/-- A linked function. -/
abbrev LinkedFn := Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)

/-- **The premise `ArrExt` from the contracts of the linked functions**: each kernel that the text names is linked, and its function meets the `KernelSpec` of the
primitive on a domain `D` that has all words with allowed bits. -/
theorem arrExt_of {ext : ByteArray → Option LinkedFn} {K : List ByteArray}
    (h : ∀ A ∈ arrCalls, sym A.kernel ∈ K → ∃ g D, ext (sym A.kernel) = some g ∧ (∀ x, Prim.Arr.domOf A x → D x) ∧
      (Prim.Arr.sigOf A).KernelSpec A.kernel D (Prim.Arr.funOf A) (fun _ => g)) : ArrExt ext K := fun A hA hK => by
  obtain ⟨g, D, hg, hD, hs⟩ := h A hA hK
  exact ⟨g, hg, Prim.StubSig.kernelSpec_guard.mpr fun m hi _ dst x vs hd hp => hs m hi dst x vs (hD x hd) hp⟩

/-! ## SHA-256 -/

/-- A word with allowed bits of SHA-256 is below `2 ^ 32`. -/
theorem lt_of_mask {w : UInt64} (h : w &&& ~~~(0xffffffff : UInt64) = 0) : w.toNat < 2 ^ 32 := by
  have h1 : w.toNat &&& 0xffffffff00000000 = 0 := by
    have := congrArg UInt64.toNat h
    rwa [UInt64.toNat_and] at this
  have h2 : (w.toNat &&& 0xffffffff00000000) >>> 32 = w.toNat >>> 32 := by
    rw [Nat.shiftRight_and_distrib, show (0xffffffff00000000 : Nat) >>> 32 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    have := w.toNat_lt
    omega
  rw [h1, Nat.zero_shiftRight, Nat.shiftRight_eq_div_pow] at h2
  omega

/-- The block step of SHA-256 on vectors of words, as pure-veir's table has it. -/
def shaF (x : Vector UInt64 8) (y : Vector UInt64 16) : Vector UInt64 8 := shaCall.f [x.toList, y.toList]

/-- **The premise of the theorem of the command from the contract of the linked block step.** `h` is the conclusion of `sha256Spec_of_meets` (pure-veir,
`Link/Check.lean`) for `f = shaF`, the names `Words` and `rc = true`: on words below `2 ^ 32` the function fails, or it writes the new state and changes no other
byte. `hx`: this function is the linked one. -/
theorem arrExt_sha {ext : ByteArray → Option LinkedFn} {K : List ByteArray} {g : LinkedFn} (hx : ext (sym shaCall.kernel) = some g)
    (h : ({ args := [.arr `Words 8, .arr `Words 16], res := .arr `Words 8, mode := .inPlace 0, rc := true } : Prim.StubSig).KernelSpec shaCall.kernel
      (fun x => (∀ w ∈ Vector.toList x.1, UInt64.toNat w < 2 ^ 32) ∧ ∀ w ∈ Vector.toList x.2.1, UInt64.toNat w < 2 ^ 32)
      (fun x => shaF x.1 x.2.1) (fun _ => g)) : ArrExt ext K := by
  refine arrExt_of fun A hA _ => ?_
  obtain rfl : A = shaCall := by simpa [arrCalls] using hA
  exact ⟨g, _, hx, fun x hd => ⟨fun w hw => lt_of_mask (hd.1 w hw), fun w hw => lt_of_mask (hd.2.1 w hw)⟩, h⟩

end Middle.Inline.Big
