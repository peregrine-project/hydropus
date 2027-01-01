import Hydropus.IO.CodeWordData

/-!
# Instances: the data of `powThree`, `sqPair` and `capRec`

`powThree x` is `3 ^ x` modulo 1000003, by the recursor of the numbers (the program `fIter` of the tests). The check `inClassFun` refuses it, so
`code_of_runs_word` is not for it: the model takes neither a recursor as the main term nor the literal 1000003. The kernel does not make the check
`checksB` of it either: the typed environment needs more than 12 GB.
-/

open Lean.Compiler.LCNF EraseProof.MachineEnv

namespace Hydropus.IO.Instance

def powThree (x : Nat) : Nat := Nat.rec 1 (fun _ s => (s * 3) % 1000003) x

#io_source pow := powThree

/-- The source of `powThree`. -/
noncomputable abbrev powU : Middle.Inline.Hyd.Prep.UserSource := userOf pow.source pow.new pow.main

theorem pow_plain : plainB powU.src = true := by decide +kernel

/-- A closure in a pair: the program `fPair` of the tests. -/
def sqPair : Nat → Nat := let p := (fun x => x * x, 4); fun x => p.1 x + p.2

/-- `9 * x`, by four closures: the first captures `x`, and each other one captures the closure before it. -/
def capRec (x : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun y => y + x) (fun _ g y => g (g y)) 3 x

#io_source sq := sqPair
#io_source cap := capRec
#io_class sq := sqPair

noncomputable abbrev sqU : Middle.Inline.Hyd.Prep.UserSource := userOf sq.source sq.new sq.main
noncomputable abbrev capU : Middle.Inline.Hyd.Prep.UserSource := userOf cap.source cap.new cap.main

/-! `opsB2` in three parts: the kernel needs most of its memory for the environment, and with all equations at once it comes to the limit. -/

def moreB₁ (u : Middle.Inline.Hyd.Prep.UserSource) : Bool := genB u fun r =>
  subEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B && mulEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B && shlEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B &&
    powEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B && DivGo.divEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B
def moreB₂ (u : Middle.Inline.Hyd.Prep.UserSource) : Bool := genB u fun r =>
  shrEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B && ModGo.modEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B && GcdFix.gcdEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B &&
    BitFix.bitEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B ``Nat.land and && BitFix.bitEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B ``Nat.lor or &&
    BitFix.bitEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B ``Nat.xor bne
def decB (u : Middle.Inline.Hyd.Prep.UserSource) : Bool := genB u fun r => decOpB 300 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B

theorem opsB2_of_parts {u : Middle.Inline.Hyd.Prep.UserSource} (h1 : moreB₁ u = true) (h2 : moreB₂ u = true) (h3 : decB u = true) : opsB2 u = true := by
  unfold moreB₁ genB at h1
  unfold moreB₂ genB at h2
  unfold decB genB at h3
  unfold opsB2 genB moreEqB
  generalize Middle.Inline.Hyd.Prep.frontGenC (Middle.Inline.Hyd.envFuels none) u.user u.new (Middle.Inline.Hyd.Prep.prepView u.user.view u.new) u.main = x
    at h1 h2 h3 ⊢
  match x, h1, h2, h3 with
  | .ok ⟨r, hr⟩, h1, h2, h3 =>
    simp only [Bool.and_eq_true] at h1 h2 h3 ⊢
    tauto

theorem clo_plain : plainB sqU.src = true ∧ plainB capU.src = true := by decide +kernel

end Hydropus.IO.Instance
