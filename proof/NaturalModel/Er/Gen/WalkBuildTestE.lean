import NaturalModel.Er.Gen.WalkBuildSrc
import NaturalModel.Er.Gen.WalkRecTest

/-! Tests of `acceptAll` with the default setting of `structural`: a recursive call has fewer arguments than the unfolding
equation. The equation gives an equation between functions (`eqnAt_snd`), and the fixpoint is checked at the arguments that
all calls have. -/

set_option autoImplicit false

namespace GenWalkEtaTest

open Lean GenWalkBuildTest

def app2 (f : Nat → Nat) (x : Nat) : Nat := f (f x)
/-- The call is an argument of another function. -/
def hoS : Nat → Nat → Nat | 0, k => k + 1 | n + 1, k => app2 (hoS n) k
/-- Two arguments fewer. -/
def ho2 : Nat → Nat → Nat → Nat | 0, a, b => a + b | n + 1, a, b => app2 (Function.const Nat (ho2 n) 0 a) b
/-- The recursion runs on the second argument, and the third one is missing. -/
def hoM (c : Nat) : List Nat → Nat → Nat | .nil, k => k + c | .cons x xs, k => app2 (hoM c xs) (k + x)
mutual
def evH : Nat → Nat → Nat | 0, k => k | n + 1, k => app2 (odH n) k
def odH : Nat → Nat → Nat | 0, k => k + 1 | n + 1, k => app2 (evH n) k
end

def pHo : Nat := hoS 2 1
def pHo2 : Nat := ho2 1 2 3
def pHoM : Nat := hoM 1 (1 :: 2 :: .nil) 3
/-- The function goes to a recursive function of the library. -/
def hoL : Nat → List Nat → Nat | 0, _ => 0 | n + 1, l => (List.map (hoL n) (l :: l :: .nil)).length
/-- The equation has one argument, and the branches are functions. -/
def hoT : List Nat → Nat → Nat | .nil => fun k => k | .cons x xs => fun k => hoT xs (k + x)

def pEvH : Nat := evH 2 1
def pHoL : Nat := hoL 1 .nil
def pHoT : Nat := hoT (1 :: 2 :: .nil) 3

run_cmd Elab.Command.liftTermElabM do for n in [``pHo, ``pHo2, ``pHoM, ``pEvH, ``pHoL, ``pHoT] do accepts n cfgU true

/-! Refused: a call at the same argument and at a larger one, where β drops the call from the kernel term; and wrong bodies. -/
def hoE (n k : Nat) : Nat := (fun _ => match n with | 0 => k | m + 1 => app2 (hoE m) k) (hoE n)
def hoG : Nat → Nat → Nat | 0, k => k | n + 1, k => (fun _ => app2 (hoG n) k) (hoG (n + 2))
def pHoE : Nat := hoE 2 1
def pHoG : Nat := hoG 2 1

run_cmd Elab.Command.liftTermElabM do
  GenWalkRecTest.refusesFn ``pHoE (``hoE :: .nil)
  GenWalkRecTest.refusesFn ``pHoG (``hoG :: .nil)
  -- the declared argument of the recursion is not one that all calls have; the body without its last abstraction
  GenWalkRecTest.refusesBody ``pHo ``hoS fun | .fix (⟨n, b, _⟩ :: .nil) 0 => .fix (⟨n, b, 2⟩ :: .nil) 0 | t => t
  GenWalkRecTest.refusesBody ``pHo ``hoS fun
    | .fix (⟨n, .lambda x (.lambda _ b), r⟩ :: .nil) 0 => .fix (⟨n, .lambda x b, r⟩ :: .nil) 0
    | t => t

end GenWalkEtaTest
