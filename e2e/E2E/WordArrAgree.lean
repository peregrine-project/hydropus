import Asm.Nat.WordArr
import PureVeir.Semantics.WordArr

/-!
# The two definitions of the block step of SHA-256 agree

`AsmNat.WordArr` (the front's table of operations) and `PureVeir/Semantics/WordArr.lean` (the emitter's table) are two copies, since the
front does not depend on the emitter. `absorbL_eq`: they are the same function on every list of numbers.
-/

namespace E2E.WordArrAgree

open AsmNat

theorem packW_eq : ∀ ws, WordArr.packW ws = PureVeir.packW ws
  | [] => rfl
  | w :: ws => by rw [WordArr.packW, PureVeir.packW, packW_eq ws]

/-- The state of the rounds in the other structure. -/
def toP (s : WordArr.St) : PureVeir.Sha256.St := ⟨s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h⟩

theorem rounds_eq : ∀ (ks w : List UInt32) (s : WordArr.St),
    toP (WordArr.rounds ks w s) = PureVeir.Sha256.rounds ks w (toP s)
  | [], _, _ => rfl
  | _ :: ks, w, s => rounds_eq ks (w.drop 1 ++ [WordArr.next w]) _

theorem K_eq : WordArr.K = PureVeir.Sha256.K := rfl

/-- The state after the rounds, added to the state before. -/
def addSt (h : List UInt32) (s : PureVeir.Sha256.St) : Vector UInt32 8 :=
  #v[h.getD 0 0 + s.a, h.getD 1 0 + s.b, h.getD 2 0 + s.c, h.getD 3 0 + s.d, h.getD 4 0 + s.e, h.getD 5 0 + s.f, h.getD 6 0 + s.g,
    h.getD 7 0 + s.h]

attribute [local irreducible] WordArr.rounds PureVeir.Sha256.rounds in
theorem step_eq (h w : List UInt32) : WordArr.step h w = PureVeir.Sha256.step h w :=
  have e : ∀ ks s, addSt h (toP (WordArr.rounds ks w s)) = addSt h (PureVeir.Sha256.rounds ks w (toP s)) :=
    fun ks s => congrArg (addSt h) (rounds_eq ks w s)
  (e WordArr.K ⟨h.getD 0 0, h.getD 1 0, h.getD 2 0, h.getD 3 0, h.getD 4 0, h.getD 5 0, h.getD 6 0, h.getD 7 0⟩).trans
    (by rw [K_eq]; rfl)

theorem absorb_eq (xs : List (List UInt64)) : WordArr.absorb xs = PureVeir.Sha256.absorb xs := by
  unfold WordArr.absorb PureVeir.Sha256.absorb
  rw [step_eq]

/-- **The block step of the front is the one of the emitter**, on every list of numbers. -/
theorem absorbL_eq (xs : List Nat) : WordArr.absorbL xs = PureVeir.shaCall.natF xs := by
  unfold WordArr.absorbL PureVeir.ArrCall.natF
  rw [packW_eq, absorb_eq]
  rfl

end E2E.WordArrAgree
