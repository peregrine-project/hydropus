import Hydropus.FeaturesClass
import Hydropus.NumProof

/-!
# The number of a program by a proof

`numPrfB` accepts a proof of `ack 1 1 = 3`, and refuses it for the number 4. `numB` finds no number: the relation of `ack` is not `<` on `Nat`.
The decreases are proved by terms, so the environment of the class stays small.
-/

set_option autoImplicit false

namespace Hydropus.AccNumTest

open Lean Meta Elab Erasure EraseProof NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach GenMachTest Hydropus.FeaturesClass

def ack : Nat → Nat → Nat
  | 0, m => m + 1
  | n + 1, 0 => ack n 1
  | n + 1, m + 1 => ack n (ack (n + 1) m)
termination_by n m => (n, m)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

def pAckS : Nat := ack 1 1
theorem pAckS_num : pAckS = 3 := by
  simp [pAckS, ack]

-- the premises of `compile_correct_num_prf` for the proof `pAckS_num`, and that the evaluation (`numB`) gives no number
run_cmd Command.liftTermElabM do
  let (u, v, note) ← classData (.const ``pAckS .nil)
  unless note.isEmpty do throwError note
  let s := u.src
  let k := EraseProof.ProgModel.SlowW.wOff + 3000
  let ((), (_, order)) := (((classNames v s.cfg s.e).reverse ++ [``pAckS_num]).forM (GenWalkBuildTest.visit v)).run ({}, #[])
  let ns := order.toList.reverse
  unless inClass k ns v s && boxB s do throwError "the class refuses"
  let prf : Lean.Expr := .const ``pAckS_num .nil
  unless numPrfB k 3 prf ns v s do throwError "the proof is refused"
  if numPrfB k 4 prf ns v s then throwError "another number is accepted"
  if numB k 1000 ns v s then throwError "the evaluation gives the number"

end Hydropus.AccNumTest
