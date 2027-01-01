import Hydropus.FeaturesClass

/-! Programs of `Features.lean` that satisfy the computed premises (part 6 of 6), and three small programs with operations that keep
their Lean body. -/

run_cmd Hydropus.FeaturesClass.expectHold true "arithmetic subtypes mutualFunctions"

namespace Hydropus.FeaturesClass

def pPred : Nat := Nat.pred 7
def pPredF : Nat := (List.map Nat.pred (3 :: 5 :: .nil)).foldr Nat.add 0
def pBlt : Nat := if Nat.blt 3 5 then 10 else 20

run_cmd Lean.Elab.Command.liftTermElabM do
  for n in ``pPred :: ``pPredF :: ``pBlt :: .nil do
    let v ← survey false n
    unless v.rn && !v.box do throwError "{v}"

end Hydropus.FeaturesClass
