import NaturalModel.Er.Gen.InClassSrc

/-! Test of the class: the largest program in the class. -/

open InClassTest Lean

run_cmd Elab.Command.liftTermElabM <| checkClass [(``pFin, "")]
