import NaturalModel.Er.Gen.WalkBuildSrc

/-! Tests of `acceptAll`: refused programs, with the first check that refuses. -/

open Lean NaturalModel.E4.Gen GenWalkBuildTest

run_cmd Elab.Command.liftTermElabM do
  refuses ``pAdd cfgK id "environment: quotient"
  refuses ``pEv cfgU (·.map fun | .quotInfo q => modelDecl (.quotInfo q) | .axiomInfo a => modelDecl (.axiomInfo a) | c => c)
    "environment: definition"
  refuses ``pAddE cfgU (·.map modelDecl) "erased program"
  -- with the theorem `thm12` the program is accepted; if `P` has it as an axiom, then it is refused
  accepts ``pAx cfgU false
  refuses ``pAx cfgU (·.map fun
    | .thmInfo t => if t.name == ``thm12 then .axiomInfo { t.toConstantVal with isUnsafe := false } else modelDecl (.thmInfo t)
    | c => modelDecl c) "axioms"
run_cmd Elab.Command.liftTermElabM do
  -- the equations and the definition of the main term are needed
  refuses ``pAdd cfgU (fun P => (P.filter fun c => !(c.name matches .str _ "eq_def")).map modelDecl) "erased program"
  refuses ``pAdd cfgU (fun P => (P.filter (·.name != ``pAdd)).map modelDecl) "main term"
