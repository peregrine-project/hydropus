import Middle.E2E.EnvSteps
import Middle.E2E.NbeData
import NaturalModel.LBEvalFuel.Reflect

/-!
# The literals of the checks of the checker

`cl.tlm`: the declarations of the model `nfP` without the first `m` heads. `cl.atm`: their environment. `fr.tlm`, `fr.atm`: the same for the program that the
compiler reads. `run.*`: the parts of the erased program (`runM_of_parts`). Compiled code proposes them; they are data. The modules in `NbeRuns/` check them.

**The modules `NbeRuns/Cl*`, `NbeRuns/Fr*` are generated.** After a change of a cut, run `lake env lean --run E2E/NbeLits.lean` in `proof/Middle`; it writes them
again. After a change of the checker nothing has to be written: the literals are made again at each build, and `cl_prog`, `fr_prog` (`NbeChecks.lean`) fail if
they are not those of `nfP` and `nfU`.
-/

set_option autoImplicit false

namespace KleeneReal.Nbe
open Lean Hydropus.IO.Instance Hydropus.IO.Fold Middle.E2E.EnvSteps NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach

/-- The cuts, the oldest first, for modules of at most 60 s and 8 GB. The first eight heads of `cl` are theorems. -/
def clCuts : List Nat := #[167, 130, 111, 99, 88, 84, 83, 76, 72, 68, 57, 50, 42, 37, 32, 27, 26, 25, 22, 13, 12, 8, 7, 6, 5, 4, 3, 2, 1, 0].toList
def frCuts : List Nat := #[152, 111, 94, 87, 86, 78, 72, 55, 42, 37, 32, 28, 22, 17, 12, 7, 4, 2, 0].toList

deriving instance ToExpr for WfM
deriving instance ToExpr for SelfM

run_elab do
  let (u, D) ← dataOf ``chkMain
  let P := classP (modelView D) (modelNames D)
  let s := (storedOf (← getEnv) u (modelNames D)).src
  addLits (`KleeneReal.Nbe.cl) P
  addLits (`KleeneReal.Nbe.fr) s.P
  let .ok (_, g) := litsQ 300 1000 P | throwError "the environment is refused"
  let some (decls, lenv, tb) := runM s.view s.cfg s.e | throwError "the eraser refuses"
  let (some lu, some ub) := (decEnv (natTest? lenv) lenv, decC (natTest? lenv) tb) | throwError "no decoding"
  let (eqs, sws) := eqnsOf s.view s.cfg decls lu
  let ds := declsIn P (decls ++ eqs)
  let S := (findS ds lu sws s.e ub.1).filter fun a => (bodyOf? lu (toKername a.1)).isSome
  let add := fun (n : String) (e : Lean.Expr) => do addAbbrev (`KleeneReal.Nbe.run ++ .mkSimple n) (← Meta.inferType e) e
  add "decls" (toExpr decls)
  add "lenv" (toExpr lenv)
  add "tb" (toExpr tb)
  add "lu" (toExpr lu)
  add "ub" (toExpr ub.1)
  add "ds" (toExpr ds)
  add "S" (toExpr S)
  add "sws" (toExpr sws)
  add "at" (toExpr (S.map fun a => (a, youngB g.B a.1)))

theorem cl.h167 : Middle.Prim.LitAt cl.tl167 cl.at167 := litAt_empty
theorem fr.h152 : Middle.Prim.LitAt fr.tl152 fr.at152 := litAt_empty

end KleeneReal.Nbe

open KleeneReal.Nbe in
/-- Writes the modules of the runs, one for each cut. Each imports the one before, so that a run starts from a theorem. -/
def main : IO Unit := do
  for (x, y, cuts) in [("Cl", "cl", clCuts), ("Fr", "fr", frCuts)] do
    let mut old := "NbeLits"
    for (a, b) in cuts.zip cuts.tail do
      IO.FS.writeFile s!"E2E/NbeRuns/{x}{b}.lean" s!"import Middle.E2E.{old}\n#env_run KleeneReal.Nbe.{y} {a} {b}\n"
      old := s!"NbeRuns.{x}{b}"
