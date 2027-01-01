import NaturalModel.Er.Gen.RecCertTest
import NaturalModel.Er.Gen.QuotEnvProgs

/-! Programs with quotients over one table of checked recursive definitions (`inClassC`), in the default setting: the premise of
`value_of_erase_lib`. The table has entries for `dbl`, `sumQ`, `build` and the functions of the library that they use. -/

namespace QuotEnvTest

def goodT : List Lean.Name :=
  [``pZero, ``pSucc, ``pDbl, ``pMkEta, ``pLiftEta, ``pOver, ``pPair, ``pMap, ``pPoly, ``pFun, ``pList, ``pBuild, ``pBox, ``pSort1,
    ``pSetoid, ``pTwo, ``pMk', ``pLiftOn, ``pPolyQ, ``pTwoU, ``pLiftFun, ``pFew, ``pQQ]
def badT : List Lean.Name := [``pTyQ, ``pSort0]

run_cmd Lean.Elab.Command.liftTermElabM <| RecCertTest.checkC GenWalkBuildTest.cfgU goodT badT .nil

end QuotEnvTest
