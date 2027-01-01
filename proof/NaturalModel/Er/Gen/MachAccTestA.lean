import NaturalModel.Er.Gen.MachAccTest

-- the other programs of `progsA` are in `MachAccTestC`
run_cmd GenMachTest.runAccs (GenMachTest.progsA.filter fun p => p.1 == ``GenWalkBuildTest.pTr)
