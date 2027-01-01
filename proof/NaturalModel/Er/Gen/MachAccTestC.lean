import NaturalModel.Er.Gen.MachAccTest

run_cmd GenMachTest.runAccs (GenMachTest.progsA.filter fun p => p.1 != ``GenWalkBuildTest.pTr)
run_cmd GenMachTest.runBads ``GenMachTest.pOps
