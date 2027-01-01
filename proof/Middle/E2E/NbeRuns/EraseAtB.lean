import Middle.E2E.NbeLits
import Middle.E2E.RunParts
open KleeneReal.Nbe NaturalModel.E4.Gen.Mach in
theorem KleeneReal.Nbe.run.atB : atsB run.ds run.lu run.S run.sws ((run.at.drop 20).take 20) = true := by decide +kernel
