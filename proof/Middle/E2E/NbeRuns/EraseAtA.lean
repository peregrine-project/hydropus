import Middle.E2E.NbeLits
import Middle.E2E.RunParts
open KleeneReal.Nbe NaturalModel.E4.Gen.Mach in
theorem KleeneReal.Nbe.run.atA : atsB run.ds run.lu run.S run.sws (run.at.take 20) = true := by decide +kernel
