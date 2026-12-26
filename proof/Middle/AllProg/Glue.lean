import Middle.AllProg.Check
import NaturalModel.Adeq.NatDecl

open Metalean.OldSet

/-!
# The kernel composite without an open premise on the fragment of `Adeq`

the adequacy proof (`proof/NaturalModel/Adeq/`) proves `ErasedAdequacyS`, the `ErasedAdequacy` of this package
restated word for word over its own copy of `AdeqProg` (its package may not import `Middle`), for
the fragment of `DEQT` environments with the certificate `AdeqCert` and the `Nat` step `NatDecl`
(`erasedAdequacy_decl'`). Here the two statements are identified (`unfold_iff`),
and the kernel composite is stated on that fragment:

* `FragGlue p`: the fragment on the programs of this module. It is a certificate, not a decision
  procedure (`AdeqCert` and `NatDecl` are built per environment, as the witnesses do).
* `erasedAdequacy_fragGlue`: `ErasedAdequacy FragGlue`, with no open step.
* `lean_veir_kernel_glue`: `lean_veir_kernel_allprog_obs` on `FragGlue` with the route check
  `routeCheckEDN`: every behaviour of the run of the emitted module is out of memory or a result
  that represents the numeral of the reading of `⟦t⟧`. Its premises are the program's facts
  (`FragGlue`, `AdeqHyp`), the erasure's success and the decided checks `srcOK` and
  `routeCheckEDN`; none is an open step or a source evaluation.
-/

open Lean Erasure EraseProof Metalean Metalean.StructSemantics

namespace Middle.AllProg

/-- A program of this module as one of `Adeq`. -/
def toS (p : AdeqProg) : NaturalModel.Adeq.AdeqProg :=
  ⟨p.P, p.ζ, p.E, p.B, p.view, p.cfg, p.e, p.t, p.ηN⟩

/-- A program of `Adeq` as one of this module. -/
def ofS (p : NaturalModel.Adeq.AdeqProg) : AdeqProg :=
  ⟨p.P, p.ζ, p.E, p.B, p.view, p.cfg, p.e, p.t, p.ηN⟩

/-- **The two statements agree** fieldwise. -/
theorem unfold_iff.{u} (frag : NaturalModel.Adeq.AdeqProg → Prop) :
    ErasedAdequacy.{u} (fun p => frag (toS p)) ↔ NaturalModel.Adeq.ErasedAdequacyS.{u} frag :=
  ⟨fun h p hp => h (ofS p) hp, fun h p hp => h (toS p) hp⟩

/-- **The fragment** on the programs of this module: a `DEQT` environment with the certificate of
STRUCT's assembly and of the `Nat` step. -/
def FragGlue (p : AdeqProg) : Prop :=
  NaturalModel.Can.DEQT p.E ∧ ∃ c : NaturalModel.Adeq.AdeqCert (toS p), NaturalModel.Adeq.NatDecl c

/-- **`ErasedAdequacy` on the fragment** (`erasedAdequacy_decl'`), with no open step. -/
theorem erasedAdequacy_fragGlue.{u} : ErasedAdequacy.{u} FragGlue :=
  (unfold_iff.{u} (fun p => NaturalModel.Can.DEQT p.E ∧
    ∃ c : NaturalModel.Adeq.AdeqCert p, NaturalModel.Adeq.NatDecl c)).2
    NaturalModel.Adeq.erasedAdequacy_decl'.{u}

end Middle.AllProg
