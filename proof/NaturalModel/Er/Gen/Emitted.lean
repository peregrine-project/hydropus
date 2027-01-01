import NaturalModel.Er.Gen.Oracles
import NaturalModel.Tower.Value

/-!
# The certificate of an emitted program from its declarations

`certG_of_models`: in a model of the environment with the interpretation of the blocks by the emitted
constructors, the certificate `CertG` follows from the declarations of the constructors (`DeclOK`), the
names, the given constants and `SrcTiedG`. `certG_of_emitted`: every axiom-free extension of
`ClassicalEnv.E` has such a model. The laws of the constructors, of the case splits, of the quotients
and of the constants, and the correctness of the oracles and measures are no premises.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK
open NaturalModel.Struct3.SK.GP (SKX)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}
  {ζ : Sigs}

/-- **The certificate in a model of the environment.** -/
theorem certG_of_models {nf : NameFam} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {N : Names ζ}
    {A : AllowG ζ} {G : GivenSet ζ} (hE : EnvWF E)
    (hM : Models (Multi.QL hm hi ρ) (IndG hm hi nf) E H) (hD : DeclOK ρ N A)
    (hN : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (z : ZPat ι.nlevels),
      A.ctor η z ∨ A.cas η z → N.ctor η = nf.at E η)
    (hG : GivenRealG E H (SR hm hi ρ) N G) (hsrc : SrcTiedG E ρ.lenv (genSys E ρ N A) G) :
    CertG E H (SR hm hi ρ) (genR E H) (genSys E ρ N A) G := by
  have hok := hM.ok hE
  have HS : HeadSound E (MR hm hi ρ) H ν0 := headSound_of_ok hE hok ν0
  exact ⟨hE, HS,
    sysOK_gen hE HS (fun ηeq he => IndInterp.eqValid _ _ hE (hok.ind _) he)
      (fun η us pv => child_wf hE (hok.ind η) us pv) N A,
    blockLaws_of_models hm hi hE hM hD hN, hG, hsrc⟩

/-- **The certificate of an emitted program**: for every axiom-free extension of `ClassicalEnv.E`. The
given constants have to be realised in every model; the premise is empty if no constant is given. -/
theorem certG_of_emitted {nf : NameFam} {E : Env ζ} {N : Names ζ} {A : AllowG ζ} {G : GivenSet ζ}
    (hE : EnvWF E) (pre : ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hD : DeclOK ρ N A)
    (hN : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (z : ZPat ι.nlevels),
      A.ctor η z ∨ A.cas η z → N.ctor η = nf.at E η)
    (hG : ∀ H, Models (Multi.QL hm hi ρ) (IndG hm hi nf) E H → GivenRealG E H (SR hm hi ρ) N G)
    (hsrc : SrcTiedG E ρ.lenv (genSys E ρ N A) G) :
    ∃ H, Models (Multi.QL hm hi ρ) (IndG hm hi nf) E H ∧
      CertG E H (SR hm hi ρ) (genR E H) (genSys E ρ N A) G := by
  obtain ⟨H, hM⟩ := NaturalModel.Struct3.SK.asmKK_models_of_classical_extension hm hi
    (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ) (WG hm hi nf) pre hax hE
  exact ⟨H, hM, certG_of_models hm hi hE hM hD hN (hG H hM) hsrc⟩

end NaturalModel.E4.Gen
