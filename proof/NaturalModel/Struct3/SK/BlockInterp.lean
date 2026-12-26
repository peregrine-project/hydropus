
import NaturalModel.Struct3.SK.IndCtor
import MetaleanExt.StructSemantics.IndCtor
import MetaleanExt.StructSemantics.IWBound

/-!
# The interpretation of inductive blocks, assembled

`blockInterp S R BR : IndInterp M` from the small types `S`, the values of the recursors `R` and
the rules for constructors, recursors, `η` for structures and `ι` (`BlockRules S R`, the open
hypotheses of this construction). The formation rule (`BlockOK.sound_ind`), the constructor rule
(`BlockOK.sound_ctor`), the stability of
validity, `Eq`, `Iff` and `Nonempty` are proved.
-/


namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics

universe w

variable {ζ : Sigs} {ℓ : Nat}


-- (S-free declaration of Metalean used directly)

variable {M : StructModel.{w}} (S : SmallModelK M) (R : RecrSem M)

/-- **The open hypotheses**: the rules for recursors, `η` and `ι` hold for valid blocks. -/
def BlockRules : Prop :=
  ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}, EnvWF E →
    (∀ {ι : IndSig} (η : Head ζ (.inductive ι)), BlockOK S R E H η) →
    ∀ {ℓ : Nat} (ν : Param ℓ → Nat), RecrRules E M H ν

/-- **The interpretation of inductive blocks.** -/
noncomputable def blockInterp (BR : BlockRules S R) : IndInterp M where
  sem E H _ I := blockSem S R E H I
  OK := BlockOK S R
  sound := fun {_ _ _} hE hok {_} ν =>
    have C := BR hE hok ν
    ⟨fun _ _ _ ihps ihis => (hok _).sound_ind ihps ihis,
      fun hΓ hps hfds hrec _ _ ihps ihfds ihrec _ =>
        BlockOK.sound_ctor hE (hok _) hΓ hps hfds hrec ihps ihfds ihrec,
      C.recr, C.etaStruct, C.iota⟩
  there := fun _ X _ _ h => BlockOK.there S R X h
  here hE HS := BlockOK.here S R hE HS
  eqValid η hE hok heq := eqValid_of_blockOK S R hE hok heq

theorem blockInterp_classical (BR : BlockRules S R) : ClassicalInterp (blockInterp S R BR) where
  iffValid η hE hok hiff :=
    iffValid_of_blockOK S R hE (show BlockOK S R _ _ η from hok) hiff
  nonemptyValid η hE hok hne :=
    nonemptyValid_of_blockOK S R hE (show BlockOK S R _ _ η from hok) hne

end NaturalModel.Struct3.SK
