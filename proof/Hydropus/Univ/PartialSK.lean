import Hydropus.Univ.PartialEnv
import NaturalModel.Struct3.SK.IndIndep

/-!
# Blocks whose codes depend on the block, at one instance

The files `Struct3/SK/Ind*.lean` prove the rules of the inductive blocks for codes that depend on the block and its arguments (`SmallModelK`):
the realizers of a tree need such codes. Here they are elaborated again for models with universes at some levels only, with the edits of
`PartialInd.lean` and `PartialRules.lean`: the block is sound at one instance (`BlockSnd`).
-/

set_option autoImplicit false
set_option Elab.async false

universe w

open Metalean

-- the names without a model, for the texts below
namespace Pm.Metalean.StructSemantics
export _root_.Metalean.StructSemantics (IW stepP stepE envWF_of_snoc entryWF_of_snoc level_uniq)
namespace IW
export _root_.Metalean.StructSemantics.IW (sup rec)
end IW
end Pm.Metalean.StructSemantics

partial_transport NaturalModel.Struct3.SK.SmallModelK NaturalModel.Struct3.SK.SmallModelK.codeK NaturalModel.Struct3.SK.SmallModelK.codeKEquiv
  NaturalModel.Struct3.SK.SmallModelK.toSmallModel

/-- The small types of a model with codes chosen per block. -/
abbrev Pm.NaturalModel.Struct3.SK.SmallModelK.Small {M : Pm.Metalean.StructSemantics.StructModel.{w}}
    (S : Pm.NaturalModel.Struct3.SK.SmallModelK M) (k : ℕ) (X : Type w) : Prop := S.toSmallModel.Small k X

partial_module NaturalModel.Struct3.SK.IndBlock NaturalModel.Struct3.SK.IndWF

partial_source NaturalModel.Struct3.SK.IndWF skip levelsLE_of_teleWF with
  "levelsLE_of_teleWF hE HS hP hpar ((hI.ctors s c).ordinaryTeleAux _ _)" =>
    "levelsLE_of_teleWF hP ((hI.ctors s c).ordinaryTeleAux _ _) (HS.fields s c _ _)"
  "levelsLE_of_teleWF hE HS hP' hord ((hI.ctors s c).recursive f).tele" =>
    "levelsLE_of_teleWF hP' ((hI.ctors s c).recursive f).tele (HS.recs s c f)"

partial_transport NaturalModel.Struct3.SK.blockSem

namespace Pm.NaturalModel.Struct3.SK

open Pm.Metalean.StructSemantics

variable {M : StructModel.{w}} (S : SmallModelK M) (R : RecrSem M)

/-- The validity of the head of a block at the instance `us`. -/
def BlockOK {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M) {ι : IndSig} (η : Head ζ (.inductive ι)) (us : Fin ι.nlevels → ℕ) : Prop :=
  ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ M) (I₀ : Inductive ζ₀ ι) (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as),
    η = Head.here.map pre.sigs ∧ (H₀.snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀)).ExtendsP pre.sigs H ∧
      EnvWF (E₀.snoc (.inductive I₀)) ∧ BlockSnd E₀ M H₀ I₀ us

theorem BlockOK.there {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig} {H : HeadSem ζ M} {H₂ : HeadSem (ζ.snoc sig) M}
    (X : H.Extends H₂) {ι : IndSig} {η : Head ζ (.inductive ι)} {us : Fin ι.nlevels → ℕ} (h : BlockOK S R E H η us) :
    BlockOK S R (E.snoc entry) H₂ η.there us := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, hη, hX, hE₀, HS⟩ := h
  exact ⟨ζ₀, E₀, H₀, I₀, Env.Prefix.step pre, by subst hη; rfl, hX.step X, hE₀, HS⟩

theorem BlockOK.here {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig} {I : Inductive ζ ι} {us : Fin ι.nlevels → ℕ}
    (hE : EnvWF (E.snoc (.inductive I))) (HS : BlockSnd E M H I us) :
    BlockOK S R (E.snoc (.inductive I)) (H.snoc (sig := .inductive ι) (blockSem S R E H I)) .here us :=
  ⟨_, E, H, I, Env.Prefix.refl, rfl, HeadSem.ExtendsP.refl _, hE, HS⟩

end Pm.NaturalModel.Struct3.SK

partial_module NaturalModel.Struct3.SK.IndInterp

partial_source NaturalModel.Struct3.SK.IndInterp with
  "is₁ i)) :\n    Sound E M H ν Γ (.ind η s ls" => "is₁ i)) (hg : M.Good ((E.get η).block.level{ls}.eval ν)) :\n    Sound E M H ν Γ (.ind η s ls"
  "tyVal_mem_sortVal _ (by rw [Level.eval_inst]; rfl)" => "tyVal_mem_sortVal _ (hlev ▸ hg) (by rw [Level.eval_inst]; rfl)"

partial_transport NaturalModel.Struct3.SK.ctxVal_map NaturalModel.Struct3.SK.den_block NaturalModel.Struct3.SK.ctxVal_block
  NaturalModel.Struct3.SK.indVal_zero

partial_source NaturalModel.Struct3.SK.IndClassical skip nonemptyValid_of_blockOK mem_den_imp iffValid_of_blockOK with
  "(hok : BlockOK S R E H η)\n    (heq : (E.get η).block = Eq.block) : EqValid H η" =>
    "{us : Fin 1 → Nat} (hok : BlockOK S R E H η us)\n    (heq : (E.get η).block = Eq.block) : EqValid H η us"
  "intro us ps is h0 h1 h2" => "intro hg ps is h0 h1 h2"
  "exact tyVal_mem_sortVal _ rfl\n    · rw [den_var]\n      exact h1" => "exact tyVal_mem_sortVal _ hg rfl\n    · rw [den_var]\n      exact h1"

partial_both NaturalModel.Struct3.SK.IndCtor
