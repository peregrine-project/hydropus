import Hydropus.Univ.PartialInd
import MetaleanExt.StructSemantics.IndIndep

/-!
# The rules of the recursors at one instance

The recursor rule, `η` for structures and `ι` for a head that is valid at the instance (`BlockOK`), in a model with universes at some levels
only. The proofs are those of the original, elaborated again with `BlockSnd` for the block instead of the soundness of the environment before it.
-/

set_option autoImplicit false
set_option Elab.async false

universe w

open Metalean

partial_module MetaleanExt.StructSemantics.LamTele MetaleanExt.StructSemantics.IndRecr

partial_source MetaleanExt.StructSemantics.IndRecr with
  "semTele_of_sound hE HS hctx" => "semTele_of_sound hE (HS.recs s c f) hctx"

partial_source MetaleanExt.StructSemantics.IndRecrRule skip EtaIotaRules EtaIotaOpen blockRules_of consistency_of_inaccessibles_cases with
  "(∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν) →\n    ∀ {ℓ : Nat} (ν : Param ℓ → Nat) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ι.nlevels → Level ℓ}\n" =>
    "∀ {ℓ : Nat} (ν : Param ℓ → Nat) {ls : Fin ι.nlevels → Level ℓ}, (BlockSnd E₀ M H₀ I₀ fun i => (ls i).eval ν) →\n    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}\n"
  "hC pre hX hE hE₀ HS ν hΓ" => "hC pre hX hE hE₀ ν HS hΓ"

partial_both MetaleanExt.StructSemantics.PiTransport MetaleanExt.StructSemantics.TeleGen MetaleanExt.StructSemantics.IndCase

partial_transport Metalean.StructSemantics.Block.IdxOK

namespace Pm.Metalean.StructSemantics.Block

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ι : IndSig} {I : Inductive ζ ι} {us : Fin ι.nlevels → ℕ}
  {pv : Fin ι.nparams → M.Obj}

theorem tgt_idxOK (_ : EnvWF E) (_ : InductiveWF E I) (HS : BlockSnd E M H I us) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {fv : Fin (ι.ctors s c).nfields → M.Obj} (hF : FieldsOK E M H I us pv s c fv) : IdxOK E M H I us pv ⟨s, tgt E M H I us pv s c fv⟩ :=
  HS.target s c pv fv hF

theorem srcIdx_idxOK (_ : EnvWF E) (_ : InductiveWF E I) (HS : BlockSnd E M H I us) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (fv : Fin (ι.ctors s c).nfields → M.Obj) (f : Fin (ι.ctors s c).nrecFields) (tv : Fin ((ι.ctors s c).recursiveArity f) → M.Obj)
    (htv : CtxVal E M H us (I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele) (Fin.append (Fin.append pv fv) tv)) :
    IdxOK E M H I us pv (srcIdx E M H I us pv s c fv f tv) :=
  HS.source s c pv fv f tv htv

end Pm.Metalean.StructSemantics.Block

partial_module MetaleanExt.StructSemantics.IndIdx

partial_source MetaleanExt.StructSemantics.IndIdx with
  "mem_sortVal_iff.1" => "mem_sortVal_iff.mp"

partial_both MetaleanExt.StructSemantics.IndCaseFields MetaleanExt.StructSemantics.IndCaseRec MetaleanExt.StructSemantics.IndCaseIH
  MetaleanExt.StructSemantics.IndCaseIHTele MetaleanExt.StructSemantics.IndCaseType

partial_source MetaleanExt.StructSemantics.IndCaseRule skip blockRules_of_etaIota consistency_of_inaccessibles_etaIota with
  "hE₀ HS ℓ ν n Γ ls l ps" => "hE₀ ℓ ν ls HS n Γ l ps"

partial_source MetaleanExt.StructSemantics.IndEta skip IotaRule IotaOpen etaIotaOpen_of_iota consistency_of_inaccessibles_iota with

partial_both MetaleanExt.StructSemantics.IndIota

partial_source MetaleanExt.StructSemantics.IndIotaRule skip iotaOpen_of_indep consistency_of_inaccessibles_indep with
  "HeadSound E M H us → I.Subsingleton" => "BlockSnd E M H I us → I.Subsingleton"
  "caseRule S pre hX hE hE₀ HS ν hΓ" => "caseRule S pre hX hE hE₀ ν HS hΓ"

partial_source MetaleanExt.StructSemantics.IndIndep skip consistency_of_inaccessibles_struct with
  "(soundness_env M H us hE HS hty hctx (Fin.init δ) hinit).2" => "((HS.fields s c (count + 1) hcount).2 _ hty _ hinit).2"
  "mem_sortVal_iff.1" => "mem_sortVal_iff.mp"
