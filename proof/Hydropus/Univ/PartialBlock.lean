import Hydropus.Univ.PartialSound
import MetaleanExt.StructSemantics.IndWF
import MetaleanExt.StructSemantics.CtxSubst

/-!
# Blocks at one instance

The theorems on inductive blocks use that the environment `E₀` before the block is sound at all levels. In a model with universes at some
levels only this is false: the block has instances at the other levels. What they need is the soundness of the parts of the block at the
instance in question. `BlockSnd` says this: each entry of the telescopes of the block denotes a type of its level (`TeleSnd`), and the target
indices of the constructors and the indices of the recursive fields are valid.
-/

set_option autoImplicit false
set_option Elab.async false

universe w

open Metalean

partial_module MetaleanExt.StructSemantics.EnvPrefix MetaleanExt.StructSemantics.Quotient MetaleanExt.StructSemantics.CtxSubst
  MetaleanExt.StructSemantics.SmallModel MetaleanExt.StructSemantics.IndBlock MetaleanExt.StructSemantics.IndWF

namespace Pm.Metalean.StructSemantics

variable {ζ : Sigs} (E : Env ζ) (M : StructModel.{w}) (H : HeadSem ζ M)

/-- Each entry of the telescope is sound as a type, at each level that it has. -/
def TeleSnd {ℓ : ℕ} (ν : Param ℓ → ℕ) {a : ℕ} (Γ₀ : Ctx ζ ℓ 0 a) : {b : ℕ} → Ctx ζ ℓ a b → Prop
  | _, .nil => True
  | _, .snoc Δ t => TeleSnd ν Γ₀ Δ ∧ ∀ u, E[Γ₀ ++ Δ] ⊢ t : .sort u → Sound E M H ν (Γ₀ ++ Δ) t t (.sort u)

/-- **The parts of the block `I` are sound at the instance `us`.** -/
structure BlockSnd {ι : IndSig} (I : Inductive ζ ι) (us : Fin ι.nlevels → ℕ) : Prop where
  indices : ∀ s, TeleSnd E M H us I.params (I.indices s)
  fields : ∀ s c count h, TeleSnd E M H us I.params ((I.ctors s c).ordinaryTeleAux count h)
  recs : ∀ s c f, TeleSnd E M H us (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive f).tele
  target : ∀ s c (pv : Fin ι.nparams → M.Obj) fv, Block.FieldsOK E M H I us pv s c fv →
    CtxVal E M H us (I.params ++ I.indices s) (Fin.append pv (Block.tgt E M H I us pv s c fv))
  source : ∀ s c (pv : Fin ι.nparams → M.Obj) (fv : Fin (ι.ctors s c).nfields → M.Obj) f
    (tv : Fin ((ι.ctors s c).recursiveArity f) → M.Obj),
    CtxVal E M H us (I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele) (Fin.append (Fin.append pv fv) tv) →
    CtxVal E M H us (I.params ++ I.indices ((ι.ctors s c).recursiveTarget f)) (Fin.append pv fun i =>
      den E M H us (I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele)
        (((I.ctors s c).recursive f).indices i) (Fin.append (Fin.append pv fv) tv))

variable {E M H}

theorem levelsLE_of_teleWF {ℓ : ℕ} {ν : Param ℓ → ℕ} {k : ℕ} {P : Level ℓ → Prop} (hP : ∀ u, P u → u.eval ν ≤ k + 1) {a : ℕ}
    {Γ₀ : Ctx ζ ℓ 0 a} : ∀ {b : ℕ} {Δ : Ctx ζ ℓ a b}, TeleWF E P Γ₀ Δ → TeleSnd E M H ν Γ₀ Δ → LevelsLE E M H ν k Γ₀ Δ := by
  intro b Δ hWF
  induction hWF with
  | nil => exact fun _ => trivial
  | snoc hΔ ht ih =>
    intro hS
    refine ⟨ih hS.1, fun δ hδ => ?_⟩
    obtain ⟨u, hu, ht⟩ := ht
    have hm := (hS.2 u ht δ hδ).2
    rw [den_sort] at hm
    obtain ⟨c, hc⟩ := mem_sortVal_iff.mp hm
    exact ⟨_, hP u hu, c, hc⟩

end Pm.Metalean.StructSemantics

partial_source MetaleanExt.StructSemantics.IndWF skip levelsLE_of_teleWF with
  "levelsLE_of_teleWF hE HS hP hpar ((hI.ctors s c).ordinaryTeleAux _ _)" =>
    "levelsLE_of_teleWF hP ((hI.ctors s c).ordinaryTeleAux _ _) (HS.fields s c _ _)"
  "levelsLE_of_teleWF hE HS hP' hord ((hI.ctors s c).recursive f).tele" =>
    "levelsLE_of_teleWF hP' ((hI.ctors s c).recursive f).tele (HS.recs s c f)"
