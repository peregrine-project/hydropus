import EraseProof.Partial.LogRelCD7
import Metalean.Injectivity.Identity
import MetaleanExt.Compat.Semantics.Shape

/-!
# An inductive type is no quotient type

`ind_ne_quot7`, the disequality of type formers that `Metatheory/NoConf.lean` lacks; used by the
quotient clause of the value relation (`LogRelC7.lean`) at literals and constructor values.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n} {u : Level ℓ}
  {α r : Expr ζ ℓ n} {ι : IndSig}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {θ : Head ζ .quot}

/-- An inductive type is not equal, as a type, to a quotient type (their values in upstream Metalean's
injectivity domain, `Metalean/Injectivity/`, are an inductive layer and a quotient layer). PCUIC has no primitive quotients. -/
theorem ind_ne_quot7 (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) :
    ¬ E[Δ] ⊢ .ind η s ls ps is ≡ .quot θ u α r typ := by
  intro h
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  simp only [value, eval_eq E Δ (.ind ..), eval_eq E Δ (.quot ..), evaluate, inductiveCode,
    unpack_pack] at e
  cases e

/-- **The inductive type former is injective in its head**: two inductive types that are equal as
types have the same block and the same sort index (their values in upstream Metalean's injectivity
domain are inductive layers with the same head). Metalean's `Defeq.ind_model_inv` is the injectivity in the levels,
parameters and indices at one head. MetaRocq's pcuic/theories/PCUICConversion.v, `ws_cumul_pb_Ind_l_inv`
(the same inductive on both sides). -/
theorem ind_head_eq7 (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) {ι' : IndSig}
    {η' : Head ζ (.inductive ι')} {s' : Fin ι'.nsorts} {ls' : Fin ι'.nlevels → Level ℓ}
    {ps' : Fin ι'.nparams → Expr ζ ℓ n} {is' : Fin (ι'.nindices s') → Expr ζ ℓ n}
    (h : E[Δ] ⊢ .ind η s ls ps is ≡ .ind η' s' ls' ps' is' typ) :
    (⟨η, s⟩ : IndHead ζ) = ⟨η', s'⟩ := by
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  simp only [value, eval_eq E Δ (.ind ..), evaluate, inductiveCode, unpack_pack] at e
  injection e with hι hη hs
  subst hι
  cases eq_of_heq hη
  cases eq_of_heq hs
  rfl

end

end EraseProof.Partial
