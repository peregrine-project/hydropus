import Hydropus.Univ.PartialRealize

/-!
# The judgements in a bound are a set `J`

`DG` are the derivations at good levels and admissible instances. `EnvP.exists_jsound`: from `k + 1` universes of sets, one model in which each
set of judgements that all have derivations at levels `≤ k` is sound (`JSound`), for an environment with such derivations.
-/

set_option autoImplicit false
set_option Elab.async false

universe w

open Metalean
open NaturalModel.Struct3 (ν0)

namespace Pm.Metalean.StructSemantics

/-- Derivations at good levels and admissible instances. -/
abbrev DG {ζ : Sigs} (E : Env ζ) {ℓ : ℕ} (G : ℕ → Prop) (W : Insts ζ) (ν : Param ℓ → ℕ) {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (a b t : Expr ζ ℓ n) : Prop :=
  DefeqP E (TopOK G W ν) Γ a b t

/-- **The judgements in the bound are sound in one model**, so each set `J` of them satisfies `JSound`. -/
theorem EnvP.exists_jsound {k : ℕ} {U : ℕ → ZFSet.{w}} (hU : SetUniverses.SetChain (k + 1) U) {ζ : Sigs} {E : Env ζ} {W : Insts ζ}
    (h : EnvP (· ≤ k) E W) (hE : EnvWF E) : ∃ (M : StructModel.{w}) (H : HeadSem ζ M), ∀ J : Pm.NaturalModel.E4.Gen.Judg ζ,
      (∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}, J Γ a b t → DG E (· ≤ k) W ν0 Γ a b t) → Pm.NaturalModel.E4.Gen.JSound E H J := by
  obtain ⟨M, H, hs⟩ := h.sound_chain hU hE
  exact ⟨M, H, fun J hJ => ⟨fun h => (hJ h).defeq, fun h => hs ν0 (hJ h)⟩⟩

end Pm.Metalean.StructSemantics
