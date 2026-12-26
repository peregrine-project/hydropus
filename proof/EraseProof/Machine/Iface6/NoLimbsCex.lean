import EraseProof.Machine.Iface6.NoLimbsT

/-!
# `noLimbs` is not a consequence of `ErasesMR`

The conjunct `noLimbsProg` on the output cannot be read off the relation
`ErasesMR` of the open step: the rule `ErasesMR.litVal` relates a `Nat` literal above
`machineMaxLiteral` to its λ□ value `enc k`, a λ named `limbs` (`limbVal`), while the eraser emits
the limb split (`ErasesMR.litBig`). `erasesMR_litVal_limbs` is the instance at `2 ^ 62`. So
`noLimbs` of the eraser's output needs an induction over the traversal.

Counterpart: none (the `.machine` literals).
-/

open Lean Erasure EraseProof AsmNat

namespace EraseProof.Machine.Iface6

open EraseProof.Machine

/-- **`ErasesMR` relates a literal to a term with a λ named `limbs`**: at `2 ^ 62`, the rule
`litVal` gives `enc (2 ^ 62)`, on which `noLimbs` fails. Counterpart: none. -/
theorem erasesMR_litVal_limbs {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {lps : List Name} {σ : EvalEnv} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} :
    ErasesMR E B lps σ Γ Δ (.lit (.natVal (2 ^ 62))) (enc (2 ^ 62)) ∧
      Middle.LBoxNat.noLimbs (enc (2 ^ 62)) = false := by
  refine ⟨.litVal, ?_⟩
  have h : ¬ (2 ^ 62 ≤ smallMax) := by
    simp only [smallMax, Erasure.machineMaxLiteral]
    omega
  simp only [enc, h, ↓reduceIte, limbVal, Middle.LBoxNat.noLimbs, limbBinder,
    Middle.LBoxNat.isLimbs]
  rfl

end EraseProof.Machine.Iface6
