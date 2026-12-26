import EraseProof.Machine.Trav.M.FragSNWf
import Pipeline.Spec.Wf

/-!
# `noLimbs` and the `.machine` erasure relation

The field `noLimbs` of `WfLB` (`noLimbsProg`: no λ of the main term or of a stored body binds the
name `limbs`) does not follow from `ErasesM`:

* `erasesM_litVal_limbs`: every literal above `smallMax` erases by `ErasesM.litVal`, a rule
  without premise, to `enc k`, a λ whose binder is `limbs`, so a derivation of `ErasesM` does
  not bound the binders of its output. A proof of `noLimbs` needs the derivation the traversal
  produces (a literal above `machineMaxLiteral` is split, `ErasesM.litBig`), or a fragment whose
  literals are at most `smallMax`.

The pieces of the positive direction (the induction over `ErasesM` with that literal bound):

* `isLimbs_binderNameOf`: the λ□ name of a Lean binder (`binderNameOf`, the name of every λ of
  `ErasesM.lam` and `ErasesAltM.lam`) is never `limbs`;
* `noLimbs_enc_of_le`: up to `smallMax`, `enc k` is a primitive integer;
* `noLimbs_casesNatT`: the erasure of a `Nat.casesOn` spine adds no λ.

Counterpart: none (MetaRocq's λ□ has no number encodings).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec (ErasesM casesNatT app2K)

namespace EraseProof.Machine.Trav.M

/-- **`ErasesM` does not give `noLimbs`**: above `smallMax`, a literal erases (`ErasesM.litVal`, in
every context) to `enc k`, whose λ binds `limbs`. -/
theorem erasesM_litVal_limbs {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {lps : List Name} {σ : EvalEnv} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {k : Nat} (hk : smallMax < k) :
    ErasesM E B lps σ Γ Δ (.lit (.natVal k)) (enc k) ∧ Middle.LBoxNat.noLimbs (enc k) = false := by
  refine ⟨.litVal, ?_⟩
  simp [enc, Nat.not_le.2 hk, limbVal, limbBinder, Middle.LBoxNat.noLimbs, Middle.LBoxNat.isLimbs]

/-- The λ□ name of a Lean binder is never `limbs` (`binderNameOf` maps `limbs` to `.anon`). -/
theorem isLimbs_binderNameOf (x : Name) : Middle.LBoxNat.isLimbs (binderNameOf x) = false := by
  unfold binderNameOf
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp [Middle.LBoxNat.isLimbs, h.2]
  · rfl

/-- Up to `smallMax`, the encoding of a number is a primitive integer, without λ. -/
theorem noLimbs_enc_of_le {k : Nat} (hk : k ≤ smallMax) : Middle.LBoxNat.noLimbs (enc k) = true := by
  simp [enc, hk, primN, Middle.LBoxNat.noLimbs]

/-- The `.machine` erasure of a `Nat.casesOn` spine adds no λ: `casesNatT` is a `let` over a
`case` of applications. -/
theorem noLimbs_casesNatT (nn : BinderName) (d z s : LBTerm) :
    Middle.LBoxNat.noLimbs (casesNatT nn d z s) =
      (Middle.LBoxNat.noLimbs d && (Middle.LBoxNat.noLimbs s && Middle.LBoxNat.noLimbs z)) := by
  simp [casesNatT, app2K, primN, Middle.LBoxNat.noLimbs, Middle.LBoxNat.noLimbsB]

end EraseProof.Machine.Trav.M
