import Pipeline.Spec.RiskInv
import Pipeline.Spec.RiskCases
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv

/-!
# Erasures of literals and of binary kernel operations

* `erasesM_case_lit`: every erasure of a literal `k` evaluates to its encoding `enc k`. An erasure
  is one of the forms of `ErasesMR.lit_inv`, and the lemmas of `Pipeline/Spec/Risk.lean` evaluate
  them.
* `erasesM_app2_inv`: an erasure of a binary application of a plain constant is the constant
  applied to erasures of the arguments.

The hypotheses are `TablePlain σ` (the constants of the kernel table are plain in `σ`, `PlainC`),
`NatNotErasable E B lps` (no term built from literals and table constants is erasable) and, for
literals, that `Nat.add` and `Nat.shiftLeft` are axioms of the λ□ environment.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N

namespace EraseProof.MachineMR
open Pipeline.Spec EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
  {lenv : GlobalDeclarations}





/-- **The erasure of a binary application of a plain constant** that is not erasable at any of its
three heads: the axiom applied to erasures of the arguments. -/
theorem erasesM_app2_inv {c : Name} {us : List Level} {a b : Lean.Expr} {tb : LBTerm}
    (hP : PlainC σ c) (hne : ¬ ErasableS E B lps .nil List.nil (mkApp2 (.const c us) a b))
    (hne1 : ¬ ErasableS E B lps .nil List.nil (.app (.const c us) a))
    (hne0 : ¬ ErasableS E B lps .nil List.nil (.const c us))
    (h : ErasesMR E B lps σ .nil List.nil (mkApp2 (.const c us) a b) tb) :
    ∃ a' b', tb = app2K c a' b' ∧ ErasesMR E B lps σ .nil List.nil a a' ∧
      ErasesMR E B lps σ .nil List.nil b b' := by
  rcases ErasesMR.plain_inv hP rfl findFix_nil h with ⟨-, hb⟩ | ⟨f, x, f', x', he, rfl, hf, hx⟩ |
    ⟨_, he, -⟩
  · exact absurd hb hne
  · cases he
    rcases ErasesMR.plain_inv hP rfl findFix_nil hf with ⟨-, hb⟩ | ⟨g, y, g', y', he', rfl, hg, hy⟩ |
      ⟨_, he', -⟩
    · exact absurd hb hne1
    · cases he'
      rcases ErasesMR.plain_inv hP rfl findFix_nil hg with ⟨-, hb⟩ | ⟨_, _, _, _, he'', -⟩ |
        ⟨_, _, rfl⟩
      · exact absurd hb hne0
      · cases he''
      · exact ⟨y', x', rfl, hy, hx⟩
    · cases he'
  · cases he



/-- **The literal case** (`SrcEvalM.lit`): every erasure of a literal evaluates to its encoding;
above `machineMaxLiteral` through the realised `Nat.shiftLeft` and `Nat.add` of the limb split,
by strong induction on the literal. -/
theorem erasesM_case_lit (hT : TablePlain σ) (hN : NatNotErasable E B lps)
    (hadd : lookupConst lenv (toKername ``Nat.add) = some ⟨none⟩)
    (hshl : lookupConst lenv (toKername ``Nat.shiftLeft) = some ⟨none⟩) :
    ∀ (k : Nat) (tb : LBTerm), ErasesMR E B lps σ .nil List.nil (.lit (.natVal k)) tb →
      LBEvalS RNatS defaultFlags lenv tb (enc k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro tb h
  rcases ErasesMR.lit_inv h with ⟨-, hb⟩ | ⟨hk, rfl⟩ | ⟨hk, hs⟩ | rfl
  · exact absurd hb (hN _ (.lit k))
  · exact evalS_lit_small hk
  · unfold natLimbSplit at hs
    have nAdd : NatExpr (.const ``Nat.add List.nil) := .const List.nil kernelOp_add
    have nShl : NatExpr (.const ``Nat.shiftLeft List.nil) := .const List.nil kernelOp_shiftLeft
    have nX := NatExpr.app (.app nShl (.lit (k >>> natLimbBits))) (.lit natLimbBits)
    obtain ⟨t1, tlo, rfl, h1, hlo⟩ := erasesM_app2_inv (hT _ _ kernelOp_add)
      (hN _ (.app (.app nAdd nX) (.lit _))) (hN _ (.app nAdd nX)) (hN _ nAdd) hs
    obtain ⟨thi, t62, rfl, hhi, h62⟩ := erasesM_app2_inv (hT _ _ kernelOp_shiftLeft)
      (hN _ nX) (hN _ (.app nShl (.lit _))) (hN _ nShl) h1
    have hk' : 2 ^ 62 ≤ k := by unfold machineMaxLiteral at hk; omega
    refine evalS_limbSplit hadd hshl (ih _ ?_ _ hhi) (ih _ ?_ _ h62) (ih _ ?_ _ hlo)
    · rw [Nat.shiftRight_eq_div_pow, natLimbBits]
      exact Nat.div_lt_self (by omega) (by decide)
    · rw [natLimbBits]; omega
    · have := Nat.mod_lt k (show 0 < 2 ^ natLimbBits by decide)
      rw [natLimbBits] at this ⊢; omega
  · exact Middle.LBoxNat.enc_self k




end EraseProof.MachineMR
