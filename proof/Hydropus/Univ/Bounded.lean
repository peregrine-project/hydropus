import Hydropus.CorrectTotalNum
import Hydropus.Univ.PartialEnv
import Middle.Typed.End

/-!
# The number of a program, with a bound only where a model is needed

The clauses of `KernelNat` speak of derivations of all levels, and with proofs of equations this implies that the environment is consistent. A
theorem without an assumption on universes needs a weaker conclusion. Here the bound is left out of the part on conversion.

* `conv_unique`: **a term is convertible to at most one numeral**, at all levels, with no assumption on universes. It rests on the
  normalization theorem of Metalean.
* `KernelNatB m P e n`: the bound `m` on the levels goes with a set `W` of instances, for which the environment has derivations with levels up to
  `m` (`EnvP`). The levels alone are not enough: a constant at a low level can have a definition with higher ones. If such a derivation gives `e`
  a numeral, then `n` is the only numeral that is convertible to `e`, at all levels; and `n` is the only numeral for which such a derivation
  proves the equation with `e`.
* `conv_of_bounded`: the clause for all levels follows from the one for derivations with the bound.
* `kernelNatB_of_std`: `KernelNat` in a standard environment implies it for each bound.
-/

set_option autoImplicit false

namespace Hydropus.Univ

open Lean EraseProof Erasure
open Metalean (Sigs Env Head EnvWF Defeq)
open EraseProof.Test.NVL (nSig mN nBlock)
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach
open Pm.Metalean.StructSemantics (DefeqP TopOK EnvP)

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive nSig)}

/-- **A closed term is convertible to at most one numeral**, by derivations of any levels. -/
theorem conv_unique (hE : EnvWF E) (hn : (E.get ηN).block = nBlock) {t : Metalean.Expr ζ 0 0} {i j : ℕ}
    (hi : E[.nil] ⊢ t ≡ natLitM ηN i : mN ηN) (hj : E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN) : i = j :=
  Middle.Typed.natLitM_inj hE (by rw [hn]; simp) (hi.symm.trans hj)

/-- `a ≡ b : t` for closed terms, by a derivation with levels up to `m` at the instances `W`. -/
abbrev ClosedB (m : ℕ) (E : Env ζ) (W : Pm.Metalean.StructSemantics.Insts ζ) (a b t : Metalean.Expr ζ 0 0) : Prop :=
  DefeqP E (TopOK (· ≤ m) W (ℓ := 0) (·.elim0)) .nil a b t

/-- **`n` is the number of `e`**, as far as a model with universes up to `m` can say it: in a standard environment `e` has the type `Nat`, and for
each set `W` of instances at which the environment has derivations with levels up to `m`,
* if `e` is convertible to some numeral by such a derivation, then to `n` only, at all levels;
* each numeral that such a proof shows equal to `e` is `n`. -/
def KernelNatB (m : ℕ) (P : List ConstantInfo) (e : Lean.Expr) (n : ℕ) : Prop :=
  ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
    StdEnv P E B ηN ∧ TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN ∧ ∀ W, EnvP (· ≤ m) E W →
      ((∃ i, ClosedB m E W t (natLitM ηN i) (mN ηN)) → ∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧
      ∀ (j : ℕ) (ηQ : Head ζ (.inductive Metalean.Eq.sig)) (p : Metalean.Expr ζ 0 0), (E.get ηQ).block = Metalean.Eq.block →
        ClosedB m E W p p (Metalean.Quot.eqApp ηQ (.succ .zero) (mN ηN) t (natLitM ηN j)) → j = n

/-- **The clause on conversion for derivations with the bound gives the one for all levels.** -/
theorem conv_of_bounded (hE : EnvWF E) (hn : (E.get ηN).block = nBlock) {t : Metalean.Expr ζ 0 0} {m n : ℕ}
    {W : Pm.Metalean.StructSemantics.Insts ζ} (h : ∀ j : ℕ, ClosedB m E W t (natLitM ηN j) (mN ηN) → j = n)
    (hv : ∃ i, ClosedB m E W t (natLitM ηN i) (mN ηN)) (j : ℕ) (hj : E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN) : j = n := by
  obtain ⟨i, hi⟩ := hv
  exact (conv_unique hE hn hj hi.defeq).trans (h i hi)

/-- `KernelNat` is stronger, for each bound: only its environment has to be standard. -/
theorem kernelNatB_of_std {P : List ConstantInfo} {e : Lean.Expr} {n : ℕ} (h : KernelNatStd P e n) (m : ℕ) : KernelNatB m P e n := by
  obtain ⟨⟨ζ, E, B, ηN, t, S, ht, hty⟩, hu, -⟩ := h
  exact ⟨ζ, E, B, ηN, t, S, ht, hty, fun _ _ => ⟨fun _ j hj => hu S j ⟨t, ht, hty, .inl hj⟩,
    fun j ηQ p hQ hp => hu S j ⟨t, ht, hty, .inr ⟨ηQ, p, hQ, hp.defeq⟩⟩⟩⟩

end Hydropus.Univ

/-- info: 'Hydropus.Univ.conv_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.conv_unique
