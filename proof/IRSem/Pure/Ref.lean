import LcnfProof.PassB.FuelMono

/-!
# The reference semantics of λpure

The reference semantics of λpure (impure LCNF at the `toImpure` stage) is the clocked interpreter
`LcnfProof.Impure.evalDecl` (`LcnfProof/Impure/Semantics.lean`): `evalDecl P n c` runs the
declaration `c` of `P` without parameters with fuel `n`, with result `.ok w`, `.stuck` or
`.timeout`. `Ref P c w` is its relational form: some fuel gives `.ok w`. A larger fuel gives the
same result (`evalDecl_mono`, `LcnfProof/PassB/FuelMono.lean`), so `Ref` is deterministic
(`ref_det`).

Other λpure semantics in the tree, and their relation to `Ref`:
* `progOfDecls` (`LcnfProof/PassB/Compile.lean`) represents a program by linear search; the
  theorems use it.
* No relation between λpure and the mono phase of LCNF, the stage before `toImpure`, is proved.
-/

open Lean Lean.Compiler.LCNF

namespace IRSem.Pure

open LcnfProof.Impure

/-- The reference semantics of λpure: the declaration `c` of `P` evaluates to `w` with some
fuel. -/
def Ref (P : IProg) (c : Name) (w : IVal) : Prop :=
  ∃ n, evalDecl P n c = .ok w

/-- Fuel monotonicity of the interpreter. -/
theorem evalDecl_mono' {P : IProg} {n m : Nat} {c : Name} {w : IVal}
    (h : evalDecl P n c = .ok w) (hnm : n ≤ m) : evalDecl P m c = .ok w :=
  evalDecl_mono h hnm

/-- `Ref` is deterministic. -/
theorem ref_det {P : IProg} {c : Name} {w₁ w₂ : IVal} (h₁ : Ref P c w₁) (h₂ : Ref P c w₂) :
    w₁ = w₂ := by
  obtain ⟨n₁, e₁⟩ := h₁
  obtain ⟨n₂, e₂⟩ := h₂
  have a := evalDecl_mono e₁ (Nat.le_max_left n₁ n₂)
  have b := evalDecl_mono e₂ (Nat.le_max_right n₁ n₂)
  rw [a] at b
  cases b
  rfl

end IRSem.Pure
