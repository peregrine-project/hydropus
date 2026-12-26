import EraseProof.FirstOrder

/-!
# Closed translations

`TrM0 E B e t`: `e` is the Lean form of the closed Metalean term `t` without level parameters
(`TrM` at `lps := []`, empty contexts). A separate module, because the set model's notation
`ε[γ]⟦e⟧` makes `.nil []` ambiguous in modules that import it.
-/

open Lean Erasure

namespace EraseProof

/-- `e` is the Lean form of the closed Metalean term `t`. -/
abbrev TrM0 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (e : Lean.Expr)
    (t : Metalean.Expr ζ 0 0) : Prop :=
  TrM E B [] .nil [] e t

/-- Source evaluation at `lps := []`. -/
abbrev SrcEval0 {ζ : Metalean.Sigs} (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ)
    (e v : Lean.Expr) : Prop :=
  SrcEval σ (SrcConv E B []) e v

end EraseProof
