import EraseProof.Machine.MotiveBeta

/-!
# Terms without a head β-step

The premises of `simMH_of_noHead` for two kinds of terms: a term
headed by a constant (`noHead_of_const`, every constant spine and `Nat.succ` applied), and a term
that is no application (`noHead_of_notApp`).
-/

open Lean Erasure EraseProof AsmNat

namespace EraseProof.Machine

/-- A term headed by a constant has no head β-step. -/
theorem noHead_of_const {e : Lean.Expr} {c : Name} {us : List Level}
    (hfn : e.getAppFn = .const c us) :
    ∀ f a, e = .app f a → ∀ n A b bi, e.getAppFn ≠ .lam n A b bi := by
  intro _ _ _ n A b bi h
  rw [hfn] at h
  cases h

/-- A term that is no application has no head β-step. -/
theorem noHead_of_notApp {e : Lean.Expr} (h : ∀ f a, e ≠ .app f a) :
    ∀ f a, e = .app f a → ∀ n A b bi, e.getAppFn ≠ .lam n A b bi :=
  fun f a he => absurd he (h f a)

end EraseProof.Machine
