import Middle.E2E.RealTypedCmd

/-!
# The check at higher types

`realAccept` accepts `twice`, the composition and the constant functions at their types over `Nat`, although the output of the eraser has no
declaration of `Nat`. So `realizes_of_accept` applies: the output realizes each Lean element that the program denotes. The end theorems on emitted
code are at `Nat → Nat`. The check refuses `twice` at the type `Nat → Nat`.
-/

set_option autoImplicit false

namespace KleeneReal.Test
open Lean Lean.Elab.Command
open NaturalModel.E4.Gen
open NaturalModel.E4.Gen.KernelRun (cfgK)

def twice : (ℕ → ℕ) → ℕ → ℕ := fun g n => g (g n)
def compN : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun f g n => f (g n)
def constN : ℕ → ℕ → ℕ := fun k _ => k

run_cmd realizeData (mkIdent `tw) ``twice (.arr NTy.fn NTy.fn)
run_cmd realizeData (mkIdent `co) ``compN (.arr NTy.fn (.arr NTy.fn NTy.fn))
run_cmd realizeData (mkIdent `ct) ``constN (.arr NTy.nat NTy.fn)

theorem tw_accept : realAccept 300 tw_P tw_view cfgK (.const ``twice .nil) (.arr NTy.fn NTy.fn) = .ok tw_out := by krfl
theorem co_accept : realAccept 300 co_P co_view cfgK (.const ``compN .nil) (.arr NTy.fn (.arr NTy.fn NTy.fn)) = .ok co_out := by krfl
theorem ct_accept : realAccept 300 ct_P ct_view cfgK (.const ``constN .nil) (.arr NTy.nat NTy.fn) = .ok ct_out := by krfl

/-- The type is checked. -/
theorem tw_refused : realAccept 300 tw_P tw_view cfgK (.const ``twice .nil) NTy.fn = .error "main term" := by krfl

end KleeneReal.Test
