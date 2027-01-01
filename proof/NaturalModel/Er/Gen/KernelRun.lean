import NaturalModel.Er.Gen.KernelData
import EraseProof.Test.Run

/-!
# A closed program with every premise but the tower proved in Lean's kernel

The program is `prog := addN 2 3`, with `addN` by structural recursion. `prog_accept`: the kernel evaluates the whole check:
it builds and type-checks the environment, runs the shipped eraser and checks its output. `prog_value`: the emitted program
has the value `5` and no other, and `5` is the only numeral that is equal to `prog` in the environment. The premise is the
tower of inaccessible cardinals.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.KernelRun

open Lean Erasure EraseProof EraseProof.Test NaturalModel.LBEvalFuel
open Metalean (EnvWF Env Sigs Head Defeq)
open EraseProof.Test.NVL (nSig mN)

universe u

theorem numLB_inj {i : InductiveId} : ∀ {m n : ℕ}, numLB i m = numLB i n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => by simp [numLB] at h
  | m + 1, 0, h => by simp [numLB] at h
  | m + 1, n + 1, h => by
    simp only [numLB, LBTerm.app.injEq, true_and] at h
    rw [numLB_inj h]

/-- The program of the model. -/
def P : List ConstantInfo := prog_decls.map modelDecl

/-- The view of the eraser: the same declarations, as Lean has them. -/
def view : EnvView := viewOf prog_decls prog_ext prog_inl

/-- **The whole check, evaluated by the kernel.** -/
theorem prog_accept : acceptAll 300 P view cfgK (.const ``prog .nil) = .ok prog_out := by krfl

/-- The emitted program has the value `5`, by evaluation. -/
theorem prog_eval : LBEval defaultFlags prog_out.1 prog_out.2.1 (numLB prog_out.2.2 5) :=
  lbEvalEnv_sound (n := 1000) (by krfl)

/-- **The value of a closed program, from the tower only.** -/
theorem prog_value {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    (∃ decls inl, collectDeps view cfgK (.const ``prog .nil) = .ok decls ∧
      erasePure view cfgK decls (.const ``prog .nil) = .ok (.untyped prog_out.1 (some prog_out.2.1), inl)) ∧
    (∀ v, LBEval defaultFlags prog_out.1 prog_out.2.1 v ↔ v = numLB prog_out.2.2 5) ∧
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
      ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ TrM E B .nil .nil .nil (.const ``prog .nil) t ∧
      E[.nil] ⊢ t : mN ηN ∧ (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = 5) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = 5 := by
  obtain ⟨hr, ζ, E, B, ηN, t, h1, h2, h3, h4, h5, n, hn, hj, hp⟩ := value_of_acceptAll hm hi prog_accept
  have h : n = 5 := (numLB_inj ((hn _).1 prog_eval)).symm
  subst h
  exact ⟨hr, hn, ζ, E, B, ηN, t, h1, h2, h3, h4, h5, hj, hp⟩

end NaturalModel.E4.Gen.KernelRun
