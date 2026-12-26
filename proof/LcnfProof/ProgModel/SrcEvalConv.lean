import LcnfProof.ProgModel.SlowLit
import LcnfProof.ProgModel.EvalConv
import LcnfProof.ProgModel.EnvBuild
import EraseProof.Simulation.Cases

/-!
# The conversion premise of the erasure theorems, decided

`convCheck k tk E B hE a b` decides `SrcConv E B [] a b` for two closed Lean terms: it translates
both (`trAny`), infers the type `T₀` of the first translation and checks the two definitionally
equal at `T₀` with the fuelled checker (`isDefEqTyped`). Any other typed translation of `a` is
definitionally equal to the first one at its own type (`SimCases.trM_defeq`), and Metalean's
`Defeq.retype` moves the computed equality to that type, so the check gives `SrcConv` for every
typing.

`cvOf` is the oracle for the rule `deltaRec` (`EvalConv.lean`) that runs `convCheck` on the two
applications of this rule. `cRecC_cvOf`: `SrcConv E B []` holds of every pair that `cvOf` accepts.
-/

open Lean Erasure EraseProof EraseProof.Nest LcnfProof.Keq Metalean

namespace EraseProof.ProgModel.Gen

open EraseProof.ProgModel.SlowF

variable {ζ : Sigs}

/-- `SrcConv E B [] a b`, decided by translation and `SlowF`'s conversion. -/
def convCheck (k tk : Nat) (E : Env ζ) (B : Binds ζ) (hE : EnvWF E) (a b : Lean.Expr) :
    Except String (PLift (SrcConv E B [] a b)) :=
  match trAny E B hE k tk [] a, trAny E B hE k tk [] b with
  | some ⟨t₀, h₀⟩, some ⟨t₁, h₁⟩ =>
    match (EraseProof.ProgModel.SlowW.recSel k).infer hE ctxWF_nil t₀, (EraseProof.ProgModel.SlowW.recSel k).infer hE ctxWF_nil t₁ with
    | .ok ⟨T₀, ht₀⟩, .ok ⟨_, ht₁⟩ =>
      match (EraseProof.ProgModel.SlowW.recSel k).isDefEqTyped hE ctxWF_nil T₀ t₀ t₁ ht₀ ⟨_, ht₁⟩ with
      | .ok ⟨hd⟩ => .ok ⟨fun {t T} htr ht =>
          have d₁ : E[.nil] ⊢ t ≡ t₀ : T := SimCases.trM_defeq hE htr h₀ ht ht₀
          have d₂ : E[.nil] ⊢ t₀ ≡ t₁ : T := Defeq.retype hE ctxWF_nil hd d₁.right
          ⟨t₁, h₁, d₁.trans d₂⟩⟩
      | .error _ => .error "conversion: not definitionally equal"
    | _, _ => .error "conversion: not typed"
  | _, _ => .error "conversion: not translated"

/-- The oracle of `recWithC`: the conversion of the two applications of `deltaRec`. -/
def cvOf (k tk : Nat) (E : Env ζ) (B : Binds ζ) (hE : EnvWF E) (σ : EvalEnv) :
    Name → List Level → List Lean.Expr → Bool := fun c us vs =>
  match recHead? σ c with
  | some (ci, pre) => (convCheck k tk E B hE (mkAppN (.const c us) vs.toArray)
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray)).toBool
  | none => false

theorem cRecC_cvOf (k tk : Nat) (E : Env ζ) (B : Binds ζ) (hE : EnvWF E) (σ : EvalEnv) :
    CRecC σ (cvOf k tk E B hE σ) (SrcConv E B []) := by
  intro c us ci pre vs hh hcv
  unfold cvOf at hcv
  rw [hh] at hcv
  exact holds_of_toBool (p := SrcConv E B [] _ _) hcv

/-- **A run of the evaluator with the conversion oracle is a source evaluation** at the
conversion premise of the erasure theorems. -/
theorem srcEval_of_evalRC {k tk : Nat} {E : Env ζ} {B : Binds ζ} {hE : EnvWF E} {σ : EvalEnv}
    {n : Nat} {e v : Lean.Expr} (h : evalRC σ (cvOf k tk E B hE σ) n e = some v) :
    SrcEval σ (SrcConv E B []) e v :=
  evalRC_sound σ _ _ (cRecC_cvOf k tk E B hE σ) n e v h

end EraseProof.ProgModel.Gen
