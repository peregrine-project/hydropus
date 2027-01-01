import LcnfProof.ProgModel.EvalConv
import NaturalModel.AdeqUni.Eval
import Middle.ComposeK.NestFront.Runs

/-!
# The value of a program with nested types in unary arithmetic

The theorem of the compiler front for nested types has the premise that the program has a value: `SrcEval σ (Takes ds ts) e v` with `IsNatVal v n`. A tree
that comes from the program's own run makes no claim at the constructors that the run does not meet (`LTree.partialB`), so no value may fit it. `unaryValue`
computes a value with these trees, and `takes_of_unary` says that the premise holds for it. This is `runValue` for unary arithmetic.
-/

open Lean Erasure EraseProof EraseProof.ProgModel.Gen
open Middle.FrontProg.Closed (FrontSrc)
open NaturalModel.AdeqUni.Eval (IsNatVal)

namespace Middle.NestFront

/-- The number that a value is: a literal, or constructors of `Nat` over one. -/
def natOf? : Lean.Expr → Option Nat
  | .lit (.natVal n) => some n
  | .const c _ => if c == ``Nat.zero then some 0 else none
  | .app (.const c _) a => if c == ``Nat.succ then (natOf? a).map (· + 1) else none
  | _ => none

theorem natOf?_sound {v : Lean.Expr} : ∀ {n : Nat}, natOf? v = some n → IsNatVal v n := by
  fun_induction natOf? v with
  | case1 => intro n h; cases h; exact .lit
  | case2 c us hc => intro n h; cases h; rw [beq_iff_eq.1 hc]; exact .zero
  | case3 => intro n h; cases h
  | case4 c us a hc ih =>
    intro n h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [beq_iff_eq.1 hc]
    exact .succ (ih hm)
  | case5 => intro n h; cases h
  | case6 => intro n h; cases h

/-- The value of the program by the evaluator in unary arithmetic, if each call of a recursive function fits its tree. -/
def unaryValue (s : FrontSrc) (ts : List (Name × Nat × LTree)) (fuel : Nat) : Option Nat :=
  (evalRC (envOf s) (takesB (envOf s).decls (treesFn ts)) fuel s.e).bind natOf?

/-- **Whatever value the evaluator gives, the premise of the theorem holds for it.** For every program and all trees. -/
theorem takes_of_unary {s : FrontSrc} {ts : List (Name × Nat × LTree)} {fuel n : Nat} (h : unaryValue s ts fuel = some n) :
    ∃ v, SrcEval (envOf s) (Takes (envOf s).decls (treesFn ts)) s.e v ∧ IsNatVal v n := by
  obtain ⟨v, hv, hn⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨v, evalRC_sound _ _ _ (takesB_ok _ _ _) fuel _ _ hv, natOf?_sound hn⟩

end Middle.NestFront
