import Middle.Inline.Hyd.SameSim

/-!
# The object and its copy are not equal: a counterexample

`cases z` reads only the tag of `z`. So in the alternative of the constructor `B`, the object `z` can be one of another constructor `A` with the same
tag. Then `B z.0` is a `B`, and `z` is an `A`: the values differ. `same_value_false`: the statement that `smC` keeps the *value* is false.

The statement that holds is `sm_all`, with the relation `W`, and `sameDs_num` for the number that a program returns.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Same

open LcnfProof.Impure

private def v (n : Nat) : FVarId := ⟨.num .anonymous n⟩
private def lt (n : Nat) (e : LetValue .impure) (k : Code .impure) : Code .impure := .let ⟨v n, .anonymous, .bvar 0, e⟩ k
private def ciA : CtorInfo := { name := `A, cidx := 0, size := 1, usize := 0, ssize := 0 }
private def ciB : CtorInfo := { name := `B, cidx := 0, size := 1, usize := 0, ssize := 0 }

/-- `let z := A 7; case z of B => let y := z.0; let x := B y; x`. -/
def cexCode : Code .impure :=
  lt 0 (.lit (.nat 7)) (lt 1 (.ctor ciA #[.fvar (v 0)]) (.cases ⟨`T, .bvar 0, v 1, #[.ctorAlt ciB
    (lt 2 (.oproj 0 (v 1)) (lt 3 (.ctor ciB #[.fvar (v 2)]) (.return (v 3))))]⟩))

def cexProg : IProg := ⟨fun _ => none, fun _ => none⟩

theorem cex_source : evalCode cexProg 9 [] cexCode = .ok (.ctor ciB [.num 7] []) := by rfl

theorem cex_target : evalCode cexProg 9 [] (smC true [] cexCode) = .ok (.ctor ciA [.num 7] []) := by rfl

/-- **The pass does not keep the value.** -/
theorem same_value_false : ¬ ∀ (P : IProg) (c : Code .impure) (n : Nat) (u : IVal), evalCode P n [] c = .ok u →
    ∃ m, evalCode P m [] (smC true [] c) = .ok u := by
  intro h
  obtain ⟨m, hm⟩ := h _ _ _ _ cex_source
  have h1 := evalCode_mono hm (Nat.le_max_left m 9)
  have h2 := evalCode_mono cex_target (Nat.le_max_right m 9)
  rw [h1] at h2
  simp [ciA, ciB] at h2

end Middle.Inline.Hyd.Same
