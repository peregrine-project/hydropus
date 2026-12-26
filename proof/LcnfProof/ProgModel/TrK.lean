import LcnfProof.ProgModel.LargeOf
import LcnfProof.ProgModel.EnvGen

/-!
# Closed translations by `trGen` with `largeOf`

`trK E B lps e` is the translation of a closed Lean term computed by `trGen` with the oracle
`largeOf E B`. `trK_sound`: if `trGen` succeeds, then `TrM` relates `e` to `trK E B lps e`.
-/

open Lean Metalean

namespace EraseProof.ProgModel.QEnv

/-- The translation of a closed term by `trGen` (with `largeOf`), or `Sort 0` when it fails. -/
def trK {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (lps : List Name) (e : Lean.Expr) :
    Metalean.Expr ζ lps.length 0 :=
  (trGen E B lps (largeOf E B) (n := 0) [] e).getD (.sort .zero)

theorem get_eq_trK {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {lps : List Name} {e : Lean.Expr}
    (h : (trGen E B lps (largeOf E B) (n := 0) [] e).isSome = true) :
    (trGen E B lps (largeOf E B) (n := 0) [] e).get h = trK E B lps e := by
  unfold trK
  revert h
  cases trGen E B lps (largeOf E B) (n := 0) [] e <;> intro h
  · cases h
  · rfl

/-- `progEnv_defn_gen` with `largeOf` and the terms written by `trK`. -/
theorem progEnv_defn_K {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ}
    (henv : ProgEnv P ζ E B) {v : DefinitionVal} (hok : defnOK P v = true)
    (ht : (trGen E B v.levelParams (largeOf E B) (n := 0) [] v.type).isSome = true)
    (he : (trGen E B v.levelParams (largeOf E B) (n := 0) [] v.value).isSome = true) :
    ProgEnv (.defnInfo v :: P) (ζ.snoc (.const .def v.levelParams.length))
      (E.snoc (.def (trK E B v.levelParams v.type) (trK E B v.levelParams v.value)))
      (B.wk.set v.name (.const .here)) := by
  have := progEnv_defn_gen (largeOf E B) (largeOf_ok E B) henv hok ht he
  rwa [get_eq_trK ht, get_eq_trK he] at this

theorem trK_sound {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {lps : List Name} {e : Lean.Expr}
    (h : (trGen E B lps (largeOf E B) (n := 0) [] e).isSome = true) :
    TrM E B lps .nil [] e (trK E B lps e) := by
  rw [← get_eq_trK h]
  exact trGen_sound E B lps (largeOf E B) (largeOf_ok E B) (Option.some_get h).symm

end EraseProof.ProgModel.QEnv
