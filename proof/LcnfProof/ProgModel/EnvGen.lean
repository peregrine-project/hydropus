import LcnfProof.ProgModel.TrGen

/-!
# `ProgEnv` entries of axioms and definitions by computation

`ProgEnv.axiom` and `ProgEnv.defn` ask, besides the environment so far, for side conditions on the
declaration (a fresh name, distinct universe parameters, safety, no recursion) and for the
translations of its type and value. `axiomOK`/`defnOK` decide the side conditions and `trGen`
computes the translations, so an entry follows from two Boolean equations that the kernel
evaluates (`progEnv_axiom_gen`, `progEnv_defn_gen`), given `LargeOK` (for each recursor of the
environment so far, whether its block eliminates into every sort). The entry's Metalean terms are
the computed ones. Inductive blocks, theorems and opaques also ask for typing derivations (`ConstTyped`,
`E[.nil] ⊢ t : .prop`, `E[.nil] ⊢ e : t`), which no computation here provides.
-/

open Lean

namespace EraseProof.ProgModel

/-- The side conditions of `ProgEnv.axiom`. -/
def axiomOK (P : List ConstantInfo) (v : AxiomVal) : Bool :=
  (findDecl P v.name).isNone && decide v.levelParams.Nodup && !v.isUnsafe

/-- The side conditions of `ProgEnv.defn`. -/
def defnOK (P : List ConstantInfo) (v : DefinitionVal) : Bool :=
  (findDecl P v.name).isNone && decide v.levelParams.Nodup &&
    (match v.safety with | .safe => true | _ => false) && v.all == [v.name]

variable {P : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
  (large : Name → Option Bool) (hL : LargeOK E B large)
include hL

/-- **An axiom's entry from computation.** -/
theorem progEnv_axiom_gen (henv : ProgEnv P ζ E B) {v : AxiomVal} (hok : axiomOK P v = true)
    (ht : (trGen E B v.levelParams large [] v.type).isSome = true) :
    ProgEnv (.axiomInfo v :: P) (ζ.snoc (.const .«axiom» v.levelParams.length))
      (E.snoc (.«axiom» ((trGen E B v.levelParams large [] v.type).get ht)))
      (B.wk.set v.name (.const .here)) := by
  simp only [axiomOK, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq,
    Bool.not_eq_true'] at hok
  exact .«axiom» henv hok.1.1 hok.1.2 hok.2 (trGen_sound E B _ large hL (Option.some_get ht).symm)

/-- **A definition's entry from computation.** -/
theorem progEnv_defn_gen (henv : ProgEnv P ζ E B) {v : DefinitionVal} (hok : defnOK P v = true)
    (ht : (trGen E B v.levelParams large [] v.type).isSome = true)
    (he : (trGen E B v.levelParams large [] v.value).isSome = true) :
    ProgEnv (.defnInfo v :: P) (ζ.snoc (.const .def v.levelParams.length))
      (E.snoc (.def ((trGen E B v.levelParams large [] v.type).get ht)
        ((trGen E B v.levelParams large [] v.value).get he)))
      (B.wk.set v.name (.const .here)) := by
  simp only [defnOK, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq,
    beq_iff_eq] at hok
  have hs : v.safety = .safe := by
    have := hok.1.2
    revert this; cases v.safety <;> simp
  exact .defn1 henv hok.1.1.1 hok.1.1.2 hs hok.2
    (trGen_sound E B _ large hL (Option.some_get ht).symm) (trGen_sound E B _ large hL (Option.some_get he).symm)

end EraseProof.ProgModel
