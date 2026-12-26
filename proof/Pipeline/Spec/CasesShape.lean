import EraseProof.Spec

/-!
# The Π-shape of the recognized `casesOn` definitions

`ProgEnv` relates a definition's type to Metalean only by `TrM`, so nothing fixes the syntactic shape of the type of
a recognized `casesOn` definition (a type that is a constant δ-reducing to the Π-telescope is
allowed). The source rule `SrcEvalM.casesLitSucc` at an alternative that is a short spine of such a
definition needs the telescope: `peelForalls (casesArity iv)` of its type is defined, as Lean's
`mkCasesOn` generates it.

* `CasesShapeOK P`: every recognized `casesOn` definition of `P` has `casesArity iv` leading Πs.
* `casesShapeB`, `casesShapeOK_of_B`: the Boolean check and its soundness.

Counterpart: none in MetaRocq (MetaRocq's `tCase` is syntax in PCUIC); Lean 4's `mkCasesOn`
(`src/Lean/Meta/Constructions/CasesOn.lean`) produces the telescope.
-/

open Lean Erasure EraseProof

namespace Pipeline.Spec

/-- The evaluation environment of `P` used to recognize `casesOn` constants (`EvalEnv.casesOn?`
reads only the declarations). -/
def casesEnvOf (P : List ConstantInfo) : EvalEnv := ⟨P, fun _ => false, fun _ => none⟩

/-- `EvalEnv.casesOn?` reads only the declarations. -/
theorem casesOn?_eq_casesEnvOf (σ : EvalEnv) (c : Name) :
    σ.casesOn? c = (casesEnvOf σ.decls).casesOn? c := rfl

/-- **The recognized `casesOn` definitions of `P` have their Π-telescope**: the type of each has
`casesArity iv` leading Π-binders (`peelForalls`), as `mkCasesOn` generates it.
Reference: none. -/
def CasesShapeOK (P : List ConstantInfo) : Prop :=
  ∀ (c : Name) (ci : ConstantInfo) (iv : InductiveVal), findDecl P c = some ci →
    (casesEnvOf P).casesOn? c = some iv → (peelForalls (casesArity iv) ci.type).isSome = true

/-- **The well-formedness of the program's pre-definitions with the `casesOn` shape**:
`PreDefsOK` and `CasesShapeOK` (decision 2). Reference: none. -/
def PreDefsOKC {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView)
    (cfg : ErasureConfig) (P : List ConstantInfo) : Prop :=
  PreDefsOK E B view cfg P ∧ CasesShapeOK P

/-- The check of one declaration. -/
def casesShape1B (P : List ConstantInfo) (ci : ConstantInfo) : Bool :=
  match (casesEnvOf P).casesOn? ci.name with
  | some iv => (peelForalls (casesArity iv) ci.type).isSome
  | none => true

/-- **The Boolean check of `CasesShapeOK`.** -/
def casesShapeB (P : List ConstantInfo) : Bool := P.all (casesShape1B P)

/-- **Soundness of `casesShapeB`.** -/
theorem casesShapeOK_of_B {P : List ConstantInfo} (h : casesShapeB P = true) : CasesShapeOK P := by
  intro c ci iv hc hiv
  have hmem : ci ∈ P := List.mem_of_find?_eq_some hc
  have hname : ci.name = c := by simpa using List.find?_some hc
  have h1 := List.all_eq_true.mp h ci hmem
  unfold casesShape1B at h1
  rw [hname, hiv] at h1
  exact h1

/-- The empty declaration list satisfies `CasesShapeOK`. -/
theorem casesShapeOK_nil : CasesShapeOK [] := by
  intro c ci iv hc
  simp [findDecl] at hc

end Pipeline.Spec
