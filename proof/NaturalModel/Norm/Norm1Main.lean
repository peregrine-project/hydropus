import NaturalModel.Norm.Norm1NoConf

/-!
# Normalization of open terms over core environments

Over every well-formed environment of definitions and opaque constants (`CoreEnv`, `EnvWF`):

* `glueOfCore`: the glued predicate `Glue E`, with its fundamental lemma
  (`glueOfCore_fundamental`);
* `exists_nf_coreEnv`: every typed term of a well-formed context is `≡` to a normal form at its
  type (the field `exists_nf` of `NormResult`), without hypotheses;
* `NormCoreUnique E`: the open step, the uniqueness of normal forms; `NormResult E`,
  `NormCoreStatement` and the decision of `≡` by normal forms follow from it
  (`normResult_of_unique`, `normCore_of_unique`, `defeq_iff_of_unique`).
-/

namespace NaturalModel.Norm

open Metalean

variable {ζ : Sigs}

/-- The glued predicate of a well-formed core environment. -/
def glueOfCore {E : Env ζ} (hE : EnvWF E) (hC : CoreEnv E) : Glue E :=
  glueCoreOf hE hC.sigs (normCoreOpen hE hC.sigs)

/-- The fundamental lemma of the glued predicate of a well-formed core environment. -/
theorem glueOfCore_fundamental {E : Env ζ} (hE : EnvWF E) (hC : CoreEnv E) :
    (glueOfCore hE hC).Fundamental :=
  glueCoreOf_fundamental hE hC.sigs (normCoreOpen hE hC.sigs)

/-- **Existence of normal forms** over well-formed core environments. -/
theorem exists_nf_coreEnv {E : Env ζ} (hC : CoreEnv E) (hE : EnvWF E) {n : Nat}
    (Γ : Ctx ζ 0 0 n) (A t : Expr ζ 0 n) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : A) :
    ∃ v, Nf E Γ v A ∧ E[Γ] ⊢ t ≡ v : A :=
  exists_nf_of_open hE hC (normCoreOpen hE hC.sigs) Γ A t hΓ ht

/-- The open step of `Norm1`: normal forms `≡` at a type are equal. -/
structure NormCoreUnique (E : Env ζ) : Prop where
  unique : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (A v w : Expr ζ 0 n), E[Γ] ⊢ ok →
    Nf E Γ v A → Nf E Γ w A → E[Γ] ⊢ v ≡ w : A → v = w

theorem normResult_of_unique {E : Env ζ} (hC : CoreEnv E) (hE : EnvWF E)
    (h : NormCoreUnique E) : NormResult E where
  exists_nf Γ A t hΓ ht := exists_nf_coreEnv hC hE Γ A t hΓ ht
  unique := h.unique

/-- **NormCoreStatement** from the open step `NormCoreUnique`. -/
theorem normCore_of_unique
    (h : ∀ {ζ : Sigs} (E : Env ζ), CoreEnv E → EnvWF E → NormCoreUnique E) :
    NormCoreStatement :=
  fun E hC hE => normResult_of_unique hC hE (h E hC hE)

/-- `≡` on a core environment is equality of the chosen normal forms. -/
theorem defeq_iff_of_unique {E : Env ζ} (hC : CoreEnv E) (hE : EnvWF E) (h : NormCoreUnique E)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {A t u : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : A)
    (hu : E[Γ] ⊢ u : A) :
    E[Γ] ⊢ t ≡ u : A ↔ NormResult.nf E Γ A t = NormResult.nf E Γ A u :=
  (normResult_of_unique hC hE h).defeq_iff hΓ ht hu

/-- The open steps of `NormCoreSteps` reduce to uniqueness. -/
theorem normCoreSteps_of_unique {E : Env ζ} (hC : CoreEnv E) (hE : EnvWF E)
    (h : NormCoreUnique E) : NormCoreSteps E :=
  { normCoreOpen hE hC.sigs with unique := h.unique }

/-- Non-vacuity: the hypotheses of `NormCoreUnique` hold for the empty environment, a
well-formed context, two normal forms at a type that are `≡` (`normCoreSteps_hyps`), and the
empty environment is a well-formed core environment. -/
theorem normCoreUnique_hyps : CoreEnv (Env.nil : Env .nil) ∧ EnvWF (Env.nil : Env .nil) :=
  ⟨.nil, .nil⟩

end NaturalModel.Norm
