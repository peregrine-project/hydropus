import NaturalModel.Norm.Norm1Defs

/-!
# Normalization for the core

Over environments of definitions and opaque constants (`CoreEnv`):

* `exists_nf_of_open`: every typed term of a well-formed context is `≡` to a normal form at its
  type, from the no-confusion steps `NormCoreOpen E`;
* `NormCoreSteps E`: the open steps, as fields of one structure: the no-confusion of
  the type formers (`NormCoreOpen`) and the uniqueness of normal forms (`unique`);
* `normResult_of_steps`, `normCore_of_steps`: `NormResult E` and `NormCoreStatement` from them;
* `defeq_iff_core`: `≡` is equality of the chosen normal forms (`NormResult.defeq_iff`).

Non-vacuity of the open steps: `normCoreSteps_hyps` (the hypotheses of each field are satisfied
in the empty environment: a well-formed context, typed sorts and Π-types, a neutral, two normal
forms at a type).
-/

namespace NaturalModel.Norm

open Metalean

variable {ζ : Sigs}

/-- The glued predicate of a core environment from the no-confusion steps. -/
def glueCoreOf {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ) (hO : NormCoreOpen E) : Glue E :=
  glueCore hE hC hO (defRed hE hC hO)

theorem glueCoreOf_fundamental {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ)
    (hO : NormCoreOpen E) : (glueCoreOf hE hC hO).Fundamental :=
  glueCore_fundamental hE hC hO (defRed hE hC hO)

/-- **Existence of normal forms** over core environments, from the no-confusion steps. -/
theorem exists_nf_of_open {E : Env ζ} (hE : EnvWF E) (hC : CoreEnv E) (hO : NormCoreOpen E)
    {n : Nat} (Γ : Ctx ζ 0 0 n) (A t : Expr ζ 0 n) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : A) :
    ∃ v, Nf E Γ v A ∧ E[Γ] ⊢ t ≡ v : A :=
  exists_nf_core hE hC.sigs hO (defRed hE hC.sigs hO) Γ A t hΓ ht

/-- The open steps of `Norm1`: the no-confusion of the type formers and the uniqueness of normal
forms. -/
structure NormCoreSteps (E : Env ζ) : Prop extends NormCoreOpen E where
  /-- Normal forms `≡` at a type are equal. -/
  unique : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (A v w : Expr ζ 0 n), E[Γ] ⊢ ok →
    Nf E Γ v A → Nf E Γ w A → E[Γ] ⊢ v ≡ w : A → v = w

theorem normResult_of_steps {E : Env ζ} (hE : EnvWF E) (hC : CoreEnv E) (h : NormCoreSteps E) :
    NormResult E where
  exists_nf Γ A t hΓ ht := exists_nf_of_open hE hC h.toNormCoreOpen Γ A t hΓ ht
  unique := h.unique

/-- **NormCoreStatement** from the open steps. -/
theorem normCore_of_steps
    (h : ∀ {ζ : Sigs} (E : Env ζ), CoreEnv E → EnvWF E → NormCoreSteps E) :
    NormCoreStatement :=
  fun E hC hE => normResult_of_steps hE hC (h E hC hE)

/-- `≡` on the core is equality of normal forms. -/
theorem defeq_iff_core {E : Env ζ} (hE : EnvWF E) (hC : CoreEnv E) (h : NormCoreSteps E)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {A t u : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : A)
    (hu : E[Γ] ⊢ u : A) :
    E[Γ] ⊢ t ≡ u : A ↔ NormResult.nf E Γ A t = NormResult.nf E Γ A u :=
  (normResult_of_steps hE hC h).defeq_iff hΓ ht hu

/-! ## Non-vacuity of the open steps -/

/-- The hypotheses of the fields of `NormCoreSteps` are satisfiable, in the empty environment:
the context `X : Type` is well formed; `Type` and `X → X` are types; the variable `X`
is a neutral of type `Type`; `Prop` is a normal form at `Type`, `≡` to itself. -/
theorem normCoreSteps_hyps :
    let Γ : Ctx .nil 0 0 1 := Tele.nil.snoc (.sort Level.one)
    CtxWF Env.nil Γ ∧ IsType Env.nil Γ (.sort Level.one) ∧
      IsType Env.nil Γ (.forallE (.var 0) (.var 0)) ∧
      Ne Env.nil Γ (.var 0) (.sort Level.one) ∧ Nf Env.nil Γ (.sort .zero) (.sort Level.one) ∧
      Defeq Env.nil Γ (.sort .zero) (.sort .zero) (.sort Level.one) := by
  intro Γ
  have hΓ : CtxWF Env.nil Γ := (Tele.Forall.nil).snoc ⟨_, .sortDF⟩
  have hX : Defeq Env.nil Γ (.var 0) (.var 0) (.sort Level.one) := hΓ.var 0
  have hg : Ctx.get (0 : Fin 2) (Γ.snoc (.var 0)) = .sort Level.one := rfl
  have hX' : Defeq Env.nil (Γ.snoc (.var 0)) (.var 0) (.var 0) (.sort Level.one) := by
    have h := CtxWF.var 0 (hΓ.snoc ⟨_, hX⟩ : CtxWF Env.nil (Γ.snoc (.var 0)))
    rwa [hg] at h
  exact ⟨hΓ, ⟨_, .sortDF⟩, ⟨_, .forallEDF hX hX' hX'⟩, Ne.var 0, Nf.sort .zero, .sortDF⟩

end NaturalModel.Norm
