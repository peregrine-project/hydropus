import NaturalModel.Norm.Syntax
import Asm.Nat.NatEnvZ

/-!
# The statements of normalization for NF-A

* `NormResult E`: over `E`, every typed term at closed levels in a well-formed context is `≡`
  to a normal form at its type (`exists_nf`), and normal forms equal at a type are
  syntactically equal (`unique`).
* `NormResult.nf`: a normalization function `nf Γ A t` with `t ≡ nf Γ A t` and
  `Γ ⊢ t ≡ u : A ↔ nf Γ A t = nf Γ A u`, from `exists_nf` alone (by choice: the function
  chooses in the class of `t`); with `unique`, `nf Γ A t` is the normal form of `t`
  (`NormResult.nf_eq`). The decision of `≡` by comparing normal forms needs `unique`.
* `NormCoreStatement`: `NormResult` over environments of definitions and opaque constants
  (`CoreEnv`: no inductive types).
* `NormNFAStatement`: `NormResult` over `NFAEnv` environments; it implies `NormCoreStatement`
  (`normCore_of_normNFA`).

Non-vacuity: the hypotheses hold for `AsmNat.EN` (Metalean's `Nat` block: `nfAEnv_EN`,
`AsmNat.envWF_EN`); a variable of type `Nat` and the numerals `0`, `1` are normal
(`nf_var_nat`, `nf_zero`, `nf_one`).
-/

namespace NaturalModel.Norm

open Metalean

variable {ζ : Sigs}

/-- Environments of definitions and opaque constants. -/
inductive CoreEnv : {ζ : Sigs} → Env ζ → Prop
  | nil : CoreEnv .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : CoreEnv E → CoreEnv (E.snoc (.def t e))
  | opaque {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t : Expr ζ ℓ 0} : CoreEnv E → CoreEnv (E.snoc (.opaque t))

theorem CoreEnv.toNFA {E : Env ζ} (h : CoreEnv E) : NFAEnv E := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | «opaque» _ ih => exact .opaque ih

/-- Existence and uniqueness of normal forms over `E`. -/
structure NormResult (E : Env ζ) : Prop where
  exists_nf : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (A t : Expr ζ 0 n), E[Γ] ⊢ ok → E[Γ] ⊢ t : A →
    ∃ v, Nf E Γ v A ∧ E[Γ] ⊢ t ≡ v : A
  unique : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (A v w : Expr ζ 0 n), E[Γ] ⊢ ok →
    Nf E Γ v A → Nf E Γ w A → E[Γ] ⊢ v ≡ w : A → v = w

/-- **NormCoreStatement**: normalization without inductive types. -/
def NormCoreStatement : Prop :=
  ∀ {ζ : Sigs} (E : Env ζ), CoreEnv E → EnvWF E → NormResult E

/-- **NormNFAStatement**: normalization for NF-A. -/
def NormNFAStatement : Prop :=
  ∀ {ζ : Sigs} (E : Env ζ), NFAEnv E → EnvWF E → NormResult E

theorem normCore_of_normNFA (h : NormNFAStatement) : NormCoreStatement :=
  fun E hC hE => h E hC.toNFA hE

/-- The normalization function of a `NormResult`: a normal form chosen in the class of `t`. -/
noncomputable def NormResult.nf (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (A t : Expr ζ 0 n) :
    Expr ζ 0 n :=
  haveI : Nonempty (Expr ζ 0 n) := ⟨.prop⟩
  Classical.epsilon fun v => Nf E Γ v A ∧ E[Γ] ⊢ t ≡ v : A

theorem NormResult.nf_spec {E : Env ζ} (h : NormResult E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {A t : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : A) :
    Nf E Γ (NormResult.nf E Γ A t) A ∧ E[Γ] ⊢ t ≡ NormResult.nf E Γ A t : A :=
  haveI : Nonempty (Expr ζ 0 n) := ⟨.prop⟩
  Classical.epsilon_spec (p := fun v => Nf E Γ v A ∧ E[Γ] ⊢ t ≡ v : A) (h.exists_nf Γ A t hΓ ht)

/-- With uniqueness, `nf` is the normal form of `t`. -/
theorem NormResult.nf_eq {E : Env ζ} (h : NormResult E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {A t v : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : A) (hv : Nf E Γ v A)
    (htv : E[Γ] ⊢ t ≡ v : A) : NormResult.nf E Γ A t = v :=
  have hs := h.nf_spec hΓ ht
  h.unique Γ A _ v hΓ hs.1 hv (hs.2.symm.trans htv)

/-- `≡` is decided by comparing normal forms. -/
theorem NormResult.defeq_iff {E : Env ζ} (h : NormResult E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {A t u : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : A) (hu : E[Γ] ⊢ u : A) :
    E[Γ] ⊢ t ≡ u : A ↔ NormResult.nf E Γ A t = NormResult.nf E Γ A u := by
  have hst := h.nf_spec hΓ ht
  have hsu := h.nf_spec hΓ hu
  constructor
  · intro htu
    exact h.nf_eq hΓ ht hsu.1 (htu.trans hsu.2)
  · intro he
    rw [he] at hst
    exact hst.2.trans hsu.2.symm

/-! ## Non-vacuity -/

/-- `AsmNat.EN` (Metalean's `Nat` block) is an NF-A environment, decided by `nfAB`. -/
theorem nfAEnv_EN : NFAEnv AsmNat.EN := nfAB_sound (by decide +kernel)

/-- The hypotheses of `NormNFAStatement` hold for `AsmNat.EN`. -/
theorem normNFA_hyps_EN : NFAEnv AsmNat.EN ∧ EnvWF AsmNat.EN := ⟨nfAEnv_EN, AsmNat.envWF_EN⟩

end NaturalModel.Norm
