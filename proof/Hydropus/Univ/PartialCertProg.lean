import Hydropus.Univ.PartialCert
import Hydropus.Univ.Bounded

/-!
# Certificates for a program with its environment

`derivedB find m k P e` is a computed test: it builds the environment of the program `e` over the constants `P`, asks `find` for certificates, and
checks them. **`derived_of_B`: the test is correct for each `find`**, so `find` need not be verified. `Derived` is the premise on bounded levels.
-/

set_option autoImplicit false
set_option Elab.async false

open Metalean

namespace Pm.Metalean.StructSemantics.Cert

variable {ζ : Sigs} {E : Env ζ}

/-- Certificates for an environment and for a closed term. -/
structure ProgCert (E : Env ζ) where
  L : Adm
  env : EnvCert E
  main : List (Step E 0 × List ℕ)

/-- The test, for the term `t : a`. -/
def ProgCert.ok (m : ℕ) (c : ProgCert E) (t a : Expr ζ 0 0) : Bool :=
  c.env.ok m c.L && okAt m c.L c.main (fun js => hasTy js .nil t a) (·.elim0)

/-- **An accepted certificate gives the environment and the term in the bound.** -/
theorem ProgCert.sound {m : ℕ} {c : ProgCert E} {t a : Expr ζ 0 0} (h : c.ok m t a = true) :
    EnvP (· ≤ m) E (insts c.L ζ) ∧ Hydropus.Univ.ClosedB m E (insts c.L ζ) t t a := by
  simp only [ProgCert.ok, Bool.and_eq_true] at h
  obtain ⟨js, h1, h2⟩ := okAt_sound h.2
  exact ⟨c.env.sound h.1, hasTy_ok h2 h1⟩

open NaturalModel.E4.Gen
open EraseProof.Test.NVL (mN)

/-- The main term `e` and the environment of the constants `P` have derivations with levels up to `m`, at some instances. -/
def Derived (m k : ℕ) (P : List Lean.ConstantInfo) (e : Lean.Expr) : Prop :=
  ∃ g, buildEnvL k P.length P = .ok g ∧ ∃ p, natTermAt g k k e = some p ∧
    ∃ W, EnvP (· ≤ m) g.E W ∧ Hydropus.Univ.ClosedB m g.E W p.1.2 p.1.2 (mN p.1.1)

/-- **The premise as a test**, with any program `find` that gives certificates. -/
def derivedB (find : {ζ : Sigs} → (E : Env ζ) → EraseProof.Binds ζ → (t a : Expr ζ 0 0) → Except String (ProgCert E)) (m k : ℕ)
    (P : List Lean.ConstantInfo) (e : Lean.Expr) : Bool :=
  match buildEnvL k P.length P with
  | .error _ => false
  | .ok g => match natTermAt g k k e with
    | none => false
    | some p => match find g.E g.B p.1.2 (mN p.1.1) with
      | .error _ => false
      | .ok c => c.ok m p.1.2 (mN p.1.1)

/-- **The test is correct, for each `find`.** -/
theorem derived_of_B {find : {ζ : Sigs} → (E : Env ζ) → EraseProof.Binds ζ → (t a : Expr ζ 0 0) → Except String (ProgCert E)} {m k : ℕ}
    {P : List Lean.ConstantInfo} {e : Lean.Expr} (h : derivedB find m k P e = true) : Derived m k P e := by
  unfold derivedB at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · exact ⟨g, hg, p, hp, _, ProgCert.sound h⟩

end Pm.Metalean.StructSemantics.Cert
