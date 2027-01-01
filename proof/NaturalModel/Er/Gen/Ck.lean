import NaturalModel.Er.Gen.Oracles
import LcnfProof.ProgModel.SlowLit
import LcnfProof.ProgModel.SlowFInd

/-!
# Checks for the oracles of the general erasure relation

Functions that return a derivation: the kernel evaluates them on closed data (`by decide +kernel`), and
`ck` takes the derivation out. They run the verified checker (`SlowW.recSel`).

* `ctxCk`: a context is well formed; `tyCk`, `typedCk`: a term has a type; `cvCk`: two terms are
  definitionally equal; `substCk`: a substitution is typed; `allCk`: a check for every index;
* `CvG.ck`: conversion by the checker; `CvG.inst_eq`: equal terms at one variable of a term;
* `pfIsG`: the computable part of the oracle for proofs.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.ProgModel.SlowF (holds_of_toBool checkTypedP)
open EraseProof.ProgModel.SlowW (recSel)
open NaturalModel.Struct3 NaturalModel.E4

variable {ζ : Sigs} {E : Env ζ}

/-- A context is well formed. -/
def ctxCk (hE : EnvWF E) : {n : Nat} → (Γ : Ctx ζ 0 0 n) → Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ ok))
  | _, .nil => .ok ⟨.nil⟩
  | _, .snoc Γ t => do
    let ⟨h⟩ ← ctxCk hE Γ
    let ⟨l, ht⟩ ← (recSel 400).checkIsType hE h t
    pure ⟨.snoc h ⟨l, ht⟩⟩

/-- A term has the type `T`. -/
def tyCk (hE : EnvWF E) {n : Nat} (Γ : Ctx ζ 0 0 n) (e T : Expr ζ 0 n) :
    Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ e : T)) := do
  let ⟨h⟩ ← ctxCk hE Γ
  checkTypedP (recSel 400) hE h e T

/-- A term has a type. -/
def typedCk (hE : EnvWF E) {n : Nat} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n) :
    Except Metalean.Frontend.Failure (PLift (Typed E Γ e)) := do
  let ⟨h⟩ ← ctxCk hE Γ
  let ⟨T, ht⟩ ← (recSel 400).infer hE h e
  pure ⟨T, ht⟩

/-- Two terms are definitionally equal. -/
def cvCk (hE : EnvWF E) {n : Nat} (Γ : Ctx ζ 0 0 n) (a b : Expr ζ 0 n) :
    Except Metalean.Frontend.Failure (PLift (∃ T, E[Γ] ⊢ a ≡ b : T)) := do
  let ⟨h⟩ ← ctxCk hE Γ
  let ⟨T, ha⟩ ← (recSel 400).infer hE h a
  let ⟨hb⟩ ← checkTypedP (recSel 400) hE h b T
  let ⟨hd⟩ ← (recSel 400).isDefEq hE h T a b ha hb
  pure ⟨T, hd⟩

/-- A check for every index. -/
def allCk : {k : Nat} → {P : Fin k → Prop} → ((i : Fin k) → Except Metalean.Frontend.Failure (PLift (P i))) →
    Except Metalean.Frontend.Failure (PLift (∀ i, P i))
  | 0, _, _ => .ok ⟨fun i => i.elim0⟩
  | k + 1, P, f => do
    let ⟨h₀⟩ ← f 0
    let ⟨h⟩ ← allCk (P := fun i : Fin k => P i.succ) fun i => f i.succ
    pure ⟨fun i => Fin.cases h₀ h i⟩

/-- A substitution is typed. -/
def substCk (hE : EnvWF E) {m n : Nat} (Θ : Ctx ζ 0 0 m) (Γ : Ctx ζ 0 0 n) (σ : Subst ζ 0 m n) :
    Except Metalean.Frontend.Failure (PLift (SubstWF E Θ Γ σ)) :=
  allCk (P := fun v => E[Γ] ⊢ σ v ≡ σ v : (Θ.get v).subst σ) fun v => tyCk hE Γ (σ v) _

/-- Take the derivation out of a check that the kernel evaluates. -/
macro "ck!" : tactic => `(tactic| exact holds_of_toBool (by decide +kernel))

variable {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n}

theorem CvG.ck (hE : EnvWF E) {a b : Expr ζ 0 n} (h : (cvCk hE Γ a b).toBool = true) :
    CvG E Γ G a b := by
  obtain ⟨T, h⟩ := holds_of_toBool h
  exact .defeq h

/-- **Replacing one variable.** In `F` the variable `v` has the value `x`; under the guards `x` may be
replaced by `y`. -/
theorem CvG.at_var (hE : EnvWF E) (v : Fin n) {x : Expr ζ 0 n} (F : Expr ζ 0 n)
    (h : CvG E Γ G (.var v) x) (hΓ : (ctxCk hE Γ).toBool = true)
    (hF : (typedCk hE Γ F).toBool = true)
    (hσ : (substCk hE Γ Γ (fun w => if w = v then x else .var w)).toBool = true) :
    CvG E Γ G F (F.subst fun w => if w = v then x else .var w) := by
  obtain ⟨B, hB⟩ := holds_of_toBool hF
  have h2 := holds_of_toBool hσ
  have h0 := holds_of_toBool hΓ
  have := CvG.subst Γ (Subst.id) (fun w => if w = v then x else .var w) F B h0 hB
    (fun w => by rw [Expr.subst_id]; exact h0.var w) h2 (G := G) fun w => by
      by_cases e : w = v
      · subst e; rw [ite_eq_left rfl]; exact h
      · rw [ite_eq_right e]; exact .defeq (h0.var w)
  rwa [Expr.subst_id] at this

/-- The computable part of the oracle answers `b`. -/
def pfIsG (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n) (b : Bool) : Bool :=
  match lvlE2 E fuelL Γ (ctxLevels2 E Γ) e with
  | some k => decide (k = 0) == b
  | none => false

theorem pf_ofG {e : Expr ζ 0 n} {b : Bool} (h : pfIsG E Γ e b = true) : pfL2 E Γ e = b := by
  unfold pfIsG at h
  unfold pfL2
  split at h
  · rename_i k hk; rw [hk]; simpa using h
  · cases h

/-- Evaluation of the oracle for proofs in the kernel. -/
macro "pfg!" : tactic => `(tactic| exact pf_ofG (by decide +kernel))

/-- A term whose type is a sort is boxed. -/
theorem canonTy_of_sort {e : Expr ζ 0 n} {l : Level 0} (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ e : .sort l) :
    canonTy E Γ e = true :=
  canonTy_iff.2 ⟨hΓ,.sort l, h, 0, .nil, l, .single ⟨_, .sortDF⟩⟩

end NaturalModel.E4.Gen
