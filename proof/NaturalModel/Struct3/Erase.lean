import NaturalModel.RealFund
import MetaleanExt.StructSemantics.Interpretation

/-!
# Erasure of proofs by binder levels

`erS Ep pf Γ e` erases the Metalean term `e` (no level parameters) in the context `Γ` into λ□.
At every node it first asks the proof oracle `pf Γ e`; a proof becomes `□`. Otherwise
variables become de Bruijn indices, types `□`, `λ` and
application are kept, `let` is inlined, `Quot.mk` is the identity, `Quot.lift f h a` and
`Quot.ind f a` are `f a`, and constants, constructors and recursors are erased by `Ep`.

* The definition is computable for a computable oracle and computable `Ep`.
* An oracle is correct for an environment (`OracleOK`) when, on every typed term in a
  well-formed context, it answers whether the sort of the term's type is `Prop` (level `0`).
  This is the level that Metalean's interpretation `den` reads off the binders
  (`bodyLevel`, `tyLevel`); by uniqueness of types and sorts (`bodyLevel_eq`) it does not depend
  on the typing witness.
* `canonPf E` is the oracle given by `bodyLevel` (noncomputable), and `canonPf_ok` its
  correctness for every well-formed environment. The fundamental theorem
  (`StructFund.lean`) holds for every correct oracle, so every correct computable oracle gives
  a computable erasure with the same guarantee.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (ErParams er erCore zn zn_letE)

variable {ζ : Sigs}

/-- A proof oracle: does the term, in this context, have a type in `Prop`? -/
abbrev ProofOracle (ζ : Sigs) : Type := ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Bool

variable (Ep : ErParams ζ) (pf : ProofOracle ζ)

/-- `□` at a proof, `w` otherwise. -/
def boxIf {n : Nat} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n) (w : LBTerm) : LBTerm :=
  if pf Γ e then .box else w

/-- **Erasure by levels.** -/
def erS : {n : Nat} → Ctx ζ 0 0 n → Expr ζ 0 n → LBTerm
  | n, Γ, e@(.var v) => boxIf pf Γ e (.bvar (n - 1 - v.val))
  | _, _, .sort _ => .box
  | _, Γ, e@(.const η _) => boxIf pf Γ e (Ep.cst η)
  | _, _, .ind .. => .box
  | _, Γ, e@(.ctor η s c _ _ fds recFds) =>
    boxIf pf Γ e (Ep.ctor η s.val c.val
      (List.ofFn (fun f => erS Γ (fds f)) ++ List.ofFn (fun f => erS Γ (recFds f))))
  | _, Γ, e@(.recr η s _ _ _ _ mins _ maj) =>
    boxIf pf Γ e (Ep.recr η s.val
      (List.flatten (List.ofFn fun s => List.ofFn fun c => erS Γ (mins s c))) (erS Γ maj))
  | _, _, .quot .. => .box
  | _, Γ, e@(.quotMk _ _ _ _ a) => boxIf pf Γ e (erS Γ a)
  | _, Γ, e@(.quotLift _ _ _ _ _ _ f _ a) => boxIf pf Γ e (.app (erS Γ f) (erS Γ a))
  | _, Γ, e@(.quotInd _ _ _ _ _ f a) => boxIf pf Γ e (.app (erS Γ f) (erS Γ a))
  | _, Γ, e@(.app f a) => boxIf pf Γ e (.app (erS Γ f) (erS Γ a))
  | _, Γ, e@(.lam t b) => boxIf pf Γ e (.lambda .anon (erS (Γ.snoc t) b))
  | _, _, .forallE .. => .box
  | _, Γ, e@(.letE _ v b) => boxIf pf Γ e (erS Γ (b.inst v))
termination_by _ _ e => e.measure
decreasing_by
  all_goals first
    | exact Expr.measure_inst ..
    | exact measure_ctor_field ..
    | exact measure_ctor_recField ..
    | exact Expr.measure_recr_case ..
    | exact Expr.measure_recr_major ..
    | exact Expr.measure_lt (by simp [Expr.headRank]) (by simp [Expr.size, Expr.sizeWith, Var] <;> omega)

variable {Ep pf} {n : Nat} {Γ : Ctx ζ 0 0 n}

@[simp] theorem erS_sort (l : Level 0) : erS Ep pf Γ (.sort l) = .box := by rw [erS]

@[simp] theorem erS_forallE (t : Expr ζ 0 n) (t' : Expr ζ 0 (n + 1)) :
    erS Ep pf Γ (.forallE t t') = .box := by rw [erS]

theorem erS_var (v : Var n) :
    erS Ep pf Γ (.var v) = boxIf pf Γ (.var v) (.bvar (n - 1 - v.val)) := by rw [erS]

theorem erS_app (f a : Expr ζ 0 n) :
    erS Ep pf Γ (.app f a) = boxIf pf Γ (.app f a) (.app (erS Ep pf Γ f) (erS Ep pf Γ a)) := by
  rw [erS]

theorem erS_lam (t : Expr ζ 0 n) (b : Expr ζ 0 (n + 1)) :
    erS Ep pf Γ (.lam t b) = boxIf pf Γ (.lam t b) (.lambda .anon (erS Ep pf (Γ.snoc t) b)) := by
  rw [erS]

theorem erS_letE (t v : Expr ζ 0 n) (b : Expr ζ 0 (n + 1)) :
    erS Ep pf Γ (.letE t v b) = boxIf pf Γ (.letE t v b) (erS Ep pf Γ (b.inst v)) := by
  rw [erS]

/-- At a node where the oracle answers `true`, the erasure is `□`. -/
theorem erS_of_pf {e : Expr ζ 0 n} (h : pf Γ e = true) : erS Ep pf Γ e = .box := by
  cases e <;> simp [erS, boxIf, h]

theorem boxIf_of_not {e : Expr ζ 0 n} {w : LBTerm} (h : pf Γ e = false) : boxIf pf Γ e w = w := by
  simp [boxIf, h]

theorem boxIf_of_pf {e : Expr ζ 0 n} {w : LBTerm} (h : pf Γ e = true) : boxIf pf Γ e w = .box := by
  simp [boxIf, h]

theorem boxIf_closed {k : Nat} {e : Expr ζ 0 n} {w : LBTerm} (h : closedn k w = true) :
    closedn k (boxIf pf Γ e w) = true := by
  unfold boxIf; split
  · rfl
  · exact h

open NaturalModel.SetModel.Real (ErParams.Closed) in
/-- `erS` keeps terms closed, when the environment's erasures are closed. -/
theorem erS_closed (hc : Ep.Closed) :
    ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n), closedn n (erS Ep pf Γ e) = true := by
  intro n Γ e
  induction n, Γ, e using erS.induct with
  | case1 n v Γ =>
    rw [erS]; apply boxIf_closed
    simp only [closedn]; exact decide_eq_true (by omega)
  | case3 n _ _ η _ Γ =>
    rw [erS]; exact boxIf_closed (TargetLift.closedn_mono _ 0 _ (hc.cst η) (Nat.zero_le _))
  | case5 n _ η s c _ Γ _ fds recFds ihf ihr =>
    rw [erS]; apply boxIf_closed
    apply hc.ctor
    intro a ha
    simp only [List.mem_append, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [ihf i, ihr i]
  | case6 n _ η s _ _ Γ _ _ mins _ maj ihm ihmaj =>
    rw [erS]; apply boxIf_closed
    apply hc.recr _ _ _ _ _ _ ihmaj
    intro a ha
    obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp ha
    obtain ⟨s', rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨c', rfl⟩ := List.mem_ofFn.mp hal
    exact ihm s' c'
  | case8 _ _ _ _ _ _ _ iha => rw [erS]; exact boxIf_closed iha
  | case9 _ _ _ _ _ _ _ _ _ _ _ ihf iha =>
    rw [erS]; apply boxIf_closed; simp only [closedn, ihf, iha, Bool.and_self]
  | case10 _ _ _ _ _ _ _ _ _ ihf iha =>
    rw [erS]; apply boxIf_closed; simp only [closedn, ihf, iha, Bool.and_self]
  | case11 _ _ _ _ ihf iha =>
    rw [erS]; apply boxIf_closed; simp only [closedn, ihf, iha, Bool.and_self]
  | case12 _ _ _ _ ihb => rw [erS]; exact boxIf_closed ihb
  | case14 _ _ _ _ _ ih => rw [erS]; exact boxIf_closed ih
  | _ => rw [erS]; rfl

/-! ## Correct oracles -/

/-- The level valuation of terms without level parameters. -/
abbrev ν0 : Param 0 → Nat := Fin.elim0

/-- **Correctness of a proof oracle** for an environment: on a typed term in a well-formed
context it answers whether the sort of the term's type is `Prop`. -/
def OracleOK (E : Env ζ) (pf : ProofOracle ζ) : Prop :=
  ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (e t : Expr ζ 0 n) (l : Level 0), E[Γ] ⊢ ok → E[Γ] ⊢ e : t →
    E[Γ] ⊢ t : .sort l → (pf Γ e = true ↔ l.eval ν0 = 0)

open Classical in
/-- The oracle given by the level that Metalean's interpretation reads off a typing witness. -/
noncomputable def canonPf (E : Env ζ) : ProofOracle ζ :=
  fun Γ e => decide ((bodyLevel E Γ e).eval ν0 = 0)

theorem canonPf_ok {E : Env ζ} (hE : EnvWF E) : OracleOK E (canonPf E) := by
  intro n Γ e t l hΓ he ht
  show decide ((bodyLevel E Γ e).eval ν0 = 0) = true ↔ _
  rw [bodyLevel_eq hE hΓ he ht, decide_eq_true_iff]

/-! ## Agreement with `er` -/

/-- **With the oracle `false`, `erS` is `er`.** -/
theorem erS_false : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n),
    erS Ep (fun _ _ => false) Γ e = er Ep e := by
  intro n Γ e
  induction n, Γ, e using erS.induct with
  | case14 n Γ t v b ih =>
    rw [erS, boxIf, ih]
    simp only [Bool.false_eq_true, ↓reduceIte]
    show erCore Ep (zn _) = erCore Ep (zn _)
    rw [zn_letE]
  | _ => (rw [erS]; simp_all [boxIf, er, zn, erCore])

end NaturalModel.Struct3
