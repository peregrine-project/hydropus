import EraseProof.MachineEnv.Ops
import EraseProof.MachineEnv.SlowG

/-!
# The checks of the kernel operations, one equation at a time

`addEqB`, `beqEqB`, … (`EraseProof/MachineEnv`) check all equations of an operation in one evaluation. Here each of them is a conjunction of checks
of one equation (`addEqB_eq`, …), so that Lean's kernel evaluates one equation per theorem. `atOp`, `atOpB` and `atOp2` look the operation up in the
name table, with `Nat`, and with `Bool` or a second operation; they commute with `&&`.

Counterpart: none.
-/

open Lean Erasure EraseProof
open Metalean (Head ConstKind EnvWF Defeq CtxWF Ctx Sigs Env)

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EraseProof.MachineEnv.OpsSplit

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-! ## The operation in the name table -/

/-- `φ` at the operation `c`, when `B` binds it. -/
def atOp (B : Binds ζ) (c : Name) (φ : ∀ {ι : Metalean.IndSig} {kind : ConstKind} {nl : Nat} (ηN : Head ζ (.inductive ι)) (_ : ι = Metalean.Nat.sig)
    (ηOp : Head ζ (.const kind nl)) (_ : nl = 0), Bool) : Bool :=
  match B c, B ``Nat with
  | none, _ => true
  | some (.const (nl := nl) ηOp), some (.ind (ι := ι) ηN s) =>
    if h : nl = 0 then
      match natSig? ι with
      | some ⟨h1⟩ => s.val == 0 && φ ηN h1 ηOp h
      | none => false
    else false
  | _, _ => false

/-- `φ` at the operation `c` with a result in `Bool`, when `B` binds it. -/
def atOpB (B : Binds ζ) (c : Name) (φ : ∀ {ι ι₂ : Metalean.IndSig} {kind : ConstKind} {nl : Nat} (ηN : Head ζ (.inductive ι))
    (_ : ι = Metalean.Nat.sig) (ηB : Head ζ (.inductive ι₂)) (_ : ι₂ = Metalean.Bool.sig) (ηOp : Head ζ (.const kind nl)) (_ : nl = 0), Bool) : Bool :=
  match B c, B ``Nat, B ``Bool with
  | none, _, _ => true
  | some (.const (nl := nl) ηOp), some (.ind (ι := ι) ηN s), some (.ind (ι := ι₂) ηB s₂) =>
    if h : nl = 0 then
      match natSig? ι, boolSig? ι₂ with
      | some ⟨h1⟩, some ⟨h2⟩ => s.val == 0 && s₂.val == 0 && φ ηN h1 ηB h2 ηOp h
      | _, _ => false
    else false
  | _, _, _ => false

/-- `φ` at the operation `c`, when `B` binds it, and the operation `d` through which it steps. -/
def atOp2 (B : Binds ζ) (c d : Name) (φ : ∀ {ι : Metalean.IndSig} {kind kind' : ConstKind} {nl nl' : Nat} (ηN : Head ζ (.inductive ι))
    (_ : ι = Metalean.Nat.sig) (ηA : Head ζ (.const kind' nl')) (_ : nl' = 0) (ηOp : Head ζ (.const kind nl)) (_ : nl = 0), Bool) : Bool :=
  match B c, B ``Nat, B d with
  | none, _, _ => true
  | some (.const (nl := nl) ηOp), some (.ind (ι := ι) ηN s), some (.const (nl := nl₂) ηA) =>
    if h : nl = 0 then
      if h₂ : nl₂ = 0 then
        match natSig? ι with
        | some ⟨h1⟩ => s.val == 0 && φ ηN h1 ηA h₂ ηOp h
        | none => false
      else false
    else false
  | _, _, _ => false

theorem atOp_and {c : Name} {φ ψ : ∀ {ι : Metalean.IndSig} {kind : ConstKind} {nl : Nat} (ηN : Head ζ (.inductive ι)) (_ : ι = Metalean.Nat.sig)
    (ηOp : Head ζ (.const kind nl)) (_ : nl = 0), Bool} :
    atOp B c (fun ηN hN ηOp hO => φ ηN hN ηOp hO && ψ ηN hN ηOp hO) = (atOp B c φ && atOp B c ψ) := by
  unfold atOp
  split
  · rfl
  · split
    · split
      · rename_i s _ _ _ _ _ _
        cases (s.val == 0) <;> simp
      · rfl
    · rfl
  · rfl

theorem atOpB_and {c : Name} {φ ψ : ∀ {ι ι₂ : Metalean.IndSig} {kind : ConstKind} {nl : Nat} (ηN : Head ζ (.inductive ι))
    (_ : ι = Metalean.Nat.sig) (ηB : Head ζ (.inductive ι₂)) (_ : ι₂ = Metalean.Bool.sig) (ηOp : Head ζ (.const kind nl)) (_ : nl = 0), Bool} :
    atOpB B c (fun ηN hN ηB hB ηOp hO => φ ηN hN ηB hB ηOp hO && ψ ηN hN ηB hB ηOp hO) = (atOpB B c φ && atOpB B c ψ) := by
  unfold atOpB
  split
  · rfl
  · rename_i s _ _ s₂ _ _ _
    split
    · split
      · cases (s.val == 0 && s₂.val == 0) <;> simp
      · rfl
    · rfl
  · rfl

theorem atOp2_and {c d : Name} {φ ψ : ∀ {ι : Metalean.IndSig} {kind kind' : ConstKind} {nl nl' : Nat} (ηN : Head ζ (.inductive ι))
    (_ : ι = Metalean.Nat.sig) (ηA : Head ζ (.const kind' nl')) (_ : nl' = 0) (ηOp : Head ζ (.const kind nl)) (_ : nl = 0), Bool} :
    atOp2 B c d (fun ηN hN ηA hA ηOp hO => φ ηN hN ηA hA ηOp hO && ψ ηN hN ηA hA ηOp hO) = (atOp2 B c d φ && atOp2 B c d ψ) := by
  unfold atOp2
  split
  · rfl
  · rename_i s _ _ _ _ _ _
    split
    · split
      · split
        · cases (s.val == 0) <;> simp
        · rfl
      · rfl
    · rfl
  · rfl

/-! ## One equation -/

section Eqs
variable {ιN ιB : Metalean.IndSig} {kind kind' : ConstKind} {nl nl' : Nat}

/-- `defeqCheck` with the checker `SlowG.recG`, which is cheaper in Lean's kernel. -/
def defeqG (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (T a b : Metalean.Expr ζ 0 n) :
    Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ a ≡ b : T)) := do
  let ⟨ha⟩ ← ProgModel.SlowF.checkTypedP (ProgModel.SlowG.recG k) hE hΓ a T
  let ⟨T', hb⟩ ← (ProgModel.SlowG.recG k).infer hE hΓ b
  (ProgModel.SlowG.recG k).isDefEqTyped hE hΓ T a b ha ⟨T', hb⟩

theorem defeqG_eq {k : Nat} (hk : decide (k < ProgModel.SlowW.wOff) = true) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    (T a b : Metalean.Expr ζ 0 n) : defeqG k hE hΓ T a b = defeqCheck k hE hΓ T a b := by
  have hC : (ProgModel.SlowC.recSelC k : ProgModel.SlowF.Rec E 0) = ProgModel.SlowG.recG k := ite_eq_left (of_decide_eq_true hk)
  unfold defeqG defeqCheck
  rw [hC]

/-- An equation without variables. -/
def eq0 (k : Nat) (hE : EnvWF E) (T a b : Metalean.Expr ζ 0 0) : Bool :=
  (defeqG k hE (Γ := (Ctx.nil : Ctx ζ 0 0 0)) ProgModel.SlowF.ctxWF_nil T a b).toBool

/-- An equation with one variable in `Nat`. -/
def eq1 (k : Nat) (hE : EnvWF E) (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (T a b : Metalean.Expr ζ 0 1) : Bool :=
  (defeqG k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN) T a b).toBool

/-- An equation with two variables in `Nat`. -/
def eq2 (k : Nat) (hE : EnvWF E) (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (T a b : Metalean.Expr ζ 0 2) : Bool :=
  (defeqG k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxNN_ok ηN) T a b).toBool

end Eqs

variable {k : Nat} {hE : EnvWF E} (hk : decide (k < ProgModel.SlowW.wOff) = true)
include hk

/-- `Nat.add`. -/
theorem addEqB_of (h0 : atOp B ``Nat.add (fun ηN hN ηOp hO => eq1 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN)) (.var 0)) = true)
    (h1 : atOp B ``Nat.add (fun ηN hN ηOp hO => eq2 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (succG ηN hN (opG ηOp hO (.var 0) (.var 1)))) = true) : addEqB k E hE B = true := by
  have h := atOp_and.trans (Bool.and_eq_true_iff.2 ⟨h0, h1⟩)
  simp only [eq0, eq1, eq2, defeqG_eq hk] at h
  exact h

/-- `Nat.beq`. -/
theorem beqEqB_of
    (h0 : atOpB B ``Nat.beq (fun ηN hN ηB hB ηOp hO => eq0 k hE (boolG ηB hB) (opG ηOp hO (zeroG ηN hN) (zeroG ηN hN)) (boolLitG ηB hB true)) = true)
    (h1 : atOpB B ``Nat.beq (fun ηN hN ηB hB ηOp hO => eq1 k hE ηN hN (boolG ηB hB) (opG ηOp hO (zeroG ηN hN) (succG ηN hN (.var 0)))
      (boolLitG ηB hB false)) = true)
    (h2 : atOpB B ``Nat.beq (fun ηN hN ηB hB ηOp hO => eq1 k hE ηN hN (boolG ηB hB) (opG ηOp hO (succG ηN hN (.var 0)) (zeroG ηN hN))
      (boolLitG ηB hB false)) = true)
    (h3 : atOpB B ``Nat.beq (fun ηN hN ηB hB ηOp hO => eq2 k hE ηN hN (boolG ηB hB) (opG ηOp hO (succG ηN hN (.var 0)) (succG ηN hN (.var 1)))
      (opG ηOp hO (.var 0) (.var 1))) = true) : beqEqB k E hE B = true := by
  have h := atOpB_and.trans (Bool.and_eq_true_iff.2 ⟨atOpB_and.trans (Bool.and_eq_true_iff.2
    ⟨atOpB_and.trans (Bool.and_eq_true_iff.2 ⟨h0, h1⟩), h2⟩), h3⟩)
  simp only [eq0, eq1, eq2, defeqG_eq hk] at h
  exact h

/-- `Nat.ble`. -/
theorem bleEqB_of
    (h0 : atOpB B ``Nat.ble (fun ηN hN ηB hB ηOp hO => eq1 k hE ηN hN (boolG ηB hB) (opG ηOp hO (zeroG ηN hN) (.var 0)) (boolLitG ηB hB true)) = true)
    (h1 : atOpB B ``Nat.ble (fun ηN hN ηB hB ηOp hO => eq1 k hE ηN hN (boolG ηB hB) (opG ηOp hO (succG ηN hN (.var 0)) (zeroG ηN hN))
      (boolLitG ηB hB false)) = true)
    (h2 : atOpB B ``Nat.ble (fun ηN hN ηB hB ηOp hO => eq2 k hE ηN hN (boolG ηB hB) (opG ηOp hO (succG ηN hN (.var 0)) (succG ηN hN (.var 1)))
      (opG ηOp hO (.var 0) (.var 1))) = true) : bleEqB k E hE B = true := by
  have h := atOpB_and.trans (Bool.and_eq_true_iff.2 ⟨atOpB_and.trans (Bool.and_eq_true_iff.2 ⟨h0, h1⟩), h2⟩)
  simp only [eq0, eq1, eq2, defeqG_eq hk] at h
  exact h

/-- `Nat.sub`, which steps through `Nat.pred`. -/
theorem subEqB_of
    (h0 : atOp2 B ``Nat.sub ``Nat.pred (fun ηN hN ηP hP _ _ => eq0 k hE (natG ηN hN) (op1G ηP hP (zeroG ηN hN)) (zeroG ηN hN)) = true)
    (h1 : atOp2 B ``Nat.sub ``Nat.pred (fun ηN hN ηP hP _ _ => eq1 k hE ηN hN (natG ηN hN) (op1G ηP hP (succG ηN hN (.var 0))) (.var 0)) = true)
    (h2 : atOp2 B ``Nat.sub ``Nat.pred (fun ηN hN ηP hP _ _ => eq1 k hE ηN hN (natG ηN hN) (op1G ηP hP (.var 0)) (op1G ηP hP (.var 0))) = true)
    (h3 : atOp2 B ``Nat.sub ``Nat.pred (fun ηN hN _ _ ηOp hO => eq1 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN)) (.var 0)) = true)
    (h4 : atOp2 B ``Nat.sub ``Nat.pred (fun ηN hN ηP hP ηOp hO => eq2 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (op1G ηP hP (opG ηOp hO (.var 0) (.var 1)))) = true) : subEqB k E hE B = true := by
  have h := atOp2_and.trans (Bool.and_eq_true_iff.2 ⟨atOp2_and.trans (Bool.and_eq_true_iff.2 ⟨atOp2_and.trans (Bool.and_eq_true_iff.2
    ⟨atOp2_and.trans (Bool.and_eq_true_iff.2 ⟨h0, h1⟩), h2⟩), h3⟩), h4⟩)
  simp only [eq0, eq1, eq2, defeqG_eq hk] at h
  exact h

/-- `Nat.mul`, which steps through `Nat.add`. -/
theorem mulEqB_of
    (h0 : atOp2 B ``Nat.mul ``Nat.add (fun ηN hN _ _ ηOp hO => eq1 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN)) (zeroG ηN hN)) = true)
    (h1 : atOp2 B ``Nat.mul ``Nat.add (fun ηN hN ηA hA ηOp hO => eq2 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (opG ηA hA (opG ηOp hO (.var 0) (.var 1)) (.var 0))) = true)
    (h2 : atOp2 B ``Nat.mul ``Nat.add (fun ηN hN ηA hA _ _ => eq2 k hE ηN hN (natG ηN hN) (opG ηA hA (.var 0) (.var 1))
      (opG ηA hA (.var 0) (.var 1))) = true) : mulEqB k E hE B = true := by
  have h := atOp2_and.trans (Bool.and_eq_true_iff.2 ⟨atOp2_and.trans (Bool.and_eq_true_iff.2 ⟨h0, h1⟩), h2⟩)
  simp only [eq0, eq1, eq2, defeqG_eq hk] at h
  exact h

/-- `Nat.shiftLeft`, which steps through `Nat.mul`. -/
theorem shlEqB_of
    (h0 : atOp2 B ``Nat.shiftLeft ``Nat.mul (fun ηN hN _ _ ηOp hO => eq1 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN))
      (.var 0)) = true)
    (h1 : atOp2 B ``Nat.shiftLeft ``Nat.mul (fun ηN hN ηM hM ηOp hO => eq2 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (opG ηOp hO (opG ηM hM (twoG ηN hN) (.var 0)) (.var 1))) = true)
    (h2 : atOp2 B ``Nat.shiftLeft ``Nat.mul (fun ηN hN _ _ ηOp hO => eq2 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (.var 1))
      (opG ηOp hO (.var 0) (.var 1))) = true) : shlEqB k E hE B = true := by
  have h := atOp2_and.trans (Bool.and_eq_true_iff.2 ⟨atOp2_and.trans (Bool.and_eq_true_iff.2 ⟨h0, h1⟩), h2⟩)
  simp only [eq0, eq1, eq2, defeqG_eq hk] at h
  exact h

/-- `Nat.pow`, which steps through `Nat.mul`. -/
theorem powEqB_of
    (h0 : atOp2 B ``Nat.pow ``Nat.mul (fun ηN hN _ _ ηOp hO => eq1 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN)) (oneG ηN hN)) = true)
    (h1 : atOp2 B ``Nat.pow ``Nat.mul (fun ηN hN ηM hM ηOp hO => eq2 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (opG ηM hM (opG ηOp hO (.var 0) (.var 1)) (.var 0))) = true)
    (h2 : atOp2 B ``Nat.pow ``Nat.mul (fun ηN hN ηM hM _ _ => eq2 k hE ηN hN (natG ηN hN) (opG ηM hM (.var 0) (.var 1))
      (opG ηM hM (.var 0) (.var 1))) = true) : powEqB k E hE B = true := by
  have h := atOp2_and.trans (Bool.and_eq_true_iff.2 ⟨atOp2_and.trans (Bool.and_eq_true_iff.2 ⟨h0, h1⟩), h2⟩)
  simp only [eq0, eq1, eq2, defeqG_eq hk] at h
  exact h

/-- `Nat.shiftRight`, which steps through `Nat.div`. -/
theorem shrEqB_of
    (h0 : atOp2 B ``Nat.shiftRight ``Nat.div (fun ηN hN _ _ ηOp hO => eq1 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN))
      (.var 0)) = true)
    (h1 : atOp2 B ``Nat.shiftRight ``Nat.div (fun ηN hN ηD hD ηOp hO => eq2 k hE ηN hN (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (opG ηD hD (opG ηOp hO (.var 0) (.var 1)) (twoG ηN hN))) = true)
    (h2 : atOp2 B ``Nat.shiftRight ``Nat.div (fun ηN hN ηD hD _ _ => eq2 k hE ηN hN (natG ηN hN) (opG ηD hD (.var 0) (.var 1))
      (opG ηD hD (.var 0) (.var 1))) = true) : shrEqB k E hE B = true := by
  have h := atOp2_and.trans (Bool.and_eq_true_iff.2 ⟨atOp2_and.trans (Bool.and_eq_true_iff.2 ⟨h0, h1⟩), h2⟩)
  simp only [eq0, eq1, eq2, defeqG_eq hk] at h
  exact h

end EraseProof.MachineEnv.OpsSplit
