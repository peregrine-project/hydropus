import EraseProof.MachineEnv.NE
import EraseProof.MachineEnv.BleOp
import EraseProof.MachineEnv.Sig

/-!
# The checks of the typing of the table constants and the levels

`foChecksB k E hE B`: `B` binds `Nat` and `Bool` to inductives of Metalean's signatures at sort
`0`, neither at level `0`, and every table constant that `B` binds is a Metalean constant without
universe parameters whose type, inferred by `SlowF` at fuel `k`, is a result type (`isRB`).
`foChecks_of_B` gives the hypotheses of `natNE_of` and `spineNE_of`.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)
open EraseProof.ProgModel.SlowF (holds_of_toBool ctxWF_nil)

namespace EraseProof.MachineEnv

variable {ζ : Sigs}

/-- `A` is the inductive `η₀` at sort `0` (heads compared by position; the other arguments are
empty for `Nat.sig` and `Bool.sig`). -/
def isIndB {ℓ n : Nat} {ι₀ : Metalean.IndSig} (η₀ : Head ζ (.inductive ι₀)) :
    Metalean.Expr ζ ℓ n → Bool
  | .ind η s _ _ _ => η.position == η₀.position && s.val == 0
  | _ => false

/-- **A syntactic test of `RTy`** at closed levels. -/
def isRB (E : Env ζ) {ιN : Metalean.IndSig} (ηN : Head ζ (.inductive ιN)) :
    {n : Nat} → Metalean.Expr ζ 0 n → Bool
  | _, .forallE A C => isIndB ηN A && isRB E ηN C
  | _, .ind η _ ls _ _ => Metalean.Level.eval (fun _ => 0) ((E.get η).block.level{ls}) != 0
  | _, _ => false

theorem nat_of_isIndB {ℓ n : Nat} {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {e : Metalean.Expr ζ ℓ n} (h : isIndB ηN e = true) : e = Metalean.Expr.nat ηN := by
  cases e with
  | ind η s ls ps is =>
    simp only [isIndB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hp, hs⟩ := h
    obtain ⟨hsig, he⟩ := position_inj η ηN hp
    cases hsig
    cases he
    have e1 : s = 0 := Fin.ext hs
    subst e1
    have h1 : ls = ![] := funext fun i => i.elim0
    have h2 : ps = ![] := funext fun i => i.elim0
    have h3 : is = ![] := funext fun i => i.elim0
    subst h1 h2 h3
    rfl
  | _ => simp [isIndB] at h

theorem bool_of_isIndB {ℓ n : Nat} {ηB : Head ζ (.inductive Metalean.Bool.sig)}
    {e : Metalean.Expr ζ ℓ n} (h : isIndB ηB e = true) : e = Metalean.Expr.bool ηB := by
  cases e with
  | ind η s ls ps is =>
    simp only [isIndB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hp, hs⟩ := h
    obtain ⟨hsig, he⟩ := position_inj η ηB hp
    cases hsig
    cases he
    have e1 : s = 0 := Fin.ext hs
    subst e1
    have h1 : ls = ![] := funext fun i => i.elim0
    have h2 : ps = ![] := funext fun i => i.elim0
    have h3 : is = ![] := funext fun i => i.elim0
    subst h1 h2 h3
    rfl
  | _ => simp [isIndB] at h

theorem rTy_of_isRB {E : Env ζ} {ηN : Head ζ (.inductive Metalean.Nat.sig)} :
    ∀ {n : Nat} {F : Metalean.Expr ζ 0 n}, isRB E ηN F = true → RTy E ηN F := by
  intro n F h
  cases F with
  | forallE A C =>
    simp only [isRB, Bool.and_eq_true] at h
    rw [nat_of_isIndB h.1]
    exact .arrow (rTy_of_isRB h.2)
  | ind η s ls ps is =>
    simp only [isRB, bne_iff_ne, ne_eq] at h
    refine .ind fun ν => ?_
    rw [show ν = fun _ => 0 from funext fun p => p.elim0]
    exact h
  | _ => simp [isRB] at h

/-- The universe levels of a constant without universe parameters. -/
def noLevels {nl : Nat} (h : nl = 0) : Fin nl → Metalean.Level 0 :=
  fun i => False.elim (by subst h; exact i.elim0)

/-- The typing of one table constant. -/
def constFOB (k : Nat) (E : Env ζ) (hE : EnvWF E) {ιN : Metalean.IndSig}
    (ηN : Head ζ (.inductive ιN)) : Option (MBinding ζ) → Bool
  | none => true
  | some (.const (nl := nl) η) =>
    if h : nl = 0 then
      match (EraseProof.ProgModel.SlowW.recSel k).infer hE ctxWF_nil
          (Metalean.Expr.const η (noLevels h) : Metalean.Expr ζ 0 0) with
      | .ok ⟨F, _⟩ => isRB E ηN F
      | .error _ => false
    else false
  | some _ => false

/-- **The check of `TableTyped`.** -/
def tableTypedB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) {ιN : Metalean.IndSig}
    (ηN : Head ζ (.inductive ιN)) : Bool :=
  kernelOps.all fun op => constFOB k E hE ηN (B op.name)

theorem tableTyped_of_B {k : Nat} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}
    {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    (h : tableTypedB k E hE B ηN = true) : TableTyped E B ηN := by
  intro c op b hk hb
  obtain ⟨hmem, rfl⟩ := kernelOp?_some hk
  have h1 := List.all_eq_true.1 h op hmem
  rw [hb] at h1
  cases b with
  | @const kind nl η =>
    simp only [constFOB] at h1
    split at h1
    · rename_i hnl
      subst hnl
      split at h1
      · rename_i F hF _
        have hl : noLevels (rfl : 0 = 0) = ![] := funext fun i => i.elim0
        rw [hl] at hF
        exact ⟨kind, η, F, rfl, rTy_of_isRB h1, hF⟩
      · cases h1
    · cases h1
  | _ => simp [constFOB] at h1

/-- **The check of the hypotheses of `natNE_of` and `spineNE_of`.** -/
def foChecksB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat, B ``Bool with
  | some (.ind (ι := ι) ηN s), some (.ind (ι := ι₂) ηB _) =>
    (natSig? ι).isSome && (boolSig? ι₂).isSome && s.val == 0 &&
      Metalean.Level.eval (fun _ => 0) (E.get ηN).block.level != 0 &&
      Metalean.Level.eval (fun _ => 0) (E.get ηB).block.level != 0 &&
      tableTypedB k E hE B ηN
  | _, _ => false

theorem foChecks_of_B {k : Nat} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}
    (h : foChecksB k E hE B = true) :
    ∃ ηN : Head ζ (.inductive Metalean.Nat.sig),
      TableTyped E B ηN ∧ B ``Nat = some (.ind ηN 0) ∧
      Metalean.Level.eval (fun p => p.elim0) (E.get ηN).block.level ≠ 0 := by
  unfold foChecksB at h
  split at h
  · rename_i ι ηN s ι₂ ηB s₂ hN hB
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, hs⟩, hlN⟩, hlB⟩, hT⟩ := h
    have e1 := sig_of_isSome h1
    have e2 := sig_of_isSome h2
    subst e1 e2
    have e : s = 0 := Fin.ext hs
    subst e
    have hν : (fun _ => 0 : Fin 0 → Nat) = fun p => p.elim0 := funext fun p => p.elim0
    rw [hν] at hlN
    exact ⟨ηN, tableTyped_of_B hT, hN, hlN⟩
  · cases h

end EraseProof.MachineEnv
