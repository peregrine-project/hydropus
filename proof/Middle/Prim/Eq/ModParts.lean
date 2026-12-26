import Middle.Prim.Eq.BitStop
import EraseProof.MachineEnv.ModGo

/-!
# The equation of `Nat.mod` in several runs

`ModGo.modEqB` checks 18 judgements in one run; over the environment of the word operations its kernel
run takes 95 s. `modJ i` is judgement `i`, with the checker of `ModGo.lean`; `modEqB_of_J` puts the
runs together. Counterpart: `DivM.divEqB_of_parts`.
-/

open Lean Erasure EraseProof AsmNat
open Metalean (Head EnvWF Ctx Sigs Env Expr)
open EraseProof.MachineEnv EraseProof.MachineEnv.DivGo EraseProof.MachineEnv.ModGo

namespace Middle.Prim.Eq

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- Judgement `i` of `ModGo.modSchemasG`. -/
def modJ (k : Nat) (hE : EnvWF E) (i : Nat) (A : Atoms ζ) (mc : CH ζ) : Bool :=
  match i with
  | 0 => defeqIn k hE (ctx5E k hE A) A.nat (jUL A) (mUR A)
  | 1 => tyIn k hE (ctx7E k hE A) (mCT A) A.nat
  | 2 => defeqIn k hE (ctx6E k hE A true) A.nat (mTL A) (mTR A)
  | 3 => defeqIn k hE (ctx6E k hE A false) A.nat (mFL A) (v 3)
  | 4 => tyIn k hE (ctx5gE k hE A) (jGo A) A.nat
  | 5 => tyIn k hE (ctx6E k hE A true) (jFl A) (jFlT A)
  | 6 => tyIn k hE (ctx2E k hE A) (jLt A) Expr.prop
  | 7 => tyIn k hE (ctx3bE k hE A) (jRefl A) Expr.prop
  | 8 => tyIn k hE (ctx2E k hE A) (jPr A) (jPrT A)
  | 9 => defeqIn k hE (ctx1E k hE A) A.nat (jD0 A) (v 0)
  | 10 => defeqIn k hE (ctxDE k hE A) A.nat (jD1L A) (jD1R A)
  | 11 => tyIn k hE (ctx1E k hE A) (jPz A) (jPzT A)
  | 12 => tyIn k hE (ctx1E k hE A) (jLs A) (jLsT A)
  | 13 => defeqIn k hE (ctx2E k hE A) A.nat (eUL A mc) (eUR A)
  | 14 => tyIn k hE (ctxM4E k hE A) (eCT A) A.nat
  | 15 => defeqIn k hE (ctxM3E k hE A true) A.nat (eTL A) (eTR A)
  | 16 => defeqIn k hE (ctxM3E k hE A false) A.nat (eFL A) (A.succ (v 0))
  | 17 => defeqIn k hE (ctx1E k hE A) A.nat (e0L A mc) A.zero
  | _ => true

/-- `modEqB` with a test `chk` of the judgements. -/
def modEqOn (chk : Atoms ζ → CH ζ → Bool) (B : Binds ζ) : Bool :=
  match B ``Nat.mod, B ``Nat.modCore, B ``Nat.sub, B ``Nat.ble, B ``Nat, B ``Bool, restOfM B with
  | none, _, _, _, _, _, _ => true
  | some (.const (kind := k0) (nl := n0) ηM), some (.const (kind := k1) (nl := n1) ηC),
      some (.const (kind := k2) (nl := n2) ηS), some (.const (kind := k3) (nl := n3) ηL),
      some (.ind (ι := ι) ηN s), some (.ind (ι := ι₂) ηB s₂), some R =>
    if n0 = 0 ∧ n2 = 0 ∧ n3 = 0 then
      match natSig? ι, boolSig? ι₂ with
      | some ⟨hN⟩, some ⟨hB⟩ => s.val == 0 && s₂.val == 0 &&
          chk (atomsG ηN hN ηB hB
            (R.consts ⟨k1, n1, ηC, fun _ => .zero⟩ ⟨k2, n2, ηS, fun _ => .zero⟩
              ⟨k3, n3, ηL, fun _ => .zero⟩)) ⟨k0, n0, ηM, fun _ => .zero⟩
      | _, _ => false
    else false
  | _, _, _, _, _, _, _ => false

/-- The judgements `lo ≤ i < lo + n`. -/
def modJs (k : Nat) (hE : EnvWF E) (lo : Nat) : Nat → Atoms ζ → CH ζ → Bool
  | 0, _, _ => true
  | n + 1, A, mc => modJs k hE lo n A mc && modJ k hE (lo + n) A mc

/-- **`modEqB` from four runs.** -/
theorem modEqB_of_J {k : Nat} {hE : EnvWF E} {B : Binds ζ}
    (h₁ : modEqOn (modJs k hE 0 1) B = true) (h₂ : modEqOn (modJs k hE 1 9) B = true)
    (h₃ : modEqOn (modJs k hE 10 3) B = true) (h₄ : modEqOn (modJs k hE 13 5) B = true) :
    modEqB k E hE B = true := by
  unfold modEqOn at h₁ h₂ h₃ h₄
  unfold modEqB
  generalize B ``Nat.mod = b0, B ``Nat.modCore = b1, B ``Nat.sub = b2, B ``Nat.ble = b3, B ``Nat = b4,
    B ``Bool = b5, restOfM B = b6 at h₁ h₂ h₃ h₄ ⊢
  split at h₁
  · rfl
  · rename_i k0 n0 ηM k1 n1 ηC k2 n2 ηS k3 n3 ηL ι ηN s ι₂ ηB s₂ R
    split at h₁
    · rename_i hn
      simp only [hn, and_self, ite_true] at h₂ h₃ h₄ ⊢
      generalize natSig? ι = x, boolSig? ι₂ = y at h₁ h₂ h₃ h₄ ⊢
      split at h₁
      · simp only [Bool.and_eq_true, modJs, modJ, Nat.add_zero, Nat.reduceAdd,
          true_and] at h₁ h₂ h₃ h₄
        simp only [Bool.and_eq_true, modSchemasG, h₁, h₂, h₃, h₄, and_self]
      · cases h₁
    · cases h₁
  · cases h₁

end Middle.Prim.Eq
