import EraseProof.MachineEnv.ModGo

/-!
# The check of `Nat.mod` in one run per judgement

`ModGo.modEqB` checks 18 judgements in one kernel evaluation, which exceeds 12 GB on the environment of a program with
`Nat.mod`. This file splits the check into one run for each judgement: `modEqB_of_parts`.

Counterpart: none.
-/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivGo
open EraseProof.MachineEnv.ModGo
open Metalean (EnvWF Env Sigs Expr)

namespace Middle.ComposeK.Iface19

variable {ζ : Sigs} {E : Env ζ}

/-- `modEqB` with the check `chk` of the judgements. -/
def modEqOn (chk : DivGo.Atoms ζ → CH ζ → Bool) (B : Binds ζ) : Bool :=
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

theorem modEqOn_and {c₁ c₂ c : DivGo.Atoms ζ → CH ζ → Bool} {B : Binds ζ}
    (hc : ∀ A mc, c₁ A mc = true → c₂ A mc = true → c A mc = true)
    (h₁ : modEqOn c₁ B = true) (h₂ : modEqOn c₂ B = true) : modEqOn c B = true := by
  unfold modEqOn at h₁ h₂ ⊢
  generalize B ``Nat.mod = b0, B ``Nat.modCore = b1, B ``Nat.sub = b2, B ``Nat.ble = b3, B ``Nat = b4,
    B ``Bool = b5, restOfM B = b6 at h₁ h₂ ⊢
  split at h₁
  · rfl
  · rename_i ι ηN s ι₂ ηB s₂ R
    split at h₁
    · rename_i hn
      simp only [hn, and_self, ite_true] at h₂ ⊢
      generalize natSig? ι = x, boolSig? ι₂ = y at h₁ h₂ ⊢
      split at h₁
      · simp only [Bool.and_eq_true] at h₁ h₂ ⊢
        exact ⟨h₁.1, hc _ _ h₁.2 h₂.2⟩
      · cases h₁
    · cases h₁
  · cases h₁

/-- The judgement `i` of `modSchemasG`. -/
def modJ (k : Nat) (hE : EnvWF E) (i : Nat) (A : DivGo.Atoms ζ) (mc : CH ζ) : Bool :=
  match i with
  | 0 => defeqIn k hE (ctx5E k hE A) A.nat (jUL A) (mUR A)
  | 1 => tyIn k hE (ctx7E k hE A) (mCT A) A.nat
  | 2 => defeqIn k hE (ctx6E k hE A true) A.nat (mTL A) (mTR A)
  | 3 => defeqIn k hE (ctx6E k hE A false) A.nat (mFL A) (.var ⟨3, by decide⟩)
  | 4 => tyIn k hE (ctx5gE k hE A) (jGo A) A.nat
  | 5 => tyIn k hE (ctx6E k hE A true) (jFl A) (jFlT A)
  | 6 => tyIn k hE (ctx2E k hE A) (jLt A) Expr.prop
  | 7 => tyIn k hE (ctx3bE k hE A) (jRefl A) Expr.prop
  | 8 => tyIn k hE (ctx2E k hE A) (jPr A) (jPrT A)
  | 9 => defeqIn k hE (ctx1E k hE A) A.nat (jD0 A) (.var ⟨0, by decide⟩)
  | 10 => defeqIn k hE (ctxDE k hE A) A.nat (jD1L A) (jD1R A)
  | 11 => tyIn k hE (ctx1E k hE A) (jPz A) (jPzT A)
  | 12 => tyIn k hE (ctx1E k hE A) (jLs A) (jLsT A)
  | 13 => defeqIn k hE (ctx2E k hE A) A.nat (eUL A mc) (eUR A)
  | 14 => tyIn k hE (ctxM4E k hE A) (eCT A) A.nat
  | 15 => defeqIn k hE (ctxM3E k hE A true) A.nat (eTL A) (eTR A)
  | 16 => defeqIn k hE (ctxM3E k hE A false) A.nat (eFL A) (A.succ (.var ⟨0, by decide⟩))
  | 17 => defeqIn k hE (ctx1E k hE A) A.nat (e0L A mc) A.zero
  | _ + 18 => true

/-- The judgements below `n`. -/
def modUpTo (k : Nat) (hE : EnvWF E) : Nat → DivGo.Atoms ζ → CH ζ → Bool
  | 0, A, mc => modJ k hE 0 A mc
  | n + 1, A, mc => modUpTo k hE n A mc && modJ k hE (n + 1) A mc

theorem modUpTo_of {k : Nat} {hE : EnvWF E} {B : Binds ζ}
    (h : ∀ i < 18, modEqOn (modJ k hE i) B = true) : ∀ n < 18, modEqOn (modUpTo k hE n) B = true
  | 0, hn => h 0 hn
  | n + 1, hn => modEqOn_and (fun _ _ a b => Bool.and_eq_true_iff.2 ⟨a, b⟩)
      (modUpTo_of h n (Nat.lt_of_succ_lt hn)) (h (n + 1) hn)

/-- **`modEqB` from one run per judgement.** -/
theorem modEqB_of_parts {k : Nat} {hE : EnvWF E} {B : Binds ζ}
    (h : ∀ i < 18, modEqOn (modJ k hE i) B = true) : modEqB k E hE B = true :=
  modUpTo_of h 17 (by decide)

end Middle.ComposeK.Iface19
