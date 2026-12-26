import LcnfProof.Impure.Semantics

/-!
# Monotonicity of the λpure interpreter in its fuel

`evalCode_mono`: a run of `evalCode` (and of `evalLet`, `callDecl`, `applyVal`) that returns a value
returns the same value with more fuel. The correctness proof of pass B composes runs of subterms,
each with some fuel that is not known; this lemma brings them to a common fuel.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Impure

theorem Res.bind_eq_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} :
    Res.bind x f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Res.bind]

theorem bind_eq_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b :=
  Res.bind_eq_ok

/-- One more unit of fuel preserves a result. -/
theorem fuel_step (P : IProg) : ∀ n : Nat,
    (∀ ρ c r, evalCode P n ρ c = .ok r → evalCode P (n + 1) ρ c = .ok r) ∧
    (∀ ρ e r, evalLet P n ρ e = .ok r → evalLet P (n + 1) ρ e = .ok r) ∧
    (∀ f vs r, callDecl P n f vs = .ok r → callDecl P (n + 1) f vs = .ok r) ∧
    (∀ v vs r, applyVal P n v vs = .ok r → applyVal P (n + 1) v vs = .ok r)
  | 0 => ⟨fun _ _ _ h => by simp [evalCode] at h, fun _ _ _ h => by simp [evalLet] at h,
      fun _ _ _ h => by simp [callDecl] at h, fun _ _ _ h => by simp [applyVal] at h⟩
  | n + 1 => by
    obtain ⟨ihC, ihL, ihD, ihA⟩ := fuel_step P n
    refine ⟨fun ρ c r h => ?_, fun ρ e r h => ?_, fun f vs r h => ?_, fun v vs r h => ?_⟩
    · cases c with
      | «let» d k =>
        simp only [evalCode] at h ⊢
        obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
        exact bind_eq_ok.mpr ⟨a, ihL _ _ _ h1, ihC _ _ _ h2⟩
      | jp d k =>
        simp only [evalCode] at h ⊢
        exact ihC _ _ _ h
      | jmp j as =>
        simp only [evalCode] at h ⊢
        obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
        refine bind_eq_ok.mpr ⟨vs, h1, ?_⟩
        revert h2
        split
        · split
          · exact ihC _ _ _
          · intro h2; cases h2
        · intro h2; cases h2
      | cases cs =>
        simp only [evalCode] at h ⊢
        revert h
        split
        · split
          · exact ihC _ _ _
          · intro h; cases h
        · intro h; cases h
      | «return» x => simpa [evalCode] using h
      | uset x i y k =>
        simp only [evalCode] at h ⊢
        obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
        exact bind_eq_ok.mpr ⟨a, h1, ihC _ _ _ h2⟩
      | sset x i off y ty k =>
        simp only [evalCode] at h ⊢
        obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
        exact bind_eq_ok.mpr ⟨a, h1, ihC _ _ _ h2⟩
      | «fun» d k hp => cases hp
      | unreach => simp [evalCode] at h
      | oset => simp [evalCode] at h
      | setTag => simp [evalCode] at h
      | inc => simp [evalCode] at h
      | dec => simp [evalCode] at h
      | del => simp [evalCode] at h
    · cases e with
      | fap f as =>
        simp only [evalLet] at h ⊢
        obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
        exact bind_eq_ok.mpr ⟨vs, h1, ihD _ _ _ h2⟩
      | fvar f as =>
        simp only [evalLet] at h ⊢
        obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
        refine bind_eq_ok.mpr ⟨vs, h1, ?_⟩
        revert h2
        split
        · exact ihA _ _ _
        · intro h2; cases h2
      | proj _ _ _ hp => cases hp
      | const _ _ _ hp => cases hp
      | _ => first | (simp [evalLet] at h; done) | simpa [evalLet] using h
    · simp only [callDecl] at h ⊢
      revert h
      split
      · split
        · split
          · exact ihC _ _ _
          · intro h; cases h
        · exact id
      · exact id
    · cases vs with
      | nil => simpa [applyVal] using h
      | cons a as =>
        cases v with
        | pap f us =>
          simp only [applyVal] at h ⊢
          revert h
          split
          · split
            · exact id
            · intro h
              obtain ⟨w, h1, h2⟩ := bind_eq_ok.mp h
              exact bind_eq_ok.mpr ⟨w, ihD _ _ _ h1, ihA _ _ _ h2⟩
          · intro h; cases h
        | _ => simp [applyVal] at h

/-- **Monotonicity in the fuel.** -/
theorem evalCode_mono {P : IProg} {n m : Nat} {ρ : IEnv} {c : Code .impure} {r : IVal}
    (h : evalCode P n ρ c = .ok r) (hnm : n ≤ m) : evalCode P m ρ c = .ok r := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (fuel_step P _).1 _ _ _ ih

theorem applyVal_mono {P : IProg} {n m : Nat} {v : IVal} {vs : List IVal} {r : IVal}
    (h : applyVal P n v vs = .ok r) (hnm : n ≤ m) : applyVal P m v vs = .ok r := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (fuel_step P _).2.2.2 _ _ _ ih

theorem callDecl_mono {P : IProg} {n m : Nat} {f : Name} {vs : List IVal} {r : IVal}
    (h : callDecl P n f vs = .ok r) (hnm : n ≤ m) : callDecl P m f vs = .ok r := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (fuel_step P _).2.2.1 _ _ _ ih

theorem evalDecl_mono {P : IProg} {n m : Nat} {c : Name} {r : IVal}
    (h : evalDecl P n c = .ok r) (hnm : n ≤ m) : evalDecl P m c = .ok r := by
  unfold evalDecl at h ⊢
  revert h
  split
  · split
    · split
      · exact fun h => evalCode_mono h hnm
      · exact id
    · exact id
  · exact id

end LcnfProof.Impure
