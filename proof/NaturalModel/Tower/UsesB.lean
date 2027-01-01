import NaturalModel.Struct3.OracleHead

/-!
# `Uses` by computation

`usesB E a Γ e` decides, by the level inference `lvlE2` and a Boolean table `a` of heads, that `e` uses
only heads of the table outside proofs. It is sound for the oracle `pfL2 E` (`usesB_sound`). `letE`
is refused.
-/

set_option autoImplicit false

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics

variable {ζ : Sigs}

/-- The position of a head, from the last entry. -/
def headPos : {ζ : Sigs} → {sig : Sig} → Head ζ sig → ℕ
  | _, _, .here => 0
  | _, _, .there θ => headPos θ + 1

theorem headPos_inj : ∀ {ζ : Sigs} {s s' : Sig} (θ : Head ζ s) (θ' : Head ζ s'),
    headPos θ = headPos θ' → (⟨s, θ⟩ : Σ s, Head ζ s) = ⟨s', θ'⟩
  | _, _, _, .here, .here, _ => rfl
  | _, _, _, .here, .there _, h => by simp [headPos] at h
  | _, _, _, .there _, .here, h => by simp [headPos] at h
  | _, _, _, .there θ, .there θ', h => by
    have := headPos_inj θ θ' (by simpa [headPos] using h)
    cases this; rfl

/-- The heads at given positions: constants, constructors, recursors. No quotient. -/
def allowAt (cs ks rs : List ℕ) : Allow ζ where
  const θ := headPos θ ∈ cs
  ctor θ := headPos θ ∈ ks
  recr θ := headPos θ ∈ rs
  quot _ := False

variable (E : Env ζ) (cs ks rs : List ℕ)

/-- `lvlE2` finds that `e` is a proof. -/
def isPfB {n : ℕ} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n) : Bool :=
  lvlE2 E fuelL Γ (ctxLevels2 E Γ) e == some 0

theorem isPfB_sound {n : ℕ} {Γ : Ctx ζ 0 0 n} {e : Expr ζ 0 n} (h : isPfB E Γ e = true) :
    pfL2 E Γ e = true := by
  have h : lvlE2 E fuelL Γ (ctxLevels2 E Γ) e = some 0 := by simpa [isPfB] using h
  simp [pfL2, h]

/-- All heads of `e` outside proofs are in the table. -/
def usesB : {n : ℕ} → Ctx ζ 0 0 n → Expr ζ 0 n → Bool
  | _, _, .var _ => true
  | _, _, .sort _ => true
  | _, Γ, e@(.const θ _) => cs.contains (headPos θ) || isPfB E Γ e
  | _, _, .ind .. => true
  | _, Γ, e@(.ctor θ _ _ _ _ fds recFds) =>
    (ks.contains (headPos θ) && ((List.finRange _).all fun f => usesB Γ (fds f)) &&
      ((List.finRange _).all fun f => usesB Γ (recFds f))) || isPfB E Γ e
  | _, Γ, e@(.recr θ _ _ _ _ _ mins _ maj) =>
    (rs.contains (headPos θ) && ((List.finRange _).all fun s => (List.finRange _).all fun c =>
      usesB Γ (mins s c)) && usesB Γ maj) || isPfB E Γ e
  | _, _, .quot .. => true
  | _, Γ, e@(.quotMk ..) => isPfB E Γ e
  | _, Γ, e@(.quotLift ..) => isPfB E Γ e
  | _, Γ, e@(.quotInd ..) => isPfB E Γ e
  | _, Γ, e@(.app f a) => (usesB Γ f && usesB Γ a) || isPfB E Γ e
  | _, Γ, e@(.lam t b) => usesB (Γ.snoc t) b || isPfB E Γ e
  | _, _, .forallE .. => true
  | _, Γ, e@(.letE ..) => isPfB E Γ e

theorem usesB_sound {n : ℕ} (e : Expr ζ 0 n) : ∀ (Γ : Ctx ζ 0 0 n), usesB E cs ks rs Γ e = true →
    Uses (pfL2 E) (allowAt cs ks rs) Γ e := by
  induction e with
  | var | sort | ind | quot | forallE => intro Γ _; rw [Uses]; trivial
  | const θ ls =>
    intro Γ h
    rw [Uses]
    simp only [usesB, Bool.or_eq_true, List.contains_iff_mem] at h
    exact h.symm.imp (isPfB_sound E) id
  | ctor θ s c ls ps fds recFds _ ihf ihr =>
    intro Γ h
    rw [Uses]
    simp only [usesB, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
      List.mem_finRange, forall_const] at h
    exact h.symm.imp (isPfB_sound E) fun h => ⟨h.1.1, fun f => ihf f Γ (h.1.2 f), fun f => ihr f Γ (h.2 f)⟩
  | recr θ s ls l ps ms mins is maj _ _ ihm _ ihj =>
    intro Γ h
    rw [Uses]
    simp only [usesB, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
      List.mem_finRange, forall_const] at h
    exact h.symm.imp (isPfB_sound E) fun h => ⟨h.1.1, fun s c => ihm s c Γ (h.1.2 s c), ihj Γ h.2⟩
  | quotMk => intro Γ h; rw [Uses]; exact .inl (isPfB_sound E h)
  | quotLift => intro Γ h; rw [Uses]; exact .inl (isPfB_sound E h)
  | quotInd => intro Γ h; rw [Uses]; exact .inl (isPfB_sound E h)
  | letE => intro Γ h; rw [Uses]; exact .inl (isPfB_sound E h)
  | app f a ihf iha =>
    intro Γ h
    rw [Uses]
    simp only [usesB, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.symm.imp (isPfB_sound E) fun h => ⟨ihf Γ h.1, iha Γ h.2⟩
  | lam t b _ ihb =>
    intro Γ h
    rw [Uses]
    simp only [usesB, Bool.or_eq_true] at h
    exact h.symm.imp (isPfB_sound E) (ihb _)

end NaturalModel.Struct3
