import NaturalModel.Er.Arity
import EraseProof.Oracle.Sound

/-!
# The run of the shipped oracle and the oracles of the relation

`Erasure.Pure.isErasable` is the oracle that the eraser runs. For a Lean term `e` that translates to a
typed term `t` without universe parameters:

* `isErasable_yes`: the answer `true` gives "yes" of `pf` or of `canonTy E` at `t`, for every correct
  proof oracle `pf`. So the node may be boxed.
* `isErasable_no`: the answer `false` gives `pf Γ t = false`, **if the level query
  `Pure.typeLevel` at the same node succeeds**. The premise is needed: `isErasable` answers `false`,
  and not an error, when the type of the type does not reduce to a sort
  (`Er/OracleStuck.lean`).
* `strictErasable`: the oracle that is an error in that case. `strictErasable_agrees`: both halves
  for it, without the premise.
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Lean Erasure
open Metalean (Defeq TypeEq EnvWF Sigs)
open Metalean.StructSemantics EraseProof
open NaturalModel.Struct3

variable {ζ : Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} {n : Nat}
  {Γ : Metalean.Ctx ζ 0 0 n} {Δ : MLCtx ζ 0 n} {cx : Pure.Ctx} {fuel : Nat} {ls : List Local}
  {e : Lean.Expr} {t : Metalean.Expr ζ 0 n} {pf : ProofOracle ζ}

/-- **The answer "erasable" is correct**: the node is a proof or has an arity as its type. -/
theorem isErasable_yes (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv cx.decls P)
    (hpf : OracleOK E pf) (hΓ : E[Γ] ⊢ ok) (hloc : LocalsOK E B List.nil Γ Δ ls)
    (hnb : ∀ i, Δ.findB i = none) (he : TrM E B List.nil Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (h : Pure.isErasable cx fuel ls e = .ok true) : (pf Γ t || canonTy E Γ t) = true := by
  obtain ⟨t', he', T, hT, hA⟩ := Pure.isErasable_sound henv hE hsub hΓ hloc hnb he ht h
  obtain ⟨U, hU⟩ := ht
  have hT' : E[Γ] ⊢ t : T := OracleInfer.trM_retype hE hΓ he he' hU hT
  rcases hA with hA | hP
  · rw [canonTy_iff.2 ⟨hΓ, T, hT', hA⟩, Bool.or_true]
  · have h0 : pf Γ t = true := (hpf _ _ _ _ hΓ hT' hP).2 (by simp)
    simp [h0]

/-- A level without parameters that is not evidently zero is not zero. -/
theorem eval_ne_zero_of_not_alwaysZero : ∀ {u : Lean.Level} {l : Metalean.Level 0},
    TrLevel List.nil u = some l → Pure.alwaysZero u = false → l.eval ν0 ≠ 0
  | .zero, _, _, hz => by simp [Pure.alwaysZero] at hz
  | .succ a, l, h, _ => by
    simp only [TrLevel, Option.map_eq_some_iff] at h
    obtain ⟨a', -, rfl⟩ := h
    simp
  | .max a b, l, h, hz => by
    simp only [TrLevel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Pure.alwaysZero, Bool.and_eq_false_iff] at hz
    simp only [Metalean.Level.eval_max]
    unfold Nat.max
    rcases hz with hz | hz
    · have := eval_ne_zero_of_not_alwaysZero ha hz; omega
    · have := eval_ne_zero_of_not_alwaysZero hb hz; omega
  | .imax a b, l, h, hz => by
    simp only [TrLevel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Pure.alwaysZero] at hz
    have := eval_ne_zero_of_not_alwaysZero hb hz
    simp only [Metalean.Level.eval_imax, Nat.imax_eq_max this]
    unfold Nat.max
    omega
  | .param _, _, h, _ => by
    simp only [TrLevel, Option.map_eq_some_iff] at h
    obtain ⟨p, -, -⟩ := h
    exact p.elim0
  | .mvar _, _, h, _ => by cases h

/-- **The answer "not erasable" is correct where the level query succeeds**: the node is no proof. -/
theorem isErasable_no (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv cx.decls P)
    (hpf : OracleOK E pf) (hΓ : E[Γ] ⊢ ok) (hloc : LocalsOK E B List.nil Γ Δ ls)
    (hnb : ∀ i, Δ.findB i = none) (he : TrM E B List.nil Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (h : Pure.isErasable cx fuel ls e = .ok false) {u : Lean.Level}
    (hu : Pure.typeLevel cx fuel ls e = .ok u) : pf Γ t = false := by
  have hz : Pure.alwaysZero u = false := by
    rcases OracleSound.isErasable_cases h with ⟨c, us, v, hsp, hf⟩ | ⟨T, ba, h1, -, hyes, hno⟩
    · exfalso
      unfold Pure.isErasable at h
      generalize spine e = x at h hsp
      obtain ⟨x, y⟩ := x
      cases hsp
      simp [hf, pure, Except.pure] at h
    · cases ba with
      | true => cases hyes rfl
      | false =>
        obtain ⟨S, w, h3, h4, hw⟩ := hno rfl
        simp only [Pure.typeLevel, h1, h3, h4, bind, Except.bind] at hu
        rcases hw with ⟨u', rfl, hz⟩ | ⟨hns, -⟩
        · simp only [pure, Except.pure, Except.ok.injEq] at hu
          exact hu ▸ hz.symm
        · cases w with
          | sort u' => exact absurd rfl (hns u')
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at hu
  obtain ⟨l, T, hl, hT, hs⟩ := Pure.typeLevel_sound henv hE hsub hΓ hloc hnb he ht hu
  exact Bool.eq_false_iff.2 fun hp =>
    eval_ne_zero_of_not_alwaysZero hl hz ((hpf _ _ _ _ hΓ hT hs).1 hp)

/-! ## The strict oracle -/

/-- The shipped oracle, with an error where it answers "not erasable" and the level of the type is
not found. -/
def strictErasable (cx : Pure.Ctx) (fuel : Nat) (ls : List Local) (e : Lean.Expr) :
    Except EraseError Bool :=
  match Pure.isErasable cx fuel ls e with
  | .ok true => .ok true
  | .ok false => (Pure.typeLevel cx fuel ls e).map fun _ => false
  | .error err => .error err

/-- Where the strict oracle answers, the shipped oracle gives the same answer. -/
theorem strictErasable_shipped {b : Bool} (h : strictErasable cx fuel ls e = .ok b) :
    Pure.isErasable cx fuel ls e = .ok b := by
  unfold strictErasable at h
  split at h
  · cases h; assumption
  · rcases hu : Pure.typeLevel cx fuel ls e with _ | u
    · rw [hu] at h; cases h
    · rw [hu] at h; cases h; assumption
  · cases h

/-- **Both halves for the strict oracle**: "erasable" only at a proof or an arity, "not erasable"
only at a node that is no proof. -/
theorem strictErasable_agrees (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv cx.decls P)
    (hpf : OracleOK E pf) (hΓ : E[Γ] ⊢ ok) (hloc : LocalsOK E B List.nil Γ Δ ls)
    (hnb : ∀ i, Δ.findB i = none) (he : TrM E B List.nil Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T) {b : Bool}
    (h : strictErasable cx fuel ls e = .ok b) :
    (b = true → (pf Γ t || canonTy E Γ t) = true) ∧ (b = false → pf Γ t = false) := by
  have h' := strictErasable_shipped h
  refine ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
  · exact isErasable_yes henv hE hsub hpf hΓ hloc hnb he ht h'
  · rcases hu : Pure.typeLevel cx fuel ls e with _ | u
    · simp [strictErasable, h', hu, Except.map] at h
    · exact isErasable_no henv hE hsub hpf hΓ hloc hnb he ht h' hu

end NaturalModel.E4
