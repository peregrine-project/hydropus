import Lean.Expr

/-!
# A Boolean equality of Lean terms

Lean's `Expr` and `Level` have no `DecidableEq` (their `BEq` is the opaque `Expr.eqv`), so the checks
of `EnvCheck.lean` that compare Lean terms use `exprEqL`, a structural equality that the kernel
evaluates, with `exprEqL_sound`.
-/

open Lean

namespace EraseProof.ProgModel.Gen

/-- Structural equality of universe levels (metavariables compared by name). -/
def levelEqL : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEqL a b
  | .max a b, .max c d => levelEqL a c && levelEqL b d
  | .imax a b, .imax c d => levelEqL a c && levelEqL b d
  | .param a, .param b => a == b
  | .mvar a, .mvar b => a.name == b.name
  | _, _ => false

theorem levelEqL_sound : ∀ {a b : Level}, levelEqL a b = true → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => by rw [levelEqL_sound (a := a) (b := b) h]
  | .max a b, .max c d, h => by
    simp only [levelEqL, Bool.and_eq_true] at h
    rw [levelEqL_sound h.1, levelEqL_sound h.2]
  | .imax a b, .imax c d, h => by
    simp only [levelEqL, Bool.and_eq_true] at h
    rw [levelEqL_sound h.1, levelEqL_sound h.2]
  | .param a, .param b, h => by simp only [levelEqL, beq_iff_eq] at h; rw [h]
  | .mvar ⟨a⟩, .mvar ⟨b⟩, h => by simp only [levelEqL, beq_iff_eq] at h; rw [h]
  | .zero, .succ _, h | .zero, .max .., h | .zero, .imax .., h | .zero, .param _, h
  | .zero, .mvar _, h => by simp [levelEqL] at h
  | .succ _, .zero, h | .succ _, .max .., h | .succ _, .imax .., h | .succ _, .param _, h
  | .succ _, .mvar _, h => by simp [levelEqL] at h
  | .max .., .zero, h | .max .., .succ _, h | .max .., .imax .., h | .max .., .param _, h
  | .max .., .mvar _, h => by simp [levelEqL] at h
  | .imax .., .zero, h | .imax .., .succ _, h | .imax .., .max .., h | .imax .., .param _, h
  | .imax .., .mvar _, h => by simp [levelEqL] at h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max .., h | .param _, .imax .., h
  | .param _, .mvar _, h => by simp [levelEqL] at h
  | .mvar _, .zero, h | .mvar _, .succ _, h | .mvar _, .max .., h | .mvar _, .imax .., h
  | .mvar _, .param _, h => by simp [levelEqL] at h

def levelsEqL : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEqL a b && levelsEqL as bs
  | _, _ => false

theorem levelsEqL_sound : ∀ {as bs : List Level}, levelsEqL as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [levelsEqL, Bool.and_eq_true] at h
    rw [levelEqL_sound h.1, levelsEqL_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [levelsEqL] at h

def binderInfoEqL : BinderInfo → BinderInfo → Bool
  | .default, .default | .implicit, .implicit | .strictImplicit, .strictImplicit
  | .instImplicit, .instImplicit => true
  | _, _ => false

theorem binderInfoEqL_sound {a b : BinderInfo} (h : binderInfoEqL a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [binderInfoEqL] at h

def literalEqL : Literal → Literal → Bool
  | .natVal a, .natVal b => a == b
  | .strVal a, .strVal b => a == b
  | _, _ => false

theorem literalEqL_sound {a b : Literal} (h : literalEqL a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [literalEqL]

/-- Structural equality of Lean terms; `mdata` and metavariables are never equal. Lean's
`Expr` has no `DecidableEq` (its `BEq` is the opaque `Expr.eqv`), so the checks that compare
terms use this one, which the kernel evaluates. -/
def exprEqL : Lean.Expr → Lean.Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar x, .fvar y => x.name == y.name
  | .sort u, .sort v => levelEqL u v
  | .const c us, .const d vs => c == d && levelsEqL us vs
  | .app f a, .app g b => exprEqL f g && exprEqL a b
  | .lam n t b bi, .lam m s c bj => n == m && exprEqL t s && exprEqL b c && binderInfoEqL bi bj
  | .forallE n t b bi, .forallE m s c bj =>
    n == m && exprEqL t s && exprEqL b c && binderInfoEqL bi bj
  | .letE n t v b nd, .letE m s w c nd' =>
    n == m && exprEqL t s && exprEqL v w && exprEqL b c && nd == nd'
  | .lit l, .lit l' => literalEqL l l'
  | .proj S i e, .proj S' i' e' => S == S' && i == i' && exprEqL e e'
  | _, _ => false

theorem exprEqL_sound : ∀ {a b : Lean.Expr}, exprEqL a b = true → a = b := by
  intro a
  induction a with
  | bvar i => intro b h; cases b <;> simp_all [exprEqL]
  | fvar x => intro b h; cases b <;> simp_all [exprEqL]; cases x; cases ‹FVarId›; simp_all
  | mvar => intro b h; cases b <;> simp [exprEqL] at h
  | sort u => intro b h; cases b <;> simp [exprEqL] at h; rw [levelEqL_sound h]
  | const c us =>
    intro b h; cases b <;> simp only [exprEqL, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1, levelsEqL_sound h.2]
  | app f a ihf iha =>
    intro b h; cases b <;> simp only [exprEqL, Bool.and_eq_true, reduceCtorEq] at h
    rw [ihf h.1, iha h.2]
  | lam n t b bi iht ihb =>
    intro e h; cases e <;> simp only [exprEqL, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1.1.1, iht h.1.1.2, ihb h.1.2, binderInfoEqL_sound h.2]
  | forallE n t b bi iht ihb =>
    intro e h; cases e <;> simp only [exprEqL, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1.1.1, iht h.1.1.2, ihb h.1.2, binderInfoEqL_sound h.2]
  | letE n t v b nd iht ihv ihb =>
    intro e h; cases e <;> simp only [exprEqL, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1.1.1.1, iht h.1.1.1.2, ihv h.1.1.2, ihb h.1.2, h.2]
  | lit l => intro b h; cases b <;> simp [exprEqL] at h; rw [literalEqL_sound h]
  | mdata _ _ _ => intro b h; cases b <;> simp [exprEqL] at h
  | proj S i e ih =>
    intro b h; cases b <;> simp only [exprEqL, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1.1, h.1.2, ih h.2]


end EraseProof.ProgModel.Gen
