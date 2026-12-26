import LcnfProof.Keq.Subst

/-!
# Substitution, lifting, instantiation and `betaN`

`substF` commutes with lifting (`substF_lift`), with instantiation (`substF_inst`) and with
`betaN` (`substF_betaN_gen`); a closed term is unchanged (`substF_closed`). (Moved from
`SimConv.lean`, for `SimVar.lean`.)
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

theorem substF_nil : ∀ (e : Expr) (k : Nat), substF [] k e = e
  | .fvar _, _ => rfl
  | .app f a, k => by simp only [substF, substF_nil f k, substF_nil a k]
  | .lam n t b bi, k => by simp only [substF, substF_nil t k, substF_nil b (k + 1)]
  | .forallE n t b bi, k => by simp only [substF, substF_nil t k, substF_nil b (k + 1)]
  | .letE n t v b nd, k => by
    simp only [substF, substF_nil t k, substF_nil v k, substF_nil b (k + 1)]
  | .mdata m e, k => by simp only [substF, substF_nil e k]
  | .proj S i e, k => by simp only [substF, substF_nil e k]
  | .bvar _, _ | .const .., _ | .sort _, _ | .mvar _, _ | .lit _, _ => rfl

theorem lift_lift : ∀ (x : Expr) (c s k d : Nat), c ≤ s → s ≤ c + k →
    (x.liftLooseBVars' c k).liftLooseBVars' s d = x.liftLooseBVars' c (k + d)
  | .bvar i, c, s, k, d, h1, h2 => by
    simp only [Expr.liftLooseBVars']
    by_cases h : i < c
    · simp [h, show i < s by omega]
    · simp [h, show ¬ i + k < s by omega]; omega
  | .app f x, c, s, k, d, h1, h2 => by
    simp only [Expr.liftLooseBVars', lift_lift f c s k d h1 h2, lift_lift x c s k d h1 h2]
  | .lam n t b bi, c, s, k, d, h1, h2 => by
    simp only [Expr.liftLooseBVars', lift_lift t c s k d h1 h2,
      lift_lift b (c + 1) (s + 1) k d (by omega) (by omega)]
  | .forallE n t b bi, c, s, k, d, h1, h2 => by
    simp only [Expr.liftLooseBVars', lift_lift t c s k d h1 h2,
      lift_lift b (c + 1) (s + 1) k d (by omega) (by omega)]
  | .letE n t v b nd, c, s, k, d, h1, h2 => by
    simp only [Expr.liftLooseBVars', lift_lift t c s k d h1 h2, lift_lift v c s k d h1 h2,
      lift_lift b (c + 1) (s + 1) k d (by omega) (by omega)]
  | .mdata m e, c, s, k, d, h1, h2 => by
    simp only [Expr.liftLooseBVars', lift_lift e c s k d h1 h2]
  | .proj S i e, c, s, k, d, h1, h2 => by
    simp only [Expr.liftLooseBVars', lift_lift e c s k d h1 h2]
  | .const .., _, _, _, _, _, _ | .sort _, _, _, _, _, _, _ | .fvar _, _, _, _, _, _, _
  | .mvar _, _, _, _, _, _, _ | .lit _, _, _, _, _, _, _ => rfl

/-- Substitution commutes with lifting. -/
theorem substF_lift (θ : List (FVarId × Expr)) (d : Nat) : ∀ (a : Expr) (c k : Nat), c ≤ k →
    substF θ (k + d) (a.liftLooseBVars' c d) = (substF θ k a).liftLooseBVars' c d
  | .bvar i, c, k, _ => by simp only [Expr.liftLooseBVars', substF]
  | .fvar q, c, k, h => by
    simp only [Expr.liftLooseBVars', substF]
    cases hq : sfind θ q with
    | none => rfl
    | some aq =>
      simp only
      rw [lift_lift aq 0 c k d (Nat.zero_le _) (by omega)]
  | .app f x, c, k, h => by
    simp only [Expr.liftLooseBVars', substF, substF_lift θ d f c k h, substF_lift θ d x c k h]
  | .lam n t b bi, c, k, h => by
    simp only [Expr.liftLooseBVars', substF, substF_lift θ d t c k h]
    rw [show k + d + 1 = (k + 1) + d by omega, substF_lift θ d b (c + 1) (k + 1) (by omega)]
  | .forallE n t b bi, c, k, h => by
    simp only [Expr.liftLooseBVars', substF, substF_lift θ d t c k h]
    rw [show k + d + 1 = (k + 1) + d by omega, substF_lift θ d b (c + 1) (k + 1) (by omega)]
  | .letE n t v b nd, c, k, h => by
    simp only [Expr.liftLooseBVars', substF, substF_lift θ d t c k h, substF_lift θ d v c k h]
    rw [show k + d + 1 = (k + 1) + d by omega, substF_lift θ d b (c + 1) (k + 1) (by omega)]
  | .mdata m e, c, k, h => by
    simp only [Expr.liftLooseBVars', substF, substF_lift θ d e c k h]
  | .proj S i e, c, k, h => by
    simp only [Expr.liftLooseBVars', substF, substF_lift θ d e c k h]
  | .const .., _, _, _ | .sort _, _, _, _ | .mvar _, _, _, _ | .lit _, _, _, _ => rfl

/-- Substitution commutes with instantiation. -/
theorem substF_inst (θ : List (FVarId × Expr)) (a : Expr) : ∀ (b : Expr) (d : Nat),
    substF θ d (b.instantiate1' a d) = (substF θ (d + 1) b).instantiate1' (substF θ 0 a) d
  | .bvar i, d => by
    simp only [Expr.instantiate1', substF]
    by_cases h : i < d
    · simp [h, substF]
    · by_cases h' : i = d
      · subst h'
        simp only [h, ite_false, ite_true]
        have := substF_lift θ i a 0 0 (Nat.le_refl 0)
        simpa using this
      · simp [h, h', substF]
  | .fvar q, d => by
    simp only [Expr.instantiate1', substF]
    cases hq : sfind θ q with
    | none => rfl
    | some aq =>
      simp only
      have := inst_lift_succ (substF θ 0 a) d aq 0
      simp only [Nat.zero_add] at this
      exact this.symm
  | .app f x, d => by
    simp only [Expr.instantiate1', substF, substF_inst θ a f d, substF_inst θ a x d]
  | .lam n t b bi, d => by
    simp only [Expr.instantiate1', substF, substF_inst θ a t d, substF_inst θ a b (d + 1)]
  | .forallE n t b bi, d => by
    simp only [Expr.instantiate1', substF, substF_inst θ a t d, substF_inst θ a b (d + 1)]
  | .letE n t v b nd, d => by
    simp only [Expr.instantiate1', substF, substF_inst θ a t d, substF_inst θ a v d,
      substF_inst θ a b (d + 1)]
  | .mdata m e, d => by simp only [Expr.instantiate1', substF, substF_inst θ a e d]
  | .proj S i e, d => by simp only [Expr.instantiate1', substF, substF_inst θ a e d]
  | .const .., _ | .sort _, _ | .mvar _, _ | .lit _, _ => rfl

/-- Substitution commutes with `betaN` on a telescope with enough λs. -/
theorem substF_betaN_gen (θ : List (FVarId × Expr)) : ∀ (M : Expr) (es : List Expr),
    es.length ≤ lamArity M →
    substF θ 0 (betaN M es) = betaN (substF θ 0 M) (es.map (substF θ 0))
  | M, [], _ => by simp only [List.map_nil, betaN_nil]
  | M, a :: as, h => by
    cases M with
    | lam n t b bi =>
      simp only [List.length_cons, lamArity] at h
      simp only [List.map_cons, betaN, substF]
      rw [substF_betaN_gen θ _ as (Nat.le_trans (by omega) (lamArity_inst a b 0))]
      congr 1
      exact substF_inst θ a b 0
    | _ => simp [lamArity] at h

/-- A term without free variables is unchanged by substitution. -/
theorem substF_closed {M : Expr} (h : ∀ q, fvOcc q M = false) (θ : List (FVarId × Expr))
    (k : Nat) : substF θ k M = M := by
  rw [substF_ext (θ' := []) M k (fun q hq => by rw [h q] at hq; cases hq), substF_nil]

/-! ## Arguments fixed at a call site -/

/-- The term of position `j` in `fx`, if any. -/
def fxAt : List (Nat × Expr) → Nat → Option Expr
  | [], _ => none
  | (k, a) :: fx, j => if k = j then some a else fxAt fx j

theorem fxAt_mem : ∀ {fx : List (Nat × Expr)} {j : Nat} {a : Expr}, fxAt fx j = some a → (j, a) ∈ fx
  | [], _, _, h => by simp [fxAt] at h
  | (k, b) :: fx, j, a, h => by
    unfold fxAt at h
    split at h
    · rename_i hk; cases h; subst hk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fxAt_mem h)

/-- The arguments of a callee's unfolding: its parameters as variables, except at the positions
of `fx`, where the closed terms of the call. -/
def mixArgs (ps : List FVarId) (fx : List (Nat × Expr)) : List Expr :=
  (List.range ps.length).zipWith (fun j p => (fxAt fx j).getD (.fvar p)) ps

theorem mixArgs_length (ps : List FVarId) (fx : List (Nat × Expr)) :
    (mixArgs ps fx).length = ps.length := by
  simp [mixArgs]

theorem mixArgs_getElem? (ps : List FVarId) (fx : List (Nat × Expr)) (j : Nat) :
    (mixArgs ps fx)[j]? = ps[j]?.map (fun p => (fxAt fx j).getD (.fvar p)) := by
  unfold mixArgs
  rw [List.getElem?_zipWith]
  by_cases hj : j < ps.length
  · simp [hj, List.getElem?_range]
  · simp [List.getElem?_eq_none (by omega : ps.length ≤ j)]

/-- **Substituted, the mixed arguments are the values**: the parameters are mapped to the values,
and the values at the fixed positions are the closed terms. -/
theorem mixArgs_subst {θ : List (FVarId × Expr)} {ps : List FVarId} {vs : List Expr}
    {fx : List (Nat × Expr)} (hl : ps.length = vs.length)
    (hθp : ∀ (j : Nat) q f, ps[j]? = some q → vs[j]? = some f → sfind θ q = some f)
    (hfx : ∀ jt ∈ fx, vs[jt.1]? = some jt.2 ∧ ∀ q, fvOcc q jt.2 = false) :
    (mixArgs ps fx).map (substF θ 0) = vs := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, mixArgs_getElem?]
  cases hp : ps[j]? with
  | none =>
    have : vs.length ≤ j := by rw [← hl]; exact List.getElem?_eq_none_iff.mp hp
    rw [List.getElem?_eq_none this]; rfl
  | some q =>
    have hjl : j < vs.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp hp).1
    simp only [Option.map_some]
    cases hf : fxAt fx j with
    | some a =>
      obtain ⟨hv, hcl⟩ := hfx (j, a) (fxAt_mem hf)
      simp only [Option.getD_some]
      rw [substF_closed hcl]
      exact hv.symm
    | none =>
      simp only [Option.getD_none]
      rw [substF_fvar_some (hθp j q vs[j] hp (List.getElem?_eq_getElem hjl))]
      first
      | exact (List.getElem?_eq_getElem hjl).symm
      | (rw [liftLooseBVars'_zero]; exact (List.getElem?_eq_getElem hjl).symm)

end LcnfProof.Keq
