import EraseProof.FirstOrder
import LeanToLambdaBox.Nested.Clone
import LeanToLambdaBox.Nested.SigmaInst
import LeanToLambdaBox.Nested.ToLean

/-!
# The pass σ on Lean terms

The nested-to-mutual pass works on Metalean's export syntax `X`. The source
evaluation works on `Lean.Expr`. `sigmaE S e` is σ through the conversions: `ofExpr`
(which drops binder names, binder information and metadata) then `tsig S` then `toLeanExpr`
(binder names `x`, default binder information). On a term outside the image of `ofExpr` (a free
variable or metavariable) it is the identity.

The conversions commute with lifting and with the substitution `instantiate1'` of the source
evaluation (`ofExpr_lift`, `ofExpr_inst`, `toLeanExpr_lift`, `toLeanExpr_inst`). With
`sigma_beta` this gives the commutation of σ with the β-substitution of the source evaluation
(`sigmaE_inst`).
-/

open Lean
open LeanToLambdaBox.Nested

namespace EraseProof.Nest

/-- σ on Lean terms; the identity when there is no nested block. -/
def sigmaE (S : Spec) (e : Expr) : Expr :=
  if S.blocks.isEmpty then e
  else match ofExpr e with
    | .ok x => toLeanExpr (tsig S x)
    | .error _ => e

theorem sigmaE_noBlocks {S : Spec} (hS : S.blocks = []) (e : Expr) : sigmaE S e = e := by
  simp [sigmaE, hS]

theorem sigmaE_of_ok {S : Spec} (hS : S.blocks ≠ []) {e : Expr} {x : X} (h : ofExpr e = .ok x) :
    sigmaE S e = toLeanExpr (tsig S x) := by
  have : S.blocks.isEmpty = false := by cases hb : S.blocks <;> simp_all
  simp only [sigmaE, this, h, Bool.false_eq_true, ite_false]

/-! ## Conversions and lifting -/

theorem ofExpr_lift : ∀ (e : Expr) (x : X) (s d : Nat), ofExpr e = .ok x →
    ofExpr (e.liftLooseBVars' s d) = .ok (liftB s d x)
  | .bvar i, x, s, d, h => by
    simp only [ofExpr, pure, Except.pure] at h
    cases h
    simp only [Expr.liftLooseBVars', ofExpr, liftB, pure, Except.pure]
    by_cases hi : s ≤ i
    · simp [hi, Nat.not_lt.mpr hi]
    · simp [hi, Nat.lt_of_not_le hi]
  | .sort l, x, s, d, h => by
    simp only [Expr.liftLooseBVars']
    revert h; simp only [ofExpr]
    cases hl : ofLevel l <;> simp [Functor.map, Except.map] <;> (intro h; subst h; rfl)
  | .const n us, x, s, d, h => by
    simp only [Expr.liftLooseBVars']
    revert h; simp only [ofExpr]
    cases hl : us.mapM ofLevel <;> simp [Functor.map, Except.map] <;> (intro h; subst h; rfl)
  | .app f a, x, s, d, h => by
    simp only [ofExpr, bind, Except.bind, pure, Except.pure] at h
    cases hf : ofExpr f <;> rw [hf] at h <;> simp only [reduceCtorEq] at h
    cases ha : ofExpr a <;> rw [ha] at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
    subst h
    simp only [Expr.liftLooseBVars', ofExpr, ofExpr_lift f _ s d hf, ofExpr_lift a _ s d ha,
      bind, Except.bind, pure, Except.pure, liftB]
  | .lam n t b bi, x, s, d, h => by
    simp only [ofExpr, bind, Except.bind, pure, Except.pure] at h
    cases ht : ofExpr t <;> rw [ht] at h <;> simp only [reduceCtorEq] at h
    cases hb : ofExpr b <;> rw [hb] at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
    subst h
    simp only [Expr.liftLooseBVars', ofExpr, ofExpr_lift t _ s d ht, ofExpr_lift b _ (s+1) d hb,
      bind, Except.bind, pure, Except.pure, liftB]
  | .forallE n t b bi, x, s, d, h => by
    simp only [ofExpr, bind, Except.bind, pure, Except.pure] at h
    cases ht : ofExpr t <;> rw [ht] at h <;> simp only [reduceCtorEq] at h
    cases hb : ofExpr b <;> rw [hb] at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
    subst h
    simp only [Expr.liftLooseBVars', ofExpr, ofExpr_lift t _ s d ht, ofExpr_lift b _ (s+1) d hb,
      bind, Except.bind, pure, Except.pure, liftB]
  | .letE n t v b nd, x, s, d, h => by
    simp only [ofExpr, bind, Except.bind, pure, Except.pure] at h
    cases ht : ofExpr t <;> rw [ht] at h <;> simp only [reduceCtorEq] at h
    cases hv : ofExpr v <;> rw [hv] at h <;> simp only [reduceCtorEq] at h
    cases hb : ofExpr b <;> rw [hb] at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
    subst h
    simp only [Expr.liftLooseBVars', ofExpr, ofExpr_lift t _ s d ht, ofExpr_lift v _ s d hv,
      ofExpr_lift b _ (s+1) d hb, bind, Except.bind, pure, Except.pure, liftB]
  | .lit (.natVal k), x, s, d, h => by
    simp only [ofExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | .lit (.strVal k), x, s, d, h => by
    simp only [ofExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | .mdata m e, x, s, d, h => by
    simp only [ofExpr] at h
    simp only [Expr.liftLooseBVars', ofExpr, ofExpr_lift e x s d h]
  | .proj S i e, x, s, d, h => by
    simp only [ofExpr] at h
    cases he : ofExpr e <;> rw [he] at h <;>
      simp only [Functor.map, Except.map, reduceCtorEq, Except.ok.injEq] at h
    subst h
    simp only [Expr.liftLooseBVars', ofExpr, ofExpr_lift e _ s d he, Functor.map, Except.map,
      liftB]
  | .fvar _, x, s, d, h => by simp [ofExpr, throw, throwThe, MonadExceptOf.throw] at h
  | .mvar _, x, s, d, h => by simp [ofExpr, throw, throwThe, MonadExceptOf.throw] at h

theorem toLeanExpr_lift : ∀ (x : X) (s d : Nat),
    toLeanExpr (liftB s d x) = (toLeanExpr x).liftLooseBVars' s d
  | .bvar i, s, d => by
    simp only [liftB, toLeanExpr, Expr.liftLooseBVars']
    by_cases hi : s ≤ i
    · simp [hi, Nat.not_lt.mpr hi, toLeanExpr]
    · simp [hi, Nat.lt_of_not_le hi, toLeanExpr]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, s, d => by
    simp only [liftB, toLeanExpr, Expr.liftLooseBVars', toLeanExpr_lift f, toLeanExpr_lift a]
  | .lam t b, s, d => by
    simp only [liftB, toLeanExpr, Expr.liftLooseBVars', toLeanExpr_lift t, toLeanExpr_lift b]
  | .forallE t b, s, d => by
    simp only [liftB, toLeanExpr, Expr.liftLooseBVars', toLeanExpr_lift t, toLeanExpr_lift b]
  | .letE t v b, s, d => by
    simp only [liftB, toLeanExpr, Expr.liftLooseBVars', toLeanExpr_lift t, toLeanExpr_lift v,
      toLeanExpr_lift b]
  | .proj _ _ e, s, d => by
    simp only [liftB, toLeanExpr, Expr.liftLooseBVars', toLeanExpr_lift e]
  | .natLit _, _, _ => rfl
  | .stringLit _, _, _ => rfl

/-! ## Conversions and substitution -/

theorem ofExpr_inst (a : Expr) (xa : X) (ha : ofExpr a = .ok xa) :
    ∀ (e : Expr) (x : X) (d : Nat), ofExpr e = .ok x →
      ofExpr (e.instantiate1' a d) = .ok (substTop 1 [xa] d x)
  | .bvar i, x, d, h => by
    simp only [ofExpr, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [Expr.instantiate1', substTop]
    by_cases h1 : i < d
    · simp [h1, ofExpr, pure, Except.pure]
    · by_cases h2 : i = d
      · subst h2
        simp only [h1, ite_false, ite_true, Nat.lt_add_one]
        rw [ofExpr_lift a xa 0 i ha]
        simp
      · have h3 : ¬ i < d + 1 := by omega
        simp [h1, h2, h3, ofExpr, pure, Except.pure]
  | .sort l, x, d, h => by
    simp only [Expr.instantiate1']
    revert h; simp only [ofExpr]
    cases hl : ofLevel l <;> simp [Functor.map, Except.map] <;> (intro h; subst h; rfl)
  | .const n us, x, d, h => by
    simp only [Expr.instantiate1']
    revert h; simp only [ofExpr]
    cases hl : us.mapM ofLevel <;> simp [Functor.map, Except.map] <;> (intro h; subst h; rfl)
  | .app f b, x, d, h => by
    simp only [ofExpr, bind, Except.bind, pure, Except.pure] at h
    cases hf : ofExpr f <;> rw [hf] at h <;> simp only [reduceCtorEq] at h
    cases hb : ofExpr b <;> rw [hb] at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
    subst h
    simp only [Expr.instantiate1', ofExpr, ofExpr_inst a xa ha f _ d hf,
      ofExpr_inst a xa ha b _ d hb, bind, Except.bind, pure, Except.pure, substTop]
  | .lam n t b bi, x, d, h => by
    simp only [ofExpr, bind, Except.bind, pure, Except.pure] at h
    cases ht : ofExpr t <;> rw [ht] at h <;> simp only [reduceCtorEq] at h
    cases hb : ofExpr b <;> rw [hb] at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
    subst h
    simp only [Expr.instantiate1', ofExpr, ofExpr_inst a xa ha t _ d ht,
      ofExpr_inst a xa ha b _ (d+1) hb, bind, Except.bind, pure, Except.pure, substTop]
  | .forallE n t b bi, x, d, h => by
    simp only [ofExpr, bind, Except.bind, pure, Except.pure] at h
    cases ht : ofExpr t <;> rw [ht] at h <;> simp only [reduceCtorEq] at h
    cases hb : ofExpr b <;> rw [hb] at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
    subst h
    simp only [Expr.instantiate1', ofExpr, ofExpr_inst a xa ha t _ d ht,
      ofExpr_inst a xa ha b _ (d+1) hb, bind, Except.bind, pure, Except.pure, substTop]
  | .letE n t v b nd, x, d, h => by
    simp only [ofExpr, bind, Except.bind, pure, Except.pure] at h
    cases ht : ofExpr t <;> rw [ht] at h <;> simp only [reduceCtorEq] at h
    cases hv : ofExpr v <;> rw [hv] at h <;> simp only [reduceCtorEq] at h
    cases hb : ofExpr b <;> rw [hb] at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
    subst h
    simp only [Expr.instantiate1', ofExpr, ofExpr_inst a xa ha t _ d ht,
      ofExpr_inst a xa ha v _ d hv, ofExpr_inst a xa ha b _ (d+1) hb, bind, Except.bind, pure,
      Except.pure, substTop]
  | .lit (.natVal k), x, d, h => by
    simp only [ofExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | .lit (.strVal k), x, d, h => by
    simp only [ofExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | .mdata m e, x, d, h => by
    simp only [ofExpr] at h
    simp only [Expr.instantiate1', ofExpr, ofExpr_inst a xa ha e x d h]
  | .proj S i e, x, d, h => by
    simp only [ofExpr] at h
    cases he : ofExpr e <;> rw [he] at h <;>
      simp only [Functor.map, Except.map, reduceCtorEq, Except.ok.injEq] at h
    subst h
    simp only [Expr.instantiate1', ofExpr, ofExpr_inst a xa ha e _ d he, Functor.map, Except.map,
      substTop]
  | .fvar _, x, d, h => by simp [ofExpr, throw, throwThe, MonadExceptOf.throw] at h
  | .mvar _, x, d, h => by simp [ofExpr, throw, throwThe, MonadExceptOf.throw] at h

theorem toLeanExpr_inst (xa : X) : ∀ (x : X) (d : Nat),
    toLeanExpr (substTop 1 [xa] d x) = (toLeanExpr x).instantiate1' (toLeanExpr xa) d
  | .bvar i, d => by
    simp only [substTop, toLeanExpr, Expr.instantiate1']
    by_cases h1 : i < d
    · simp [h1, toLeanExpr]
    · by_cases h2 : i = d
      · subst h2
        simp [toLeanExpr_lift]
      · have h3 : ¬ i < d + 1 := by omega
        simp [h1, h2, h3, toLeanExpr]
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, d => by
    simp only [substTop, toLeanExpr, Expr.instantiate1', toLeanExpr_inst xa f, toLeanExpr_inst xa a]
  | .lam t b, d => by
    simp only [substTop, toLeanExpr, Expr.instantiate1', toLeanExpr_inst xa t, toLeanExpr_inst xa b]
  | .forallE t b, d => by
    simp only [substTop, toLeanExpr, Expr.instantiate1', toLeanExpr_inst xa t, toLeanExpr_inst xa b]
  | .letE t v b, d => by
    simp only [substTop, toLeanExpr, Expr.instantiate1', toLeanExpr_inst xa t,
      toLeanExpr_inst xa v, toLeanExpr_inst xa b]
  | .proj _ _ e, d => by
    simp only [substTop, toLeanExpr, Expr.instantiate1', toLeanExpr_inst xa e]
  | .natLit _, _ => rfl
  | .stringLit _, _ => rfl

/-! ## σ and β-substitution -/

/-- σ commutes with the substitution of the source rules `beta` and `zeta` when the substituted value and its
translation are closed and the bound variable is `Rigid` in the body (`sigma_beta`). -/
theorem sigmaE_inst {S : Spec} {a b : Expr} {xa xb : X} (ha : ofExpr a = .ok xa)
    (hb : ofExpr b = .ok xb) (hca : Closed xa) (hcσ : Closed (tsig S xa)) (hr : Rigid S 0 xb) :
    sigmaE S (b.instantiate1' a) = (sigmaE S b).instantiate1' (sigmaE S a) := by
  by_cases hS : S.blocks = []
  · simp only [sigmaE_noBlocks hS]
  rw [sigmaE_of_ok hS (ofExpr_inst a xa ha b xb 0 hb), sigmaE_of_ok hS hb, sigmaE_of_ok hS ha]
  rw [sigma_beta S xa xb hca hcσ hr, toLeanExpr_inst]

end EraseProof.Nest
