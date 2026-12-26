import EraseProof.Test.LBEval

set_option autoImplicit false

/-!
# Type-valued variables boxed at a redex whose argument is `□`

The shipped erasure erases a variable whose type is a sort to `□`; `erS` keeps it (`bvar k`).
Where the binder of that variable is a λ applied to an argument that evaluates to `□` (the
erasure `erS` of a sort, an inductive type or a Π is `□`), the two bodies agree after the β-step:
`csubst □ 0 b = csubst □ 0 b'`, a syntactic condition the kernel decides.

* `ev_beta_box`: under that condition and `a ⇓ □`, `(λ b) a` and `(λ b') a` have the same values.
* `ev_app_congL`, `ev_app_congR`: an application with its function (argument) replaced by a term
  with at least the same values has at least the same values. Every rule for `.app` reads the
  function and the argument only through their values.

These lemmas relate the two programs at the type variable of `EmitTyArg` without running either.
They are not a compositional lemma for every position of a type-valued subterm:
a type binder that is not applied in place (passed as a value) is outside them.
-/

namespace NaturalModel.Struct3.TyBox

open EraseProof

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- A spine whose result is a λ is the λ itself. -/
theorem mkApps_eq_lambda {na : BinderName} {b : LBTerm} :
    ∀ {args : List LBTerm} {h : LBTerm}, mkApps h args = .lambda na b → h = .lambda na b
  | [], _, e => e
  | _ :: _, _, e => by
      have := mkApps_eq_lambda (args := _) (h := .app _ _) e
      cases this

/-- A λ evaluates to itself only. -/
theorem eval_lambda_inv {na : BinderName} {b w : LBTerm}
    (h : LBEval fl lenv (.lambda na b) w) : w = .lambda na b := by
  cases h with
  | atom => rfl

/-! ## Evaluation contexts -/

/-- **The function of an application, replaced** by a term with at least its values. -/
theorem ev_app_congL {f f' a v : LBTerm} (hf : ∀ w, LBEval fl lenv f w → LBEval fl lenv f' w)
    (h : LBEval fl lenv (.app f a) v) : LBEval fl lenv (.app f' a) v := by
  cases h with
  | box h1 h2 => exact .box (hf _ h1) h2
  | beta h1 h2 h3 => exact .beta (hf _ h1) h2 h3
  | fix e h1 h2 h3 h4 => exact .fix e (hf _ h1) h2 h3 h4
  | fixValue e h1 h2 h3 h4 => exact .fixValue e (hf _ h1) h2 h3 h4
  | fix' e h1 h2 h3 h4 => exact .fix' e (hf _ h1) h2 h3 h4
  | construct e h0 h1 h2 h3 => exact .construct e h0 (hf _ h1) h2 h3
  | appCong h1 h2 h3 => exact .appCong (hf _ h1) h2 h3
  | atom e => simp [lbAtom] at e

/-- **The argument of an application, replaced** by a term with at least its values. -/
theorem ev_app_congR {f a a' v : LBTerm} (ha : ∀ w, LBEval fl lenv a w → LBEval fl lenv a' w)
    (h : LBEval fl lenv (.app f a) v) : LBEval fl lenv (.app f a') v := by
  cases h with
  | box h1 h2 => exact .box h1 (ha _ h2)
  | beta h1 h2 h3 => exact .beta h1 (ha _ h2) h3
  | fix e h1 h2 h3 h4 => exact .fix e h1 (ha _ h2) h3 h4
  | fixValue e h1 h2 h3 h4 => exact .fixValue e h1 (ha _ h2) h3 h4
  | fix' e h1 h2 h3 h4 => exact .fix' e h1 h2 (ha _ h3) h4
  | construct e h0 h1 h2 h3 => exact .construct e h0 h1 h2 (ha _ h3)
  | appCong h1 h2 h3 => exact .appCong h1 h2 (ha _ h3)
  | atom e => simp [lbAtom] at e

/-! ## The redex -/

/-- The run of a redex `(λ b) a` is the run of `csubst a' 0 b`, `a'` the value of `a`. -/
theorem ev_beta_inv {na : BinderName} {b a a' v : LBTerm} (ha : LBEval fl lenv a a')
    (h : LBEval fl lenv (.app (.lambda na b) a) v) : LBEval fl lenv (csubst a' 0 b) v := by
  cases h with
  | box h1 _ => cases eval_lambda_inv h1
  | beta h1 h2 h3 =>
      cases eval_lambda_inv h1
      rw [Test.LBEval.deterministic ha h2]
      exact h3
  | fix _ h1 => cases mkApps_eq_lambda (eval_lambda_inv h1)
  | fixValue _ h1 => cases mkApps_eq_lambda (eval_lambda_inv h1)
  | fix' _ h1 => cases eval_lambda_inv h1
  | construct _ _ h1 => cases mkApps_eq_lambda (eval_lambda_inv h1)
  | appCong h1 h2 =>
      cases eval_lambda_inv h1
      simp [isLambdaT] at h2
  | atom e => simp [lbAtom] at e

/-- **A type variable boxed at its binder.** If the argument evaluates to `□` and the two bodies
agree after substituting `□` for the bound variable, the redexes have the same values. -/
theorem ev_beta_box {na na' : BinderName} {b b' a v : LBTerm} (ha : LBEval fl lenv a .box)
    (hb : csubst .box 0 b = csubst .box 0 b') (h : LBEval fl lenv (.app (.lambda na b) a) v) :
    LBEval fl lenv (.app (.lambda na' b') a) v :=
  .beta (.atom rfl) ha (hb ▸ ev_beta_inv ha h)

end NaturalModel.Struct3.TyBox
