import LcnfProof.Keq.SimConv

/-!
# Evaluation of applications to values, forwards

The converse of `srcEval_betaN` and `srcEval_app_delta` on values: a λ-telescope (or a
definition whose unfolding is one) applied to arguments that evaluate to themselves evaluates to
whatever its β-reduct evaluates to. These lemmas build `SrcEval` derivations of concrete programs
(the non-vacuity witnesses of `Front/Lcnf/`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem getAppFn_mkAppN_lam {n : Name} {A b : Expr} {bi : BinderInfo} (fs : List Expr) :
    (mkAppN (.lam n A b bi) fs.toArray).getAppFn = .lam n A b bi := by
  rw [mkAppN_eq_foldl, getAppFn_foldl_app]
  rfl

/-- **β forwards.** A λ-telescope applied to values evaluates as its β-reduct. -/
theorem srcEval_mkAppN_lam {n : Name} {A b : Expr} {bi : BinderInfo} :
    ∀ (fs : List Expr), fs.length ≤ lamArity (.lam n A b bi) → (∀ f ∈ fs, SrcEval σ C f f) →
      ∀ v, SrcEval σ C (betaN (.lam n A b bi) fs) v →
        SrcEval σ C (mkAppN (.lam n A b bi) fs.toArray) v := by
  intro fs
  induction fs using List.reverseRecOn with
  | nil => intro _ _ v h; rw [betaN_nil] at h; exact h
  | append_singleton fs f ih =>
    intro hl hfs v h
    simp only [List.length_append, List.length_singleton] at hl
    obtain ⟨n', A', b', bi', hb, hb'⟩ := betaN_snoc fs (.lam n A b bi) f (by omega)
    rw [hb'] at h
    rw [mkAppN_snoc]
    refine SrcEval.beta (n := n') (A := A') (b := b') (bi := bi') ?_ ?_ (hfs f (by simp)) h
    · rintro ⟨c, us, ar, hfn, -, -⟩
      have hfn' : (mkAppN (.lam n A b bi) fs.toArray).getAppFn = .const c us := hfn
      rw [getAppFn_mkAppN_lam] at hfn'
      cases hfn'
    · exact ih (by omega) (fun g hg => hfs g (by simp [hg])) _ (by rw [hb]; exact .atom trivial)

/-- **δ and β forwards.** A definition without a special arity, whose unfolding has enough λs,
applied to values evaluates as the β-reduct of its unfolding. -/
theorem srcEval_mkAppN_delta {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    (hu : σ.unfold? g = some (ci, eg)) (hsa : specialArity σ g = none) :
    ∀ (fs : List Expr), fs.length ≤ lamArity (Pure.instLevels ci.levelParams us eg) →
      (∀ f ∈ fs, SrcEval σ C f f) →
      ∀ v, SrcEval σ C (betaN (Pure.instLevels ci.levelParams us eg) fs) v →
        SrcEval σ C (mkAppN (.const g us) fs.toArray) v := by
  intro fs
  induction fs using List.reverseRecOn with
  | nil => intro _ _ v h; rw [betaN_nil] at h; exact .delta hu h
  | append_singleton fs f ih =>
    intro hl hfs v h
    simp only [List.length_append, List.length_singleton] at hl
    obtain ⟨n', A', b', bi', hb, hb'⟩ := betaN_snoc fs (Pure.instLevels ci.levelParams us eg) f
      (by omega)
    rw [hb'] at h
    rw [mkAppN_snoc]
    refine SrcEval.beta (n := n') (A := A') (b := b') (bi := bi') ?_ ?_ (hfs f (by simp)) h
    · rintro ⟨c, us', ar, hfn, hsa', -⟩
      have hfn' : (mkAppN (.const g us) fs.toArray).getAppFn = .const c us' := hfn
      rw [SrcDefeq.getAppFn_mkAppN_const] at hfn'
      cases hfn'
      rw [hsa] at hsa'
      cases hsa'
    · exact ih (by omega) (fun g hg => hfs g (by simp [hg])) _ (by rw [hb]; exact .atom trivial)

end LcnfProof.Keq
