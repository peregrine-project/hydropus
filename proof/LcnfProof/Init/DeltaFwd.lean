import LcnfProof.Init.DeltaInv
import LcnfProof.Keq.NoVal

/-!
# δ at arguments that are not values, the derivation

The converse of `srcEval_unfold_spine_inv` (`Init/DeltaInv.lean`): a definition with δ applied to
at most as many arguments as its unfolding has leading λs evaluates to every value of the unfolding
β-reduced at values of the arguments. By induction on the arguments from the right: the spine
without its last argument evaluates to a λ (`betaN_lam`, an atom), and `beta` applies, since the
head has no arity (`specialArity_of_unfold`) and the spine is no `ShortSpine`.
-/

open Lean EraseProof Erasure

namespace LcnfProof.Init.DeltaFwd

open LcnfProof LcnfProof.Keq LcnfProof.Init.DeltaInv

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- **δ at values of the arguments.** -/
theorem srcEval_unfold_spine {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    (hu : σ.unfold? g = some (ci, eg)) :
    ∀ (as vs : List Expr) (v : Expr), as.length ≤ lamArity (Pure.instLevels ci.levelParams us eg) →
      as.length = vs.length →
      (∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ C a w) →
      SrcEval σ C (betaN (Pure.instLevels ci.levelParams us eg) vs) v →
      SrcEval σ C (mkAppN (.const g us) as.toArray) v := by
  have hsa := specialArity_of_unfold hu
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro vs v _ hl _ h
    cases vs with
    | nil => rw [betaN_nil'] at h; exact .delta hu h
    | cons => simp at hl
  | append_singleton as a ih =>
    intro vs v hlen hl hargs h
    obtain ⟨ws, w, rfl⟩ : ∃ ws w, vs = ws ++ [w] := by
      cases vs using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton ws w _ => exact ⟨ws, w, rfl⟩
    simp only [List.length_append, List.length_singleton] at hlen hl
    have hlw : as.length = ws.length := by omega
    obtain ⟨n, A, b, bi, hbe⟩ := betaN_lam ws (Pure.instLevels ci.levelParams us eg) (by omega)
    rw [betaN_append ws _ _ (by omega), hbe] at h
    simp only [betaN, betaN_nil'] at h
    have hargs' : ∀ (i : Nat) x y, as[i]? = some x → ws[i]? = some y → SrcEval σ C x y := by
      intro i x y h1 h2
      have hi := (List.getElem?_eq_some_iff.mp h1).1
      exact hargs i x y (by rw [List.getElem?_append_left hi]; exact h1)
        (by rw [List.getElem?_append_left (by omega)]; exact h2)
    have hw : SrcEval σ C a w := by
      apply hargs as.length a w
      · rw [List.getElem?_append_right (le_refl _)]; simp
      · rw [List.getElem?_append_right (by omega), hlw]; simp
    have hf : SrcEval σ C (mkAppN (.const g us) as.toArray) (.lam n A b bi) :=
      ih ws _ (by omega) hlw hargs' (by rw [hbe]; exact .atom trivial)
    have hE0 : mkAppN (.const g us) (as ++ [a]).toArray = .app (mkAppN (.const g us) as.toArray) a := by
      rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]; rfl
    rw [hE0]
    refine .beta ?_ hf hw h
    rintro ⟨c, us', ar, hfn, har, -⟩
    rw [← hE0, SrcDefeq.getAppFn_mkAppN_const] at hfn
    cases hfn
    rw [hsa] at har; cases har

/-- **δ with more arguments than λs, the derivation**: the converse of `srcEval_unfold_over_inv`. -/
theorem srcEval_unfold_over {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    (hu : σ.unfold? g = some (ci, eg)) {as vs : List Expr} {f' b b' v : Expr}
    (hlen : as.length ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    (hl : as.length = vs.length)
    (hargs : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ C a w)
    (hf : SrcEval σ C (betaN (Pure.instLevels ci.levelParams us eg) vs) f') (hb : SrcEval σ C b b')
    (hv : (∃ n A body bi, f' = .lam n A body bi ∧ SrcEval σ C (body.instantiate1' b') v) ∨
      (¬ BlocksCong σ f' ∧ v = .app f' b')) :
    SrcEval σ C (.app (mkAppN (.const g us) as.toArray) b) v := by
  have hG := srcEval_unfold_spine hu as vs f' hlen hl hargs hf
  have hs : ¬ ShortSpine σ (.app (mkAppN (.const g us) as.toArray) b) := by
    rintro ⟨c, us', ar, hfn, har, -⟩
    have h0 : (Expr.app (mkAppN (.const g us) as.toArray) b).getAppFn = .const g us := by
      show (mkAppN (.const g us) as.toArray).getAppFn = _
      exact SrcDefeq.getAppFn_mkAppN_const g us as
    rw [h0] at hfn
    cases hfn
    rw [specialArity_of_unfold hu] at har; cases har
  rcases hv with ⟨n, A, body, bi, rfl, hbody⟩ | ⟨hblk, rfl⟩
  · exact .beta hs hG hb hbody
  · exact .appCong hs hG hblk hb

end LcnfProof.Init.DeltaFwd
