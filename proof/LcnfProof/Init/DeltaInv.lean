import LcnfProof.Keq.Subst
import LcnfProof.Keq.SimData

/-!
# δ at arguments that are not values

`conv_delta` (`Keq/SimConv.lean`) rewrites a definition applied to fixed arguments (variables, λs,
atoms, constructor spines of such) to its unfolding β-reduced at them. At other arguments (`a + 1`,
a call) the source semantics evaluates the arguments first: `srcEval_unfold_spine_inv` states that
every value of a definition with δ applied to at most as many arguments as its unfolding has
leading λs is a value of the unfolding β-reduced at values of the arguments. Every rule of
`SrcEval` other than `beta` is excluded at the application nodes of such a spine (as in
`srcEval_app_unfold_args`), and `appCong` because the function's value is a λ.
-/

open Lean EraseProof Erasure

namespace LcnfProof.Init.DeltaInv

open LcnfProof LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem betaN_nil' (e : Expr) : betaN e [] = e := by
  cases e <;> rfl

/-- β on fewer arguments than leading λs is a λ. -/
theorem betaN_lam (vs : List Expr) : ∀ (e : Expr), vs.length < lamArity e →
    ∃ n A b bi, betaN e vs = .lam n A b bi := by
  induction vs with
  | nil =>
    intro e h
    cases e <;> simp [lamArity] at h
    exact ⟨_, _, _, _, rfl⟩
  | cons v vs ih =>
    intro e h
    cases e <;> simp [lamArity] at h
    rename_i n A b bi
    simp only [betaN]
    apply ih
    have := lamArity_inst v b 0
    omega

/-- β on a concatenation, within the leading λs. -/
theorem betaN_append (xs : List Expr) : ∀ (ys : List Expr) (e : Expr), xs.length ≤ lamArity e →
    betaN e (xs ++ ys) = betaN (betaN e xs) ys := by
  induction xs with
  | nil => intro ys e _; rw [List.nil_append, betaN_nil']
  | cons x xs ih =>
    intro ys e h
    cases e <;> simp [lamArity] at h
    rename_i n A b bi
    simp only [List.cons_append, betaN]
    apply ih
    have := lamArity_inst x b 0
    omega

/-- The step of the induction of `srcEval_unfold_spine_inv`: one more argument, by `beta`. -/
theorem spine_step {E : Expr} {as vs : List Expr} {a a' v : Expr} {n : Name} {A b : Expr}
    {bi : BinderInfo} (hlen : vs.length < lamArity E) (hl : as.length = vs.length)
    (hargs : ∀ (i : Nat) x w, as[i]? = some x → vs[i]? = some w → SrcEval σ C x w)
    (hbe : betaN E vs = .lam n A b bi) (ha : SrcEval σ C a a')
    (hbody : SrcEval σ C (b.instantiate1' a') v) :
    ∃ vs' : List Expr, (as ++ [a]).length = vs'.length ∧
      (∀ (i : Nat) x w, (as ++ [a])[i]? = some x → vs'[i]? = some w → SrcEval σ C x w) ∧
      SrcEval σ C (betaN E vs') v := by
  refine ⟨vs ++ [a'], by simp [hl], ?_, ?_⟩
  · intro i x w h1 h2
    by_cases hi : i < as.length
    · rw [List.getElem?_append_left hi] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      exact hargs i x w h1 h2
    · have hi' : i = as.length := by
        have := (List.getElem?_eq_some_iff.mp h1).1; simp at this; omega
      subst hi'
      rw [List.getElem?_append_right (le_refl _)] at h1
      rw [List.getElem?_append_right (by omega)] at h2
      simp at h1
      rw [hl] at h2; simp at h2
      subst h1; subst h2; exact ha
  · rw [betaN_append vs _ _ (by omega), hbe]
    simpa [betaN, betaN_nil'] using hbody

/-- **δ at arguments that are not values.** -/
theorem srcEval_unfold_spine_inv {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    (hu : σ.unfold? g = some (ci, eg)) :
    ∀ (as : List Expr) (v : Expr), as.length ≤ lamArity (Pure.instLevels ci.levelParams us eg) →
      SrcEval σ C (mkAppN (.const g us) as.toArray) v →
      ∃ vs : List Expr, as.length = vs.length ∧
        (∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ C a w) ∧
        SrcEval σ C (betaN (Pure.instLevels ci.levelParams us eg) vs) v := by
  obtain ⟨dv, hf, rfl, rfl, hcs, hrp⟩ := unfold?_spec hu
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro v _ h
    refine ⟨[], rfl, fun i a w h1 _ => by simp at h1, ?_⟩
    rw [betaN_nil']
    exact srcEval_delta_inv hu h
  | append_singleton as a ih =>
    intro v hlen h
    have hlen' : as.length < lamArity (Pure.instLevels (ConstantInfo.defnInfo dv).levelParams us dv.value) := by
      simp at hlen; omega
    have hE0 : mkAppN (.const g us) (as ++ [a]).toArray = .app (mkAppN (.const g us) as.toArray) a := by
      rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]; rfl
    rw [hE0] at h
    generalize hE : Expr.app (mkAppN (.const g us) as.toArray) a = E at h
    have hE' : mkAppN (.const g us) (as ++ [a]).toArray = E := hE0.trans hE
    -- the function's values are λs, by the hypothesis of induction
    have hfun : ∀ f', SrcEval σ C (mkAppN (.const g us) as.toArray) f' →
        ∃ vs, as.length = vs.length ∧
          (∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ C a w) ∧
          betaN (Pure.instLevels (ConstantInfo.defnInfo dv).levelParams us dv.value) vs = f' := by
      intro f' hf'
      obtain ⟨vs, hl, hargs, hb⟩ := ih f' (Nat.le_of_lt hlen') hf'
      obtain ⟨n, A, b, bi, hbe⟩ := betaN_lam vs (Pure.instLevels (ConstantInfo.defnInfo dv).levelParams us dv.value) (by omega)
      rw [hbe] at hb
      exact ⟨vs, hl, hargs, hbe.trans (srcEval_lam_inv hb).symm⟩
    cases h with
    | beta _ hG ha hbody =>
      cases hE
      obtain ⟨vs, hl, hargs, hbe⟩ := hfun _ hG
      exact spine_step (by omega) hl hargs hbe ha hbody
    | appCong _ hG hblk _ =>
      cases hE
      obtain ⟨vs, hlv, -, hbe⟩ := hfun _ hG
      obtain ⟨n, A, b, bi, hl⟩ := betaN_lam vs
        (Pure.instLevels (ConstantInfo.defnInfo dv).levelParams us dv.value) (by omega)
      exact absurd (by rw [← hbe, hl]; simp [BlocksCong]) hblk
    | atom ha => subst hE; exact ha.elim
    | deltaRec hf' _ _ _ _ hpre =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'; rw [hrp] at hpre; cases hpre
    | eta he =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      simp [EvalEnv.etaSpine?, hf, specialArity, hcs] at he
    | ctor hf' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | casesIota hcs' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hcs] at hcs'; cases hcs'
    | casesLitZero hcs' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hcs] at hcs'; cases hcs'
    | casesLitSucc hcs' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hcs] at hcs'; cases hcs'
    | casesProof hcs' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hcs] at hcs'; cases hcs'
    | quotMk hf' =>
      obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | quotLift hf' =>
      obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | recIota hf' =>
      obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | recIotaMut hf' =>
      obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | recIotaNested hf' =>
      obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | _ => cases hE

/-- **An application node of a spine of a definition with δ**, at any number of arguments: only
`beta` and `appCong` conclude on it (the other rules need a constructor, a recognised `casesOn`, a
recursor, a quotient, an arity or a pre-definition). With `srcEval_unfold_spine_inv` for the
arguments within the leading λs, this reads a spine with more arguments than the unfolding has
λs (`HAdd.hAdd α β γ inst a b`, `Add.add α inst a b`). -/
theorem srcEval_app_unfold_inv {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    (hu : σ.unfold? g = some (ci, eg)) {as : List Expr} {b v : Expr}
    (h : SrcEval σ C (.app (mkAppN (.const g us) as.toArray) b) v) :
    (∃ n A body bi b', SrcEval σ C (mkAppN (.const g us) as.toArray) (.lam n A body bi) ∧
        SrcEval σ C b b' ∧ SrcEval σ C (body.instantiate1' b') v) ∨
      (∃ f' b', SrcEval σ C (mkAppN (.const g us) as.toArray) f' ∧ ¬ BlocksCong σ f' ∧
        SrcEval σ C b b' ∧ v = .app f' b') := by
  obtain ⟨dv, hf, rfl, rfl, hcs, hrp⟩ := unfold?_spec hu
  have hE0 : mkAppN (.const g us) (as ++ [b]).toArray = .app (mkAppN (.const g us) as.toArray) b := by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]; rfl
  generalize hE : Expr.app (mkAppN (.const g us) as.toArray) b = E at h
  have hE' : mkAppN (.const g us) (as ++ [b]).toArray = E := hE0.trans hE
  cases h with
  | beta _ hG ha hbody => cases hE; exact .inl ⟨_, _, _, _, _, hG, ha, hbody⟩
  | appCong _ hG hblk ha => cases hE; exact .inr ⟨_, _, hG, hblk, ha, rfl⟩
  | atom ha => subst hE; exact ha.elim
  | deltaRec hf' _ _ _ _ hpre =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
    rw [hf] at hf'; cases hf'; rw [hrp] at hpre; cases hpre
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
    simp [EvalEnv.etaSpine?, hf, specialArity, hcs] at he
  | ctor hf' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
    rw [hf] at hf'; cases hf'
  | casesIota hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
    rw [hcs] at hcs'; cases hcs'
  | casesLitZero hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
    rw [hcs] at hcs'; cases hcs'
  | casesLitSucc hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
    rw [hcs] at hcs'; cases hcs'
  | casesProof hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
    rw [hcs] at hcs'; cases hcs'
  | quotMk hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
    rw [hf] at hf'; cases hf'
  | quotLift hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
    rw [hf] at hf'; cases hf'
  | recIota hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
    rw [hf] at hf'; cases hf'
  | recIotaMut hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
    rw [hf] at hf'; cases hf'
  | recIotaNested hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
    rw [hf] at hf'; cases hf'
  | _ => cases hE

/-- **δ with more arguments than λs**: a value of the spine `g as b`, `as` within the leading λs
of the unfolding of `g`, is the value of an application of a value of the unfolding β-reduced at
values of `as` (by `beta` when that value is a λ, by `appCong` otherwise). -/
theorem srcEval_unfold_over_inv {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    (hu : σ.unfold? g = some (ci, eg)) {as : List Expr} {b v : Expr}
    (hlen : as.length ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    (h : SrcEval σ C (.app (mkAppN (.const g us) as.toArray) b) v) :
    ∃ vs f' b', as.length = vs.length ∧
      (∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ C a w) ∧
      SrcEval σ C (betaN (Pure.instLevels ci.levelParams us eg) vs) f' ∧ SrcEval σ C b b' ∧
      ((∃ n A body bi, f' = .lam n A body bi ∧ SrcEval σ C (body.instantiate1' b') v) ∨
        (¬ BlocksCong σ f' ∧ v = .app f' b')) := by
  rcases srcEval_app_unfold_inv hu h with ⟨n, A, body, bi, b', hG, hb, hbody⟩ | ⟨f', b', hG, hblk, hb, rfl⟩
  · obtain ⟨vs, hl, hargs, hev⟩ := srcEval_unfold_spine_inv hu as _ hlen hG
    exact ⟨vs, _, b', hl, hargs, hev, hb, .inl ⟨n, A, body, bi, rfl, hbody⟩⟩
  · obtain ⟨vs, hl, hargs, hev⟩ := srcEval_unfold_spine_inv hu as _ hlen hG
    exact ⟨vs, f', b', hl, hargs, hev, hb, .inr ⟨hblk, rfl⟩⟩

end LcnfProof.Init.DeltaInv
