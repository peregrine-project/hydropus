import NaturalModel.Norm.Norm4TermConv

/-!
# The fragment of universes and Π-types between universes

On sorts and on Π-types whose domain and codomain are sorts, a `false` run of con-leche's
conversion check is evaluated directly: it comes from a `false` level comparison of the two
sorts, of the two domains, or of the two codomains. So the open step, the field `algoFalse` of
`NeqSteps`, holds there (`algNeq_of_false_sorts`, `algNeq_of_false_piSorts`), and at closed levels,
where the field `levelFalse` of `NeqSteps` is a theorem, the `false` direction of partial correctness has no open step beyond the
hypotheses `EnvCorr` and `Open` of `CLAccept` (`isDefEqCore_false_sound_sorts_closed`,
`isDefEqCore_false_sound_piSorts_closed`).
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-- The run on two sorts: `true` on one sort twice, otherwise con-leche's level comparison. -/
theorem isDefEqCore_sort_sort {env : ConLeche.Env} {d : Nat} {u v : ConLeche.Level} {b : Bool}
    (h : ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v) = .ok b) :
    (u = v ∧ b = true) ∨ ConLeche.Level.isEquiv u v = some b := by
  by_cases huv : u = v
  · subst huv
    rw [isDefEqCore_self] at h
    cases h
    exact .inl ⟨rfl, rfl⟩
  · right
    have hb : ((ConLeche.Expr.sort u) == ConLeche.Expr.sort v) = false :=
      beq_eq_false_iff_ne.mpr (by simpa using huv)
    rw [ConLeche.isDefEqCore_unfold] at h
    cases he : ConLeche.Level.isEquiv u v with
    | none =>
      exact absurd h (by
        rw [← ConLeche.isDefEqCore_unfold]
        exact isDefEqCore_sort_none huv he b)
    | some b' =>
      simp [ConLeche.defeqBody, ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.defeqLazy,
        ConLeche.quickDefEq, ConLeche.liftFueled, ConLeche.Expr.hasFvar, ConLeche.Expr.getAppFn,
        hb, he] at h
      cases h
      rfl

/-- **The field `algoFalse` of `NeqSteps` on sorts**: a `false` run on two sorts has a refutation derivation. -/
theorem algNeq_of_false_sorts {env : ConLeche.Env} {d : Nat} {u v : ConLeche.Level}
    (h : ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v) = .ok false) :
    AlgNeq env d (.sort u) (.sort v) := by
  rcases isDefEqCore_sort_sort h with ⟨-, h'⟩ | h'
  · cases h'
  · exact .sort (ConLeche.whnf_sort _ _ _) (ConLeche.whnf_sort _ _ _) h'

/-- The run on two Π-types between sorts that answers `false` comes from the domains or the
codomains. -/
theorem isDefEqCore_piSorts_false {env : ConLeche.Env} {d : Nat} {u₁ v₁ u₂ v₂ : ConLeche.Level}
    (h : ConLeche.isDefEqCore .verified false env d (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) = .ok false) :
    ConLeche.isDefEqCore .verified false env d (.sort u₁) (.sort u₂) = .ok false ∨
      ConLeche.isDefEqCore .verified false env (d + 1) (.sort v₁) (.sort v₂) = .ok false := by
  by_cases hab : (ConLeche.Expr.forallE (.sort u₁) (.sort v₁)) = .forallE (.sort u₂) (.sort v₂)
  · rw [hab, isDefEqCore_self] at h
    cases h
  have hb : (ConLeche.Expr.forallE (.sort u₁) (.sort v₁) ==
      ConLeche.Expr.forallE (.sort u₂) (.sort v₂)) = false := beq_eq_false_iff_ne.mpr hab
  have hi : ∀ (u : ConLeche.Level) (l : List CExpr), (ConLeche.Expr.sort u).instantiateList l =
      .sort u := fun _ _ => by simp [ConLeche.Expr.instantiateList]
  rw [ConLeche.isDefEqCore_unfold] at h
  simp only [ConLeche.defeqBody, hb] at h
  simp only [ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.Expr.getAppFn,
    ConLeche.Expr.hasFvar, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.not_false,
    ite_false] at h
  unfold ConLeche.defeqLazy ConLeche.quickDefEq at h
  simp only [hb, Bool.false_eq_true, ite_false] at h
  unfold ConLeche.defeqBinders ConLeche.defeqDomain ConLeche.defeqBindersInner at h
  simp [hi, pureFns_defeq, ConLeche.Expr.binderPair?] at h
  by_cases hu : u₁ = u₂ <;>
    rcases h1 : ConLeche.isDefEqCore .verified false env d (.sort u₁) (.sort u₂) with _ | _ | _ <;>
    rcases h2 : ConLeche.isDefEqCore .verified false env (d + 1) (.sort v₁) (.sort v₂)
      with _ | _ | _ <;>
    simp_all [Bind.bind, Except.bind, pure, Except.pure]

/-- **The field `algoFalse` of `NeqSteps` on Π-types between sorts.** -/
theorem algNeq_of_false_piSorts {env : ConLeche.Env} {d : Nat} {u₁ v₁ u₂ v₂ : ConLeche.Level}
    (h : ConLeche.isDefEqCore .verified false env d (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) = .ok false) :
    AlgNeq env d (.forallE (.sort u₁) (.sort v₁)) (.forallE (.sort u₂) (.sort v₂)) := by
  have hi : ∀ (u : ConLeche.Level) (t : CExpr), (ConLeche.Expr.sort u).instantiate1 t = .sort u :=
    fun _ _ => by simp [ConLeche.Expr.instantiate1]
  rcases isDefEqCore_piSorts_false h with h' | h'
  · exact .piDom (whnf_forallE_id _ _ _ _) (whnf_forallE_id _ _ _ _) (algNeq_of_false_sorts h')
  · refine .piBody (whnf_forallE_id _ _ _ _) (whnf_forallE_id _ _ _ _) ?_
    rw [hi, hi]
    exact algNeq_of_false_sorts h'

/-- A `false` run on two sorts is a `false` level comparison. -/
theorem isEquiv_of_false_sorts {env : ConLeche.Env} {d : Nat} {u v : ConLeche.Level}
    (h : ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v) = .ok false) :
    ConLeche.Level.isEquiv u v = some false := by
  rcases isDefEqCore_sort_sort h with ⟨-, h'⟩ | h'
  · cases h'
  · exact h'

/-- The run on two different sorts is con-leche's level comparison, lifted. -/
theorem isDefEqCore_sort_ne {env : ConLeche.Env} {d : Nat} {u v : ConLeche.Level} (huv : u ≠ v)
    {b : Bool} (he : ConLeche.Level.isEquiv u v = some b) :
    ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v) = .ok b := by
  have hb : ((ConLeche.Expr.sort u) == ConLeche.Expr.sort v) = false :=
    beq_eq_false_iff_ne.mpr (by simpa using huv)
  rw [ConLeche.isDefEqCore_unfold]
  simp [ConLeche.defeqBody, ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.defeqLazy,
    ConLeche.quickDefEq, ConLeche.liftFueled, ConLeche.Expr.hasFvar, ConLeche.Expr.getAppFn,
    hb, he]
  rfl

/-- **Termination up to declines on sorts**, at every level context: the run on two sorts
answers or declines. -/
theorem isDefEqCore_sorts_answers_or_declines {env : ConLeche.Env} {d : Nat}
    (u v : ConLeche.Level) :
    (∃ b, ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v) = .ok b) ∨
      Declines (ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v)) := by
  by_cases huv : u = v
  · subst huv
    exact .inl ⟨true, isDefEqCore_self _ _ _⟩
  cases he : ConLeche.Level.isEquiv u v with
  | none => exact .inr (isDefEqCore_sort_declines huv he)
  | some b => exact .inl ⟨b, isDefEqCore_sort_ne huv he⟩

/-- The run on two different Π-types between sorts: the domains (unless equal), then the
codomains. -/
theorem isDefEqCore_piSorts_eq {env : ConLeche.Env} {d : Nat} {u₁ v₁ u₂ v₂ : ConLeche.Level}
    (hab : (ConLeche.Expr.forallE (.sort u₁) (.sort v₁)) ≠ .forallE (.sort u₂) (.sort v₂)) :
    ConLeche.isDefEqCore .verified false env d (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) =
    (do
      let b ← (if u₁ = u₂ then pure true
        else ConLeche.isDefEqCore .verified false env d (.sort u₁) (.sort u₂))
      if b = true then do
          let c ← ConLeche.isDefEqCore .verified false env (d + 1) (.sort v₁) (.sort v₂)
          if c = true then pure true else pure false
        else pure false) := by
  have hb : (ConLeche.Expr.forallE (.sort u₁) (.sort v₁) ==
      ConLeche.Expr.forallE (.sort u₂) (.sort v₂)) = false := beq_eq_false_iff_ne.mpr hab
  have hi : ∀ (u : ConLeche.Level) (l : List CExpr), (ConLeche.Expr.sort u).instantiateList l =
      .sort u := fun _ _ => by simp [ConLeche.Expr.instantiateList]
  rw [ConLeche.isDefEqCore_unfold]
  simp only [ConLeche.defeqBody, hb]
  simp only [ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.Expr.getAppFn,
    ConLeche.Expr.hasFvar, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.not_false,
    ite_false]
  unfold ConLeche.defeqLazy ConLeche.quickDefEq
  simp only [hb, Bool.false_eq_true, ite_false]
  unfold ConLeche.defeqBinders ConLeche.defeqDomain ConLeche.defeqBindersInner
  simp [hi, pureFns_defeq, ConLeche.Expr.binderPair?]

/-- **Termination up to declines on Π-types between sorts**, at every level context. -/
theorem isDefEqCore_piSorts_answers_or_declines {env : ConLeche.Env} {d : Nat}
    (u₁ v₁ u₂ v₂ : ConLeche.Level) :
    (∃ b, ConLeche.isDefEqCore .verified false env d (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) = .ok b) ∨
      Declines (ConLeche.isDefEqCore .verified false env d (.forallE (.sort u₁) (.sort v₁))
        (.forallE (.sort u₂) (.sort v₂))) := by
  by_cases hab : (ConLeche.Expr.forallE (.sort u₁) (.sort v₁)) = .forallE (.sort u₂) (.sort v₂)
  · rw [hab]
    exact .inl ⟨true, isDefEqCore_self _ _ _⟩
  rw [isDefEqCore_piSorts_eq hab]
  rcases isDefEqCore_sorts_answers_or_declines (env := env) (d := d) u₁ u₂ with
    ⟨b₁, h₁⟩ | ⟨m₁, h₁⟩ <;>
  rcases isDefEqCore_sorts_answers_or_declines (env := env) (d := d + 1) v₁ v₂ with
    ⟨b₂, h₂⟩ | ⟨m₂, h₂⟩ <;>
  by_cases hu : u₁ = u₂ <;> simp [h₁, h₂, hu, Declines, Bind.bind, Except.bind, pure, Except.pure] <;>
  cases b₁ <;> (try cases b₂) <;> simp

/-- The run on two different λ-terms between sorts: the domains (unless equal), then the bodies,
then (con-leche's λ check) the bodies' inferred types. -/
theorem isDefEqCore_lamSorts_eq {env : ConLeche.Env} {d : Nat} {u₁ v₁ u₂ v₂ : ConLeche.Level}
    (hab : (ConLeche.Expr.lam (.sort u₁) (.sort v₁)) ≠ .lam (.sort u₂) (.sort v₂)) :
    ConLeche.isDefEqCore .verified false env d (.lam (.sort u₁) (.sort v₁))
      (.lam (.sort u₂) (.sort v₂)) =
    (do
      let b ← (if u₁ = u₂ then pure true
        else ConLeche.isDefEqCore .verified false env d (.sort u₁) (.sort u₂))
      if b = true then do
          let c ← ConLeche.isDefEqCore .verified false env (d + 1) (.sort v₁) (.sort v₂)
          if c = true then do
              let e ← ConLeche.isDefEqCore .verified false env (d + 1) (.sort (.succ v₁))
                (.sort (.succ v₂))
              if e = true then pure true else pure false
            else pure false
        else pure false) := by
  have hb : (ConLeche.Expr.lam (.sort u₁) (.sort v₁) ==
      ConLeche.Expr.lam (.sort u₂) (.sort v₂)) = false := beq_eq_false_iff_ne.mpr hab
  have hi : ∀ (u : ConLeche.Level) (l : List CExpr), (ConLeche.Expr.sort u).instantiateList l =
      .sort u := fun _ _ => by simp [ConLeche.Expr.instantiateList]
  have hinf : ∀ (e : ConLeche.Env) (d : Nat) (u : ConLeche.Level),
      (ConLeche.pureFns .verified false e).infer d (.sort u) = .ok (.sort (.succ u)) :=
    fun e d u => by rw [ConLeche.infer_def, inferTypeCore_sort]
  rw [ConLeche.isDefEqCore_unfold]
  simp only [ConLeche.defeqBody, hb]
  simp only [ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.Expr.getAppFn,
    ConLeche.Expr.hasFvar, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.not_false,
    ite_false]
  unfold ConLeche.defeqLazy ConLeche.quickDefEq
  simp only [hb, Bool.false_eq_true, ite_false]
  unfold ConLeche.defeqBinders ConLeche.defeqDomain ConLeche.defeqBindersInner
  simp [hi, pureFns_defeq, ConLeche.Expr.binderPair?, hinf, ConLeche.CheckMode.verifiedChecks]
  rfl

/-- **Termination up to declines on λ-terms between sorts**, at every level context. -/
theorem isDefEqCore_lamSorts_answers_or_declines {env : ConLeche.Env} {d : Nat}
    (u₁ v₁ u₂ v₂ : ConLeche.Level) :
    (∃ b, ConLeche.isDefEqCore .verified false env d (.lam (.sort u₁) (.sort v₁))
      (.lam (.sort u₂) (.sort v₂)) = .ok b) ∨
      Declines (ConLeche.isDefEqCore .verified false env d (.lam (.sort u₁) (.sort v₁))
        (.lam (.sort u₂) (.sort v₂))) := by
  by_cases hab : (ConLeche.Expr.lam (.sort u₁) (.sort v₁)) = .lam (.sort u₂) (.sort v₂)
  · rw [hab]
    exact .inl ⟨true, isDefEqCore_self _ _ _⟩
  rw [isDefEqCore_lamSorts_eq hab]
  rcases isDefEqCore_sorts_answers_or_declines (env := env) (d := d) u₁ u₂ with
    ⟨b₁, h₁⟩ | ⟨m₁, h₁⟩ <;>
  rcases isDefEqCore_sorts_answers_or_declines (env := env) (d := d + 1) v₁ v₂ with
    ⟨b₂, h₂⟩ | ⟨m₂, h₂⟩ <;>
  rcases isDefEqCore_sorts_answers_or_declines (env := env) (d := d + 1) (.succ v₁) (.succ v₂) with
    ⟨b₃, h₃⟩ | ⟨m₃, h₃⟩ <;>
  by_cases hu : u₁ = u₂ <;>
  simp [h₁, h₂, h₃, hu, Declines, Bind.bind, Except.bind, pure, Except.pure] <;>
  (try cases b₁) <;> (try cases b₂) <;> (try cases b₃) <;> simp

/-- The run on two λ-terms between sorts that answers `false` comes from the domains, the bodies
or the bodies' types. -/
theorem isDefEqCore_lamSorts_false {env : ConLeche.Env} {d : Nat} {u₁ v₁ u₂ v₂ : ConLeche.Level}
    (h : ConLeche.isDefEqCore .verified false env d (.lam (.sort u₁) (.sort v₁))
      (.lam (.sort u₂) (.sort v₂)) = .ok false) :
    ConLeche.isDefEqCore .verified false env d (.sort u₁) (.sort u₂) = .ok false ∨
      ConLeche.isDefEqCore .verified false env (d + 1) (.sort v₁) (.sort v₂) = .ok false ∨
      ConLeche.isDefEqCore .verified false env (d + 1) (.sort (.succ v₁)) (.sort (.succ v₂)) =
        .ok false := by
  by_cases hab : (ConLeche.Expr.lam (.sort u₁) (.sort v₁)) = .lam (.sort u₂) (.sort v₂)
  · rw [hab, isDefEqCore_self] at h
    cases h
  rw [isDefEqCore_lamSorts_eq hab] at h
  by_cases hu : u₁ = u₂ <;>
    rcases h1 : ConLeche.isDefEqCore .verified false env d (.sort u₁) (.sort u₂) with _ | _ | _ <;>
    rcases h2 : ConLeche.isDefEqCore .verified false env (d + 1) (.sort v₁) (.sort v₂)
      with _ | _ | _ <;>
    rcases h3 : ConLeche.isDefEqCore .verified false env (d + 1) (.sort (.succ v₁))
      (.sort (.succ v₂)) with _ | _ | _ <;>
    simp_all [Bind.bind, Except.bind, pure, Except.pure]

/-! ### A sort against a Π-type between sorts -/

theorem isEquiv_succ_zero (X : ConLeche.Level) :
    ConLeche.Level.isEquiv (.succ X) .zero = some false := by
  simp [ConLeche.Level.isEquiv, ConLeche.Level.leq, ConLeche.Level.simplify]
  rw [show ConLeche.Level.defaultFuel = 9999 + 1 from rfl]
  simp [ConLeche.Level.leqCore, ConLeche.Level.rest]

theorem inferIO_piSorts (env : ConLeche.Env) (d : Nat) (a b : ConLeche.Level) :
    (ConLeche.pureFns .verified false env).inferIO d (.forallE (.sort a) (.sort b)) =
      .ok (.sort (.imax (.succ a) (.succ b))) := by
  rw [ConLeche.inferTypeIO_def, ConLeche.inferTypeIO_unfold]
  simp [ConLeche.inferBodyIO, ConLeche.CoreFns.ioView, inferIO_sort, whnf_sort_id, except_ok_bind,
    ConLeche.ensureSort, ConLeche.Expr.instantiate1]
  rfl

/-- **The run on a sort against a Π-type between sorts answers `false`**, in every environment
and at every level context. -/
theorem isDefEqCore_sort_piSorts (env : ConLeche.Env) (d : Nat) (u a b : ConLeche.Level) :
    ConLeche.isDefEqCore .verified false env d (.sort u) (.forallE (.sort a) (.sort b)) =
      .ok false := by
  rw [ConLeche.isDefEqCore_unfold]
  obtain ⟨k, hk⟩ := defeqLoopFuel_succ
  obtain ⟨k', hk'⟩ := unitLikeFuel_succ
  simp [ConLeche.defeqBody, ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.defeqLazy,
    ConLeche.quickDefEq, ConLeche.Expr.getAppFn, ConLeche.propIrrel, whnfCore_sort_id,
    whnfCore_forallE_id, hk, ConLeche.lazyDeltaReduction, ConLeche.notProofFast,
    ConLeche.proofPW, ConLeche.headProofPW, ConLeche.PropWhen.isProp,
    ConLeche.defeqOffset, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?,
    ConLeche.Expr.hasFvar, ConLeche.reduceNat, ConLeche.lazyDeltaStep, ConLeche.defeqProjPair,
    ConLeche.Expr.headIsProj, ConLeche.defeqStuck, ConLeche.unfoldableHead, ConLeche.stuckIrrel,
    ConLeche.structEtaCert, ConLeche.structUnitCert, ConLeche.proofIrrel, ConLeche.etaCtorShape,
    ConLeche.etaCtorPartial, inferIO_sort, whnf_sort_id, inferIO_piSorts,
    ConLeche.unitLikeLoop, hk', ConLeche.unitLikeStruct, isEquiv_succ_zero,
    ConLeche.liftFueled, ConLeche.unitLikeShape, ConLeche.Expr.isForallE, except_ok_bind]
  rfl

/-- **The run on a Π-type between sorts against a sort answers `false`**, in every environment
and at every level context. -/
theorem isDefEqCore_piSorts_sort (env : ConLeche.Env) (d : Nat) (u a b : ConLeche.Level) :
    ConLeche.isDefEqCore .verified false env d (.forallE (.sort a) (.sort b)) (.sort u) =
      .ok false := by
  rw [ConLeche.isDefEqCore_unfold]
  obtain ⟨k, hk⟩ := defeqLoopFuel_succ
  obtain ⟨k', hk'⟩ := unitLikeFuel_succ
  simp [ConLeche.defeqBody, ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.defeqLazy,
    ConLeche.quickDefEq, ConLeche.Expr.getAppFn, ConLeche.propIrrel, whnfCore_sort_id,
    whnfCore_forallE_id, hk, ConLeche.lazyDeltaReduction, ConLeche.notProofFast,
    ConLeche.proofPW, ConLeche.headProofPW, ConLeche.PropWhen.isProp,
    ConLeche.defeqOffset, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?,
    ConLeche.Expr.hasFvar, ConLeche.reduceNat, ConLeche.lazyDeltaStep, ConLeche.defeqProjPair,
    ConLeche.Expr.headIsProj, ConLeche.defeqStuck, ConLeche.unfoldableHead, ConLeche.stuckIrrel,
    ConLeche.structEtaCert, ConLeche.structUnitCert, ConLeche.proofIrrel, ConLeche.etaCtorShape,
    ConLeche.etaCtorPartial, inferIO_sort, whnf_sort_id, inferIO_piSorts,
    ConLeche.unitLikeLoop, hk', ConLeche.unitLikeStruct, isEquiv_succ_zero,
    ConLeche.liftFueled, ConLeche.unitLikeShape, ConLeche.Expr.isForallE, except_ok_bind]
  rfl

/-! ### Two free variables of sort type -/

theorem whnfCore_fvar_id (env : ConLeche.Env) (d i : Nat) (ty : CExpr) (c : Bool) :
    (ConLeche.pureFns .verified false env).whnfCore c d (.fvar i ty) = .ok (.fvar i ty) := by
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  rfl

theorem inferIO_fvar (env : ConLeche.Env) {d i : Nat} (hi : i < d) (ty : CExpr) :
    (ConLeche.pureFns .verified false env).inferIO d (.fvar i ty) = .ok ty := by
  rw [ConLeche.inferTypeIO_def, ConLeche.inferTypeIO_unfold]
  simp [ConLeche.inferBodyIO, hi]
  rfl

/-- **The run on two different free variables of sort type answers `false`**, in every
environment and at every level context. -/
theorem isDefEqCore_fvar_sorts (env : ConLeche.Env) {d i j : Nat} (hi : i < d) (hj : j < d)
    (hij : i ≠ j) (u v : ConLeche.Level) :
    ConLeche.isDefEqCore .verified false env d (.fvar i (.sort u)) (.fvar j (.sort v)) =
      .ok false := by
  have hb : (ConLeche.Expr.fvar i (.sort u) == ConLeche.Expr.fvar j (.sort v)) = false :=
    beq_eq_false_iff_ne.mpr fun h => hij (ConLeche.Expr.fvar.inj h).1
  rw [ConLeche.isDefEqCore_unfold]
  obtain ⟨k, hk⟩ := defeqLoopFuel_succ
  obtain ⟨k', hk'⟩ := unitLikeFuel_succ
  simp [ConLeche.defeqBody, hb, hij, ConLeche.ctorTargetFor, ConLeche.defeqLazy,
    ConLeche.quickDefEq, ConLeche.Expr.getAppFn, ConLeche.propIrrel, whnfCore_fvar_id, hk,
    ConLeche.lazyDeltaReduction, ConLeche.notProofFast,
    ConLeche.proofPW, ConLeche.headProofPW, ConLeche.PropWhen.isProp, ConLeche.typeSortPW,
    ConLeche.typeSortPWGo,
    ConLeche.defeqOffset, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?,
    ConLeche.Expr.hasFvar, ConLeche.reduceNat, ConLeche.lazyDeltaStep, ConLeche.defeqProjPair,
    ConLeche.Expr.headIsProj, ConLeche.defeqStuck, ConLeche.unfoldableHead, ConLeche.stuckIrrel,
    ConLeche.structEtaCert, ConLeche.structUnitCert, ConLeche.proofIrrel, ConLeche.etaCtorShape,
    ConLeche.etaCtorPartial, inferIO_sort, whnf_sort_id, inferIO_fvar env hi,
    inferIO_fvar env hj,
    ConLeche.unitLikeLoop, hk', ConLeche.unitLikeStruct, isEquiv_succ_zero,
    ConLeche.liftFueled, ConLeche.unitLikeShape, ConLeche.Expr.isForallE, except_ok_bind]
  rfl

section Closed
variable {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}

/-- **The `false` direction on sorts at closed levels, without open steps**: a `false` run on two
sorts of the bridge's image refutes their conversion. -/
theorem isDefEqCore_false_sound_sorts_closed (hEC : EnvCorr E B (.ofNames []) env) {d : Nat}
    {u v : ConLeche.Level} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}
    (hp : BridgePair E B (.ofNames []) Γ tys (.sort u) (.sort v) x y A)
    (hrun : ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v) = .ok false) :
    ¬ E[Γ] ⊢ x ≡ y : A := by
  intro hxy
  obtain ⟨l, hl, rfl⟩ := hp.tra.sort_inv
  obtain ⟨m, hm, rfl⟩ := hp.trb.sort_inv
  have hA : E[Γ] ⊢ A ≡ .sort (.succ l) typ := hp.tyx.sort_inv
  exact levelFalse_closed hl hm (isEquiv_of_false_sorts hrun)
    (conv_sort_inj hEC.wf hp.ctx.wf (TypeEq.ofDefEq (hA.conv hxy)))

/-- **The `false` direction on Π-types between sorts at closed levels, without open steps.** -/
theorem isDefEqCore_false_sound_piSorts_closed (hEC : EnvCorr E B (.ofNames []) env) {d : Nat}
    {u₁ v₁ u₂ v₂ : ConLeche.Level} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}
    (hp : BridgePair E B (.ofNames []) Γ tys (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) x y A)
    (hrun : ConLeche.isDefEqCore .verified false env d (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) = .ok false) :
    ¬ E[Γ] ⊢ x ≡ y : A := by
  intro hxy
  have hE := hEC.wf
  have hΓ := hp.ctx.wf
  obtain ⟨A₁, b₁, hA₁, hb₁, rfl⟩ := hp.tra.forallE_inv
  obtain ⟨A₂, b₂, hA₂, hb₂, rfl⟩ := hp.trb.forallE_inv
  obtain ⟨l₁, hl₁, rfl⟩ := hA₁.sort_inv
  obtain ⟨m₁, hm₁, rfl⟩ := hb₁.sort_inv
  obtain ⟨l₂, hl₂, rfl⟩ := hA₂.sort_inv
  obtain ⟨m₂, hm₂, rfl⟩ := hb₂.sort_inv
  obtain ⟨k₁, k₂, hA₁k, -, hAx⟩ := hp.tyx.forallE_ty_inv
  obtain ⟨hdom, hcod⟩ := conv_forallE_inj hE hΓ (TypeEq.ofDefEq (hAx.conv hxy))
  rcases isDefEqCore_piSorts_false hrun with h' | h'
  · exact levelFalse_closed hl₁ hl₂ (isEquiv_of_false_sorts h') (conv_sort_inj hE hΓ hdom)
  · exact levelFalse_closed hm₁ hm₂ (isEquiv_of_false_sorts h')
      (conv_sort_inj hE (hΓ.snoc ⟨_, hA₁k⟩) hcod)

/-- **The decision up to declines on sorts at closed levels**, from `EnvCorr` and
`Open` only: the run declines, or answers `true` exactly when the translations are `≡`. -/
theorem isDefEqCore_decides_sorts_closed (hEC : EnvCorr E B (.ofNames []) env)
    (hO : Open E B (.ofNames []) env) {d : Nat} {u v : ConLeche.Level}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}
    (hp : BridgePair E B (.ofNames []) Γ tys (.sort u) (.sort v) x y A) :
    (∃ b, ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v) = .ok b ∧
      (b = true ↔ E[Γ] ⊢ x ≡ y : A)) ∨
      Declines (ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v)) := by
  rcases isDefEqCore_sorts_answers_or_declines (env := env) (d := d) u v with ⟨b, hb⟩ | hd
  · refine .inl ⟨b, hb, ?_⟩
    cases b with
    | true => exact ⟨fun _ => isDefEqCore_true_sound hEC hO hp hb, fun _ => rfl⟩
    | false => exact ⟨fun h => (Bool.false_ne_true h).elim,
        fun h => (isDefEqCore_false_sound_sorts_closed hEC hp hb h).elim⟩
  · exact .inr hd

/-- **The decision up to declines on Π-types between sorts at closed levels**, from
`EnvCorr` and `Open` only. -/
theorem isDefEqCore_decides_piSorts_closed (hEC : EnvCorr E B (.ofNames []) env)
    (hO : Open E B (.ofNames []) env) {d : Nat} {u₁ v₁ u₂ v₂ : ConLeche.Level}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}
    (hp : BridgePair E B (.ofNames []) Γ tys (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) x y A) :
    (∃ b, ConLeche.isDefEqCore .verified false env d (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) = .ok b ∧ (b = true ↔ E[Γ] ⊢ x ≡ y : A)) ∨
      Declines (ConLeche.isDefEqCore .verified false env d (.forallE (.sort u₁) (.sort v₁))
        (.forallE (.sort u₂) (.sort v₂))) := by
  rcases isDefEqCore_piSorts_answers_or_declines (env := env) (d := d) u₁ v₁ u₂ v₂ with
    ⟨b, hb⟩ | hd
  · refine .inl ⟨b, hb, ?_⟩
    cases b with
    | true => exact ⟨fun _ => isDefEqCore_true_sound hEC hO hp hb, fun _ => rfl⟩
    | false => exact ⟨fun h => (Bool.false_ne_true h).elim,
        fun h => (isDefEqCore_false_sound_piSorts_closed hEC hp hb h).elim⟩
  · exact .inr hd

/-- **The `false` direction on λ-terms between sorts at closed levels, without open steps.** -/
theorem isDefEqCore_false_sound_lamSorts_closed (hEC : EnvCorr E B (.ofNames []) env) {d : Nat}
    {u₁ v₁ u₂ v₂ : ConLeche.Level} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}
    (hp : BridgePair E B (.ofNames []) Γ tys (.lam (.sort u₁) (.sort v₁))
      (.lam (.sort u₂) (.sort v₂)) x y A)
    (hrun : ConLeche.isDefEqCore .verified false env d (.lam (.sort u₁) (.sort v₁))
      (.lam (.sort u₂) (.sort v₂)) = .ok false) :
    ¬ E[Γ] ⊢ x ≡ y : A := by
  intro hxy
  have hE := hEC.wf
  have hΓ := hp.ctx.wf
  have tra := hp.tra
  have trb := hp.trb
  cases tra with
  | lam hA₁ hb₁ =>
  cases trb with
  | lam hA₂ hb₂ =>
  obtain ⟨l₁, hl₁, rfl⟩ := hA₁.sort_inv
  obtain ⟨m₁, hm₁, rfl⟩ := hb₁.sort_inv
  obtain ⟨l₂, hl₂, rfl⟩ := hA₂.sort_inv
  obtain ⟨m₂, hm₂, rfl⟩ := hb₂.sort_inv
  obtain ⟨B₁, -, hAA, hbb⟩ := conv_lam_inj hE hΓ hxy
  have hΓ' : E[Γ.snoc (.sort l₁)] ⊢ ok := hΓ.snoc ⟨_, Defeq.sortDF⟩
  have hB : E[Γ.snoc (.sort l₁)] ⊢ B₁ ≡ .sort (.succ m₁) typ := hbb.left.sort_inv
  have hm : m₁ = m₂ := conv_sort_inj hE hΓ' (TypeEq.ofDefEq (hB.conv hbb))
  rcases isDefEqCore_lamSorts_false hrun with h' | h' | h'
  · exact levelFalse_closed hl₁ hl₂ (isEquiv_of_false_sorts h') (conv_sort_inj hE hΓ hAA)
  · exact levelFalse_closed hm₁ hm₂ (isEquiv_of_false_sorts h') hm
  · have hs₁ : TrL (.ofNames []) (.succ v₁) = some (.succ m₁) := by rw [trL_succ, hm₁]; rfl
    have hs₂ : TrL (.ofNames []) (.succ v₂) = some (.succ m₂) := by rw [trL_succ, hm₂]; rfl
    exact levelFalse_closed hs₁ hs₂ (isEquiv_of_false_sorts h') (by rw [hm])

/-- **The decision up to declines on λ-terms between sorts at closed levels**, from
`EnvCorr` and `Open` only. -/
theorem isDefEqCore_decides_lamSorts_closed (hEC : EnvCorr E B (.ofNames []) env)
    (hO : Open E B (.ofNames []) env) {d : Nat} {u₁ v₁ u₂ v₂ : ConLeche.Level}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}
    (hp : BridgePair E B (.ofNames []) Γ tys (.lam (.sort u₁) (.sort v₁))
      (.lam (.sort u₂) (.sort v₂)) x y A) :
    (∃ b, ConLeche.isDefEqCore .verified false env d (.lam (.sort u₁) (.sort v₁))
      (.lam (.sort u₂) (.sort v₂)) = .ok b ∧ (b = true ↔ E[Γ] ⊢ x ≡ y : A)) ∨
      Declines (ConLeche.isDefEqCore .verified false env d (.lam (.sort u₁) (.sort v₁))
        (.lam (.sort u₂) (.sort v₂))) := by
  rcases isDefEqCore_lamSorts_answers_or_declines (env := env) (d := d) u₁ v₁ u₂ v₂ with
    ⟨b, hb⟩ | hd
  · refine .inl ⟨b, hb, ?_⟩
    cases b with
    | true => exact ⟨fun _ => isDefEqCore_true_sound hEC hO hp hb, fun _ => rfl⟩
    | false => exact ⟨fun h => (Bool.false_ne_true h).elim,
        fun h => (isDefEqCore_false_sound_lamSorts_closed hEC hp hb h).elim⟩
  · exact .inr hd

/-- **The decision on a sort against a Π-type between sorts**, at every level context, from
`EnvCorr` alone: the run answers `false`, and the two are not convertible (a sort is not
convertible to a Π-type). -/
theorem isDefEqCore_decides_sort_piSorts {lps : LvCtx} (hEC : EnvCorr E B lps env) {d : Nat}
    {u a b : ConLeche.Level} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d}
    (hp : BridgePair E B lps Γ tys (.sort u) (.forallE (.sort a) (.sort b)) x y A) :
    ConLeche.isDefEqCore .verified false env d (.sort u) (.forallE (.sort a) (.sort b)) =
      .ok false ∧ ¬ E[Γ] ⊢ x ≡ y : A := by
  refine ⟨isDefEqCore_sort_piSorts _ _ _ _ _, fun hxy => ?_⟩
  obtain ⟨l, -, rfl⟩ := hp.tra.sort_inv
  obtain ⟨A₂, b₂, -, -, rfl⟩ := hp.trb.forallE_inv
  have hA : E[Γ] ⊢ A ≡ .sort (.succ l) typ := hp.tyx.sort_inv
  exact conv_sort_forallE hEC.wf hp.ctx.wf (TypeEq.ofDefEq (hA.conv hxy))

/-- The same with the Π-type on the left. -/
theorem isDefEqCore_decides_piSorts_sort {lps : LvCtx} (hEC : EnvCorr E B lps env) {d : Nat}
    {u a b : ConLeche.Level} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d}
    (hp : BridgePair E B lps Γ tys (.forallE (.sort a) (.sort b)) (.sort u) x y A) :
    ConLeche.isDefEqCore .verified false env d (.forallE (.sort a) (.sort b)) (.sort u) =
      .ok false ∧ ¬ E[Γ] ⊢ x ≡ y : A := by
  refine ⟨isDefEqCore_piSorts_sort _ _ _ _ _, fun hxy => ?_⟩
  obtain ⟨l, -, rfl⟩ := hp.trb.sort_inv
  obtain ⟨A₁, b₁, -, -, rfl⟩ := hp.tra.forallE_inv
  have hA : E[Γ] ⊢ A ≡ .sort (.succ l) typ := hp.tyy.sort_inv
  exact conv_sort_forallE hEC.wf hp.ctx.wf (TypeEq.ofDefEq (hA.conv hxy.symm))

/-- **The fragment**: sorts, Π-types between sorts and λ-terms between sorts (con-leche terms). -/
inductive FragTerm : CExpr → Prop
  | sort (u : ConLeche.Level) : FragTerm (.sort u)
  | pi (a b : ConLeche.Level) : FragTerm (.forallE (.sort a) (.sort b))
  | lam (a b : ConLeche.Level) : FragTerm (.lam (.sort a) (.sort b))

/-- A λ-term and a sort or Π-type of the image have no common type. -/
theorem lam_not_type {lps : LvCtx} (hEC : EnvCorr E B lps env) {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d}
    {tys : Nat → CExpr} (hΓ : CtxOK E B lps Γ tys) {a b : ConLeche.Level} {w : CExpr}
    (hw : (∃ u, w = .sort u) ∨ ∃ a' b', w = .forallE (.sort a') (.sort b'))
    {x y A : Expr ζ lps.ℓ d} (hx : TrX B lps d d (.lam (.sort a) (.sort b)) x)
    (hy : TrX B lps d d w y) (hxA : E[Γ] ⊢ x : A) (hyA : E[Γ] ⊢ y : A) : False := by
  have hE := hEC.wf
  have hΓw := hΓ.wf
  cases hx with
  | lam hA₁ hb₁ =>
  obtain ⟨B₁, -, -, hT⟩ := Defeq.lam_inv hxA
  rcases hw with ⟨u, rfl⟩ | ⟨a', b', rfl⟩
  · obtain ⟨l, -, rfl⟩ := hy.sort_inv
    have hA : E[Γ] ⊢ A ≡ .sort (.succ l) typ := hyA.sort_inv
    exact conv_sort_forallE hE hΓw (hA.symm.trans hT)
  · obtain ⟨A₂, b₂, -, -, rfl⟩ := hy.forallE_inv
    obtain ⟨k₁, k₂, -, -, hA⟩ := hyA.forallE_ty_inv
    exact conv_sort_forallE hE hΓw (hA.symm.trans hT)

/-- **The decision up to declines on the fragment at closed levels**, from `EnvCorr`
and `Open` only: on two terms of the fragment in the bridge's image, the run declines, or answers
`true` exactly when their translations are `≡`. -/
theorem isDefEqCore_decides_frag_closed (hEC : EnvCorr E B (.ofNames []) env)
    (hO : Open E B (.ofNames []) env) {d : Nat} {a b : CExpr} (ha : FragTerm a) (hb : FragTerm b)
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d} (hp : BridgePair E B (.ofNames []) Γ tys a b x y A) :
    (∃ v, ConLeche.isDefEqCore .verified false env d a b = .ok v ∧
      (v = true ↔ E[Γ] ⊢ x ≡ y : A)) ∨
      Declines (ConLeche.isDefEqCore .verified false env d a b) := by
  have nfalse : ∀ {r : ConLeche.isDefEqCore .verified false env d a b = .ok false},
      ¬ E[Γ] ⊢ x ≡ y : A → (∃ v, ConLeche.isDefEqCore .verified false env d a b = .ok v ∧
        (v = true ↔ E[Γ] ⊢ x ≡ y : A)) := fun {r} hn =>
    ⟨false, r, ⟨fun h => (Bool.false_ne_true h).elim, fun h => (hn h).elim⟩⟩
  cases ha with
  | sort u =>
    cases hb with
    | sort v => exact isDefEqCore_decides_sorts_closed hEC hO hp
    | pi a' b' =>
      obtain ⟨r, hn⟩ := isDefEqCore_decides_sort_piSorts hEC hp
      exact .inl (nfalse (r := r) hn)
    | lam a' b' => exact (lam_not_type hEC hp.ctx (.inl ⟨u, rfl⟩) hp.trb hp.tra hp.tyy hp.tyx).elim
  | pi a₁ b₁ =>
    cases hb with
    | sort v =>
      obtain ⟨r, hn⟩ := isDefEqCore_decides_piSorts_sort hEC hp
      exact .inl (nfalse (r := r) hn)
    | pi a' b' => exact isDefEqCore_decides_piSorts_closed hEC hO hp
    | lam a' b' =>
      exact (lam_not_type hEC hp.ctx (.inr ⟨a₁, b₁, rfl⟩) hp.trb hp.tra hp.tyy hp.tyx).elim
  | lam a₁ b₁ =>
    cases hb with
    | sort v => exact (lam_not_type hEC hp.ctx (.inl ⟨v, rfl⟩) hp.tra hp.trb hp.tyx hp.tyy).elim
    | pi a' b' =>
      exact (lam_not_type hEC hp.ctx (.inr ⟨a', b', rfl⟩) hp.tra hp.trb hp.tyx hp.tyy).elim
    | lam a' b' => exact isDefEqCore_decides_lamSorts_closed hEC hO hp

end Closed

end NaturalModel.Norm
