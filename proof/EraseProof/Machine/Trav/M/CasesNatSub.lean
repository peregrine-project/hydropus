import EraseProof.Machine.Trav.M.Reg

/-!
# The sub-visits of the `casesNat` branch

The `Nat` branch of `visitCasesOn` at `.machine` (`visitCasesOn_nat_run`, `Trav/CasesNat.lean`)
erases synthesized terms with `visitExpr`, among them the successor alternative `s` applied to
`Nat.sub n 1`. `isErasable_false_of`: the oracle does not answer `true` on a typed term that is not
erasable. `visitExpr_succAlt_run`: when the oracle keeps an application `s a` with `s` a λ or a free
variable, the run on `s a` is the run on `s` followed by the run on `a`.

Counterpart: none (MetaRocq has no machine-integer `case`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec (ErasesM ErasesDepsM app2K)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

/-- **The oracle keeps a term that is not erasable** (the contrapositive of
`Pure.isErasable_sound`): with a typed translation of the term, an answer `true` would make it
erasable. This turns the oracle premise of `visitExpr_succAlt_run` into the non-erasability of the
synthesized term. -/
theorem isErasable_false_of {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {cx : Pure.Ctx} {fuel : Nat} {ls : List Local} {e : Lean.Expr}
    {t : Metalean.Expr ζ lps.length n}
    (henv : ProgEnv P ζ E B) (hE : Metalean.EnvWF E) (hsub : SubEnv cx.decls P)
    (hΓ : E[Γ] ⊢ ok) (hloc : LocalsOK E B lps Γ Δ ls) (hnb : ∀ i, Δ.findB i = none)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T) (hne : ¬ ErasableS E B lps Γ Δ e) :
    ∀ b, Pure.isErasable cx fuel ls e = .ok b → b = false := by
  intro b h
  cases b
  · rfl
  · exact absurd (Pure.isErasable_sound henv hE hsub hΓ hloc hnb he ht h) hne

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`visitExpr` on `k x j`** with `k` registered, no fix variable and no special constant, when
the oracle keeps the spine, `x` and `j`. -/
theorem visitExpr_op2_run {fuel : Nat} {k : Name} {x : FVarId} {j : Nat} {kn : Kername}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hm : tc.config.nat = .machine) (hreg : st.constants[k]? = some kn)
    (hfx : (tc.fixvars.bind fun m => m[k]?) = none)
    (hcs : casesInfo? decls k = none) (hca : ctorArity? decls k = none)
    (hcq : ∀ q, findConst decls k ≠ some (.quotInfo q))
    (hcr : ∀ rv, findConst decls k ≠ some (.recInfo rv)) (hj : j ≤ machineMaxLiteral)
    (hor : ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel tc.locals
      (.app (.app (.const k List.nil) (.fvar x)) (.lit (.natVal j))) = .ok b → b = false)
    (horx : ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel tc.locals (.fvar x) = .ok b → b = false)
    (horl : ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel tc.locals (.lit (.natVal j)) = .ok b → b = false)
    (hrun : (visitExpr (m := PureM) fuel (.app (.app (.const k List.nil) (.fvar x)) (.lit (.natVal j)))).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    r = app2K k (.fvar x) (primN j) ∧ st' = st ∧ ps' = ps := by
  cases fuel with
  | zero => rw [visitExpr] at hrun; cases hrun
  | succ f =>
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor', -, -, -⟩ | ⟨-, hrun⟩
  · cases hor _ hor'
  cases f with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ f1 =>
  rw [visitApp] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd rfl (hne k List.nil)
  cases f1 with
  | zero => rw [visitConstApp] at hrun; cases hrun
  | succ f2 =>
  rw [visitConstApp, withApp_eq] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd rfl (hne k List.nil)
  rename_i c' us' hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) k) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((casesInfo? decls k, st), ps) = _; rw [hcs], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) k) :
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((ctorArity? decls k, st), ps) = _; rw [hca], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) k) :
      EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((findConst decls k, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  split at hrun
  · rename_i q _ _ _ heq
    exact absurd heq (hcq _)
  · rename_i q _ _ _ heq
    exact absurd heq (hcq _)
  · rename_i rv heq
    exact absurd heq (hcr rv)
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨tf, st₁⟩, ps₁⟩, hf, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨rfl, rfl, rfl, -⟩ := visitConstM_reg hok hfx hreg hf
  rw [hf, ok_bind'] at hrun
  have hA : ((((Lean.Expr.const k List.nil).app (.fvar x)).app (.lit (.natVal j))).withApp
      fun _ as => as) = #[.fvar x, .lit (.natVal j)] := rfl
  dsimp only at hrun
  rw [hA] at hrun
  cases f2 with
  | zero => rw [visitAppArgs] at hrun; cases hrun
  | succ f3 =>
  rw [visitAppArgs, ← Array.foldlM_toList] at hrun
  simp only [List.foldlM_cons, List.foldlM_nil] at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨x₁, st₂⟩, ps₂⟩, h1, hrun⟩ := OracleWhnf.ok_of_bind hrun
  rw [runPure_bind] at h1
  obtain ⟨⟨⟨tx, st₃⟩, ps₃⟩, hx, h1⟩ := OracleWhnf.ok_of_bind h1
  cases h1
  cases f3 with
  | zero => rw [visitExpr] at hx; cases hx
  | succ f4 =>
  rw [visitExpr] at hx
  rcases oracle_run hx with ⟨hor', -, -, -⟩ | ⟨-, hx⟩
  · cases horx _ hor'
  cases hx
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨x₂, st₄⟩, ps₄⟩, h2, hrun⟩ := OracleWhnf.ok_of_bind hrun
  rw [runPure_bind] at h2
  obtain ⟨⟨⟨tl, st₅⟩, ps₅⟩, hl, h2⟩ := OracleWhnf.ok_of_bind h2
  cases h2
  rw [visitExpr] at hl
  rcases oracle_run hl with ⟨hor', -, -, -⟩ | ⟨-, hl⟩
  · cases horl _ hor'
  cases f4 with
  | zero => rw [visitLiteral] at hl; cases hl
  | succ f5 =>
  obtain ⟨rfl, rfl, rfl⟩ := visitLiteral_small_run hm hj hl
  cases hrun
  exact ⟨rfl, rfl, rfl⟩

/-- **`visitExpr` on a β-redex `(λ x. b) a`** when the oracle keeps it: `visitApp` takes the λ as
the head of a spine of one argument (no constant head, no β-reduction), so the result is the
erasure of the λ applied to the erasure of the argument, the λ visited first. With the successor
alternative `s` of `Nat.casesOn` a λ (T9 (b)), this decomposes the run of the successor branch
`s (Nat.sub n 1)` of `visitCasesOn_nat_run`. -/
theorem visitExpr_lamApp_run {fuel : Nat} {nm : Name} {A b a : Lean.Expr} {bi : BinderInfo}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (hor : ∀ c, Pure.isErasable ⟨decls⟩ oracleFuel tc.locals (.app (.lam nm A b bi) a) = .ok c →
      c = false)
    (hrun : (visitExpr (m := PureM) fuel (.app (.lam nm A b bi) a)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ f s' a' st₁ ps₁, fuel = f + 3 ∧
      (visitExpr (m := PureM) (f + 1) (.lam nm A b bi)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((s', st₁), ps₁) ∧
      (visitExpr (m := PureM) f a).runPure st₁ tc ⟨decls, view⟩ ps₁ = .ok ((a', st'), ps') ∧
      r = .app s' a' := by
  cases fuel with
  | zero => rw [visitExpr] at hrun; cases hrun
  | succ f =>
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor', -, -, -⟩ | ⟨-, hrun⟩
  · cases hor _ hor'
  cases f with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ f1 =>
  rw [visitApp] at hrun
  split at hrun
  · rename_i c us hc
    simp [Lean.Expr.getAppFn] at hc
  have hA : ((Lean.Expr.app (.lam nm A b bi) a).withApp fun f as =>
      (do visitAppArgs (m := PureM) f1 (← visitExpr (m := PureM) f1 f) as)) =
      (do visitAppArgs (m := PureM) f1 (← visitExpr (m := PureM) f1 (.lam nm A b bi)) #[a]) := rfl
  rw [hA, runPure_bind] at hrun
  obtain ⟨⟨⟨s', st₁⟩, ps₁⟩, hs, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases f1 with
  | zero => rw [visitAppArgs] at hrun; cases hrun
  | succ f2 =>
  rw [visitAppArgs, ← Array.foldlM_toList] at hrun
  simp only [List.foldlM_cons, List.foldlM_nil] at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨x₁, st₂⟩, ps₂⟩, h1, hrun⟩ := OracleWhnf.ok_of_bind hrun
  rw [runPure_bind] at h1
  obtain ⟨⟨⟨ta, st₃⟩, ps₃⟩, ha, h1⟩ := OracleWhnf.ok_of_bind h1
  cases h1
  cases hrun
  exact ⟨f2, s', ta, st₁, ps₁, rfl, hs, ha, rfl⟩

/-- **The `casesNat` rule for the run's result, with extra arguments** (`step_casesNat` with
`extra`): the result of `visitCasesOn_nat_run` applied to the erasures of the arguments beyond the
arity erases the `Nat.casesOn` spine by `ErasesM.casesNat`. -/
theorem step_casesNatX {lps : List Name} {σ : EvalEnv} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {iv : InductiveVal} {mot de z s : Lean.Expr} {d z' s'' : LBTerm}
    {x : FVarId} {extra : List Lean.Expr} {extra' : List LBTerm}
    (hco : σ.casesOn? c = some iv) (hn : iv.name = ``Nat)
    (hd : ErasesM E B lps σ Γ Δ de d) (hz : ErasesM E B lps σ Γ Δ z z')
    (hs : ErasesM E B lps σ Γ Δ s s'') (hzc : closedn 0 z' = true) (hsc : closedn 0 s'' = true)
    (hzx : hasFVar x z' = false) (hsx : hasFVar x s'' = false)
    (hlen : extra.length = extra'.length)
    (hall : ∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' →
      ErasesM E B lps σ Γ Δ a a') :
    ErasesM E B lps σ Γ Δ (mkAppN (.const c us) ((List.cons mot (List.cons de (List.cons z
        (List.cons s List.nil)))) ++ extra).toArray)
      (mkApps (.letIn (binderNameOf `n) d (_root_.abstract x (.case (boolInd, 0)
        (app2K ``Nat.beq (.fvar x) (primN 0))
        (List.cons (List.nil, .app s'' (app2K ``Nat.sub (.fvar x) (primN 1)))
          (List.cons (List.nil, z') List.nil))))) extra') := by
  have h := ErasesM.casesNat (nn := binderNameOf `n) (mot := mot) (extra := extra)
    (extra' := extra') (us := us) hco hn hd hz hs hlen hall
  rw [TargetLift.lbLift_closedn 1 _ 0 hzc, TargetLift.lbLift_closedn 1 _ 0 hsc] at h
  have hx : (x == x) = true := beq_self_eq_true x
  have heq : (Pipeline.Spec.casesNatT (binderNameOf `n) d z' s'') =
      (.letIn (binderNameOf `n) d (_root_.abstract x (.case (boolInd, 0)
        (app2K ``Nat.beq (.fvar x) (primN 0))
        (List.cons (List.nil, .app s'' (app2K ``Nat.sub (.fvar x) (primN 1)))
          (List.cons (List.nil, z') List.nil))))) := by
    simp only [Pipeline.Spec.casesNatT]
    simp only [_root_.abstract, toBvar, toBvarAlts, app2K, primN, hx, ↓reduceIte, List.length_nil,
      Nat.add_zero, TargetLift.toBvar_noFVar x _ _ hzx, TargetLift.toBvar_noFVar x _ _ hsx]
  rw [heq] at h
  exact h

end

end EraseProof.Machine.Trav.M
