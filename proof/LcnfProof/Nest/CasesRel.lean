import LcnfProof.Nest.SimV
import LcnfProof.Nest.Stuck
import EraseProof.Simulation.Cases

/-!
# A value relation for the `casesOn` of nested types

In `P` the constant `T.casesOn` of a nested type `T` is not a recognized `casesOn`
(`casesOn?` asks `numNested = 0`), so `SrcEval` unfolds it by δ to its body, a λ over `T.rec`;
after `k` β-steps the value is that body with its first `k` binders instantiated by the values of
the arguments. In `P'` σ keeps the constant, which is a recognized `casesOn` of the mutual block:
a spine `T.casesOn as` with fewer arguments than its arity evaluates as a whole to its
η-expansion `etaSpine? T.casesOn us as` (`SrcEval.eta`), with the argument terms unevaluated.

`CasesPair ρ σ σ' v v'` relates these two values: `v` is the source δ-value instantiated by the
values `as'` of the arguments, `v'` the η-expansion of σ of the spine at the argument terms `as`,
and each `σ a` evaluates in `P'` to `σ a'`. `CasesRel` is σ or such a pair. It is a candidate
`V` for `SimStepsV` (`SimV.lean`): it contains σ (`casesRel_refl`), and it relates a value that
is not a λ only to its σ (`casesRel_of_not_lam`), so the first-order corollary applies
(`casesRel_firstOrder`).

The steps of `SimStepsV` at `CasesRel` proved here:

* `simV_delta_casesOn`: the δ-step at a nested `casesOn` constant;
* `simV_beta_casesSpine`, `simV_beta_casesSpine_ih`: the β-step at a spine `c as a` below the
  arity, from the source shape or from the induction hypothesis of `c as`
  (`srcEval_casesShort_inv`: short spines of a recognized `casesOn` evaluate only to their
  η-expansion; `etaSpine?_inj`: the η-expansion determines the spine);
* `simV_beta_casesPair`: the β-step for any function term whose target value is a pair
  (`etaSpine?_snoc`: the instantiated body of an η-expansion is the η-expansion with one more
  argument).

`srcEval_deltaSpine_shape` gives the source value of a partial spine of a nested `casesOn`. The
saturated step is not proved; `srcEval_recMut_inv`, `srcEval_app_inv`, `srcEval_ctorSpine_inv` and
`srcEval_indConst_inv` are the inversions it needs.
-/

open Lean Erasure
open LeanToLambdaBox.Nested

namespace EraseProof.Nest

/-- `t` with its leading λ-binders instantiated by `as`, in order. -/
def instLams : Expr → List Expr → Expr
  | .lam _ _ b _, a :: as => instLams (b.instantiate1' a) as
  | t, _ => t

/-- A δ-value of a nested `casesOn` in `P`, applied to the values `as'` of fewer arguments than
its arity, and the η-expansion in `P'` of σ of the spine at the argument terms `as`. -/
def CasesPair (ρ : Rho) (σ σ' : EvalEnv) (C' : Expr → Expr → Prop) (v v' : Expr) : Prop :=
  ∃ c us ci body iv' ar, ∃ as as' : List Expr,
    σ.unfold? c = some (ci, body) ∧ σ.casesOn? c = none ∧ σ'.casesOn? c = some iv' ∧
    specialArity σ' c = some ar ∧ as.length < ar ∧
    as.length < lamArity (Pure.instLevels ci.levelParams us body) ∧
    as.length = as'.length ∧
    (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' →
      SrcEval σ' C' (ρ.sigma a) (ρ.sigma a')) ∧
    ρ.sigma (mkAppN (.const c us) as.toArray) = mkAppN (.const c us) (as.map ρ.sigma).toArray ∧
    v = instLams (Pure.instLevels ci.levelParams us body) as' ∧
    σ'.etaSpine? c us (as.map ρ.sigma) = some v'

/-- σ, or a nested `casesOn` pair. -/
def CasesRel (ρ : Rho) (σ σ' : EvalEnv) (C' : Expr → Expr → Prop) (v v' : Expr) : Prop :=
  v' = ρ.sigma v ∨ CasesPair ρ σ σ' C' v v'

theorem instLams_nil (t : Expr) : instLams t [] = t := by cases t <;> rfl

theorem casesRel_refl {ρ : Rho} {σ σ' : EvalEnv} {C' : Expr → Expr → Prop} (v : Expr) :
    CasesRel ρ σ σ' C' v (ρ.sigma v) := .inl rfl

theorem lamArity_le_instantiate1' : ∀ (e s : Expr) (d : Nat),
    lamArity e ≤ lamArity (e.instantiate1' s d)
  | .lam n t b bi, s, d => by
    simp only [lamArity, Expr.instantiate1']
    exact Nat.succ_le_succ (lamArity_le_instantiate1' b s (d + 1))
  | .bvar _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const _ _, _, _
  | .app _ _, _, _ | .forallE _ _ _ _, _, _ | .letE _ _ _ _ _, _, _ | .lit _, _, _
  | .mdata _ _, _, _ | .proj _ _ _, _, _ => by simp [lamArity]

/-- `t` instantiated by fewer arguments than it has leading binders is a λ. -/
theorem instLams_lam : ∀ (as : List Expr) (t : Expr), as.length < lamArity t →
    ∃ n A b bi, instLams t as = .lam n A b bi
  | [], t, h => by
    cases t with
    | lam n A b bi => exact ⟨n, A, b, bi, rfl⟩
    | _ => simp [lamArity] at h
  | a :: as, t, h => by
    cases t with
    | lam n A b bi =>
      simp only [instLams]
      apply instLams_lam as
      simp only [List.length_cons, lamArity] at h
      exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt_succ h) (lamArity_le_instantiate1' b a 0)
    | _ => simp [lamArity] at h

/-- `CasesRel` relates a value that is not a λ only to its σ. -/
theorem casesRel_of_not_lam {ρ : Rho} {σ σ' : EvalEnv} {C' : Expr → Expr → Prop} {v v' : Expr}
    (hv : ∀ n A b bi, v ≠ .lam n A b bi) (h : CasesRel ρ σ σ' C' v v') : v' = ρ.sigma v := by
  rcases h with h | ⟨c, us, ci, body, iv', ar, as, as', -, -, -, -, -, hlt, hlen, -, -, rfl, -⟩
  · exact h
  · rw [hlen] at hlt
    obtain ⟨n, A, b, bi, he⟩ := instLams_lam as' _ hlt
    exact absurd he (hv n A b bi)

theorem mkAppN_const_ne_lam (c : Name) (us : List Level) :
    ∀ (as : List Expr) (n : Name) (A b : Expr) (bi : BinderInfo),
      mkAppN (.const c us) as.toArray ≠ .lam n A b bi := by
  intro as n A b bi
  rw [mkAppN_toArray]
  induction as using List.reverseRecOn with
  | nil => simp
  | append_singleton as a _ => simp [List.foldl_append]

theorem atomSpine_ne_lam {σ : EvalEnv} {e : Expr} (h : AtomSpine σ e) :
    ∀ n A b bi, e ≠ .lam n A b bi := by
  intro n A b bi he
  cases h <;> cases he

/-- `CasesRel` relates a first-order value only to its σ. -/
theorem casesRel_firstOrder {ρ : Rho} {σ σ' : EvalEnv} {C' : Expr → Expr → Prop} {v v' : Expr}
    (hfo : FirstOrderValue σ v) (h : CasesRel ρ σ σ' C' v v') : v' = ρ.sigma v := by
  refine casesRel_of_not_lam ?_ h
  cases hfo with
  | ctor => exact mkAppN_const_ne_lam _ _ _
  | proof => exact mkAppN_const_ne_lam _ _ _
  | atom ha => exact atomSpine_ne_lam ha

/-- A λ evaluates only to itself. -/
theorem srcEval_lam_inv' {σ : EvalEnv} {C : Expr → Expr → Prop} {n : Name} {A b : Expr}
    {bi : BinderInfo} {v : Expr} (h : SrcEval σ C (.lam n A b bi) v) : v = .lam n A b bi := by
  generalize hx : Expr.lam n A b bi = x at h
  cases h with
  | atom _ => first | rfl | exact hx.symm
  | beta => cases hx
  | zeta => cases hx
  | appCong => cases hx
  | lit => cases hx
  | proj => cases hx
  | projProp => cases hx
  | mdata => cases hx
  | delta => cases hx
  | constAtom => cases hx
  | deltaRec => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)
  | eta => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)
  | ctor => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)
  | casesIota => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)
  | casesLitZero => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)
  | casesLitSucc => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)
  | casesProof => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)
  | quotMk => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)
  | quotLift => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)
  | recIota => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)
  | recIotaMut => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)
  | recIotaNested => exact absurd hx.symm (mkAppN_const_ne_lam _ _ _ _ _ _ _)

/-- The field `delta` of `SimStepsV` at `CasesRel` holds at a nested `casesOn` constant whose
δ-value is a λ and whose η-expansion in `P'` exists: the target value is the η-expansion. -/
theorem simV_delta_casesOn {ρ : Rho} {σ σ' : EvalEnv} {C C' : Expr → Expr → Prop}
    {c : Name} {us : List Level} {ci : ConstantInfo} {body : Expr} {iv' : InductiveVal}
    {ar : Nat} {e' v : Expr}
    (hu : σ.unfold? c = some (ci, body)) (hc : σ.casesOn? c = none)
    (hc' : σ'.casesOn? c = some iv') (har : specialArity σ' c = some ar) (har0 : 0 < ar)
    (hlam : 0 < lamArity (Pure.instLevels ci.levelParams us body))
    (hsig : ρ.sigma (.const c us) = .const c us) (heta : σ'.etaSpine? c us [] = some e')
    (hv : SrcEval σ C (Pure.instLevels ci.levelParams us body) v) :
    SimV ρ σ' C' (CasesRel ρ σ σ' C') (.const c us) v := by
  obtain ⟨n, A, b, bi, hl⟩ := instLams_lam [] _ hlam
  rw [instLams_nil] at hl
  rw [hl] at hv
  have hv' := srcEval_lam_inv' hv
  refine ⟨e', ?_, .inr ⟨c, us, ci, body, iv', ar, [], [], hu, hc, hc', har, har0, hlam, rfl, ?_,
    hsig, ?_, heta⟩⟩
  · rw [hsig]
    exact SrcEval.eta (as := []) heta
  · intro i a a' h
    simp at h
  · rw [hv', ← hl, instLams_nil]

/-! ## The β-step at a partial spine of a nested `casesOn` -/

theorem instLams_snoc : ∀ (as : List Expr) (t x : Expr),
    instLams t (as ++ [x]) = match instLams t as with
      | .lam _ _ b _ => b.instantiate1' x
      | t' => t'
  | [], t, x => by cases t <;> simp [instLams, instLams_nil]
  | a :: as, t, x => by
    cases t with
    | lam n A b bi => exact instLams_snoc as (b.instantiate1' a) x
    | _ => rfl

/-- The β-step at a spine `c as a` of a nested `casesOn` `c` with fewer arguments than its arity:
when the source value of `c as` is the δ-value instantiated by the values `as'` of `as`, and σ
of each argument evaluates in `P'` to σ of its value, σ of the spine evaluates in `P'` to its
η-expansion, which `CasesRel` relates to the source value of `c as a`. -/
theorem simV_beta_casesSpine {ρ : Rho} {σ σ' : EvalEnv} {C C' : Expr → Expr → Prop}
    {c : Name} {us : List Level} {ci : ConstantInfo} {body : Expr} {iv' : InductiveVal}
    {ar : Nat} {as as' : List Expr} {a a' A b : Expr} {n : Name} {bi : BinderInfo} {e' v : Expr}
    (hu : σ.unfold? c = some (ci, body)) (hc : σ.casesOn? c = none)
    (hc' : σ'.casesOn? c = some iv') (har : specialArity σ' c = some ar)
    (hk : as.length + 1 < ar)
    (hlam : as.length + 1 < lamArity (Pure.instLevels ci.levelParams us body))
    (hlen : as.length = as'.length)
    (hargs : ∀ (i : Nat) x x', as[i]? = some x → as'[i]? = some x' →
      SrcEval σ' C' (ρ.sigma x) (ρ.sigma x'))
    (ha : SrcEval σ' C' (ρ.sigma a) (ρ.sigma a'))
    (hsig : ρ.sigma (mkAppN (.const c us) (as ++ [a]).toArray) =
      mkAppN (.const c us) ((as ++ [a]).map ρ.sigma).toArray)
    (heta : σ'.etaSpine? c us ((as ++ [a]).map ρ.sigma) = some e')
    (hf : instLams (Pure.instLevels ci.levelParams us body) as' = .lam n A b bi)
    (hv : SrcEval σ C (b.instantiate1' a') v) :
    SimV ρ σ' C' (CasesRel ρ σ σ' C') (mkAppN (.const c us) (as ++ [a]).toArray) v := by
  have hsnoc : instLams (Pure.instLevels ci.levelParams us body) (as' ++ [a']) =
      b.instantiate1' a' := by
    rw [instLams_snoc, hf]
  have hlt : (as' ++ [a']).length < lamArity (Pure.instLevels ci.levelParams us body) := by
    simp only [List.length_append, List.length_singleton, ← hlen]; exact hlam
  obtain ⟨n', A', b', bi', hl⟩ := instLams_lam _ _ hlt
  rw [hsnoc] at hl
  rw [hl] at hv
  have hv' := srcEval_lam_inv' hv
  refine ⟨e', ?_, .inr ⟨c, us, ci, body, iv', ar, as ++ [a], as' ++ [a'], hu, hc, hc', har,
    by simpa using hk, by simpa using hlam, by simp [hlen], ?_, hsig, ?_, heta⟩⟩
  · rw [hsig]
    exact SrcEval.eta heta
  · intro i x x' hx hx'
    by_cases hi : i < as.length
    · rw [List.getElem?_append_left hi] at hx
      rw [List.getElem?_append_left (hlen ▸ hi)] at hx'
      exact hargs i x x' hx hx'
    · have hi' : as'.length ≤ i := hlen ▸ Nat.le_of_not_lt hi
      rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hx
      rw [List.getElem?_append_right hi'] at hx'
      have h1 : i - as.length = 0 := by
        rcases Nat.eq_zero_or_pos (i - as.length) with h | h
        · exact h
        · rw [List.getElem?_eq_none (by simp; omega)] at hx
          cases hx
      rw [h1] at hx
      rw [← hlen, h1] at hx'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hx'
      subst hx hx'
      exact ha
  · rw [hv', hsnoc, hl]

/-! ## Short spines of a recognized `casesOn` evaluate only to their η-expansion -/

theorem getAppFn_ne_const_of {x : Expr} {c : Name} {us : List Level} {as : List Expr}
    (hx : mkAppN (.const c us) as.toArray = x) (h : ∀ c' us', x.getAppFn ≠ .const c' us') :
    False := by
  have := congrArg Expr.getAppFn hx
  rw [SrcDefeq.getAppFn_mkAppN_const] at this
  exact h c us this.symm

/-- A spine `c.{us} as` of a recognized `casesOn` definition `c` with fewer arguments than its
arity evaluates only to its η-expansion. -/
theorem srcEval_casesShort_inv {σ : EvalEnv} {C : Expr → Expr → Prop} {c : Name}
    {us : List Level} {as : List Expr} {iv : InductiveVal} {dv : DefinitionVal} {v : Expr}
    (hdef : findDecl σ.decls c = some (.defnInfo dv)) (hc : σ.casesOn? c = some iv)
    (hlt : as.length < casesArity iv) (hat : σ.isAtom c = false)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) : σ.etaSpine? c us as = some v := by
  have har : specialArity σ c = some (casesArity iv) := by
    unfold specialArity; rw [hdef]; simp [hc]
  have hu : σ.unfold? c = none := by
    unfold EvalEnv.unfold?; rw [hdef]; simp [hc]
  generalize hx : mkAppN (.const c us) as.toArray = x at h
  cases h with
  | beta hs => exact absurd (SimCases.shortSpine_of hx.symm har (Nat.le_of_lt hlt)) hs
  | appCong hs => exact absurd (SimCases.shortSpine_of hx.symm har (Nat.le_of_lt hlt)) hs
  | zeta => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | lit => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | proj => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | projProp => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | mdata => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | atom ha =>
    subst hx
    exfalso
    rw [mkAppN_toArray] at ha
    induction as using List.reverseRecOn with
    | nil => simp [SrcAtom] at ha
    | append_singleton as a _ => simp [List.foldl_append, SrcAtom] at ha
  | delta h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as' := []) hx
    rw [hu] at h1; cases h1
  | constAtom h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as' := []) hx
    rw [hat] at h1; cases h1
  | deltaRec _ _ h3 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [h3] at hc; cases hc
  | eta h1 =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' hx
    exact h1
  | ctor h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hdef] at h1; cases h1
  | casesIota h1 h2 =>
    obtain ⟨rfl, -, rfl⟩ := mkAppN_const_inj' hx
    rw [hc] at h1; cases h1; omega
  | casesLitZero h1 _ h3 =>
    obtain ⟨rfl, -, rfl⟩ := mkAppN_const_inj' hx
    rw [hc] at h1; cases h1; omega
  | casesLitSucc h1 _ h3 =>
    obtain ⟨rfl, -, rfl⟩ := mkAppN_const_inj' hx
    rw [hc] at h1; cases h1; omega
  | casesProof h1 h2 =>
    obtain ⟨rfl, -, rfl⟩ := mkAppN_const_inj' hx
    rw [hc] at h1; cases h1; omega
  | quotMk h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hdef] at h1; cases h1
  | quotLift h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hdef] at h1; cases h1
  | recIota h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hdef] at h1; cases h1
  | recIotaMut h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hdef] at h1; cases h1
  | recIotaNested h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hdef] at h1; cases h1

/-! ## Partial spines of a δ-constant without arity evaluate to its instantiated δ-value -/

theorem unfold?_spec {σ : EvalEnv} {c : Name} {ci : ConstantInfo} {body : Expr}
    (hu : σ.unfold? c = some (ci, body)) :
    findDecl σ.decls c = some ci ∧ σ.casesOn? c = none ∧ σ.recPre? ci = none ∧
      (∃ dv, ci = .defnInfo dv) := by
  unfold EvalEnv.unfold? at hu
  split at hu
  · rename_i ci' dv hf
    split at hu
    · cases hu
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, -⟩ := hu
      simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, ne_eq, not_or, not_not] at hcond
      exact ⟨hf, hcond.1.2, hcond.2, dv, rfl⟩
  · cases hu

theorem etaSpine?_none {σ : EvalEnv} {c : Name} {us : List Level} {as : List Expr}
    (hsa : specialArity σ c = none) : σ.etaSpine? c us as = none := by
  unfold EvalEnv.etaSpine?
  rw [hsa]
  split <;> simp_all

theorem mkAppN_snoc (f : Expr) (as : List Expr) (a : Expr) :
    mkAppN f (as ++ [a]).toArray = .app (mkAppN f as.toArray) a := by
  rw [mkAppN_toArray, mkAppN_toArray, List.foldl_append]
  rfl

/-- A spine `c.{us} as` of a δ-constant `c` without arity (in `P`, a nested `casesOn`), with fewer
arguments than the leading λs of its δ-value, evaluates to the δ-value instantiated by values of
the arguments. -/
theorem srcEval_deltaSpine_shape {σ : EvalEnv} {C : Expr → Expr → Prop} {c : Name}
    {us : List Level} {ci : ConstantInfo} {body : Expr}
    (hu : σ.unfold? c = some (ci, body)) (hat : σ.isAtom c = false)
    (hsa : specialArity σ c = none) :
    ∀ (as : List Expr) (w : Expr),
      as.length < lamArity (Pure.instLevels ci.levelParams us body) →
      SrcEval σ C (mkAppN (.const c us) as.toArray) w →
      ∃ as' : List Expr, as.length = as'.length ∧
        (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → SrcEval σ C a a') ∧
        w = instLams (Pure.instLevels ci.levelParams us body) as' := by
  obtain ⟨hfd, hco, hrp, dv, rfl⟩ := unfold?_spec hu
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro w hlt h
    refine ⟨[], rfl, fun i a a' h => by simp at h, ?_⟩
    rw [instLams_nil]
    obtain ⟨n, A, b, bi, hl⟩ := instLams_lam [] _ hlt
    rw [instLams_nil] at hl
    generalize hx : mkAppN (.const c us) ([] : List Expr).toArray = x at h
    cases h with
    | delta h1 h2 =>
      cases hx
      rw [hu] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [hl] at h2 ⊢
      exact srcEval_lam_inv' h2
    | constAtom h1 => cases hx; rw [hat] at h1; cases h1
    | eta h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
      rw [etaSpine?_none hsa] at h1; cases h1
    | deltaRec _ _ _ _ _ _ h7 h8 =>
      obtain ⟨-, -, rfl⟩ := mkAppN_const_inj' hx
      simp at h8; omega
    | ctor h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
      rw [hfd] at h1; cases h1
    | casesIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
    | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
    | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
    | casesProof h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
    | quotMk h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hfd] at h1; cases h1
    | quotLift h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hfd] at h1; cases h1
    | recIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hfd] at h1; cases h1
    | recIotaMut h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hfd] at h1; cases h1
    | recIotaNested h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hfd] at h1; cases h1
    | beta => cases hx
    | appCong => cases hx
    | zeta => cases hx
    | lit => cases hx
    | proj => cases hx
    | projProp => cases hx
    | mdata => cases hx
    | atom ha => cases hx; simp [mkAppN, SrcAtom] at ha
  | append_singleton as a ih =>
    intro w hlt h
    have hlt0 :
        as.length < lamArity (Pure.instLevels (ConstantInfo.defnInfo dv).levelParams us body) := by
      simp only [List.length_append, List.length_singleton] at hlt; omega
    rw [mkAppN_snoc] at h
    generalize hx : Expr.app (mkAppN (.const c us) as.toArray) a = x at h
    cases h with
    | beta hs hf ha hb =>
      injection hx with hx1 hx2
      subst hx1 hx2
      obtain ⟨as', hlen, hargs, hlam⟩ := ih _ hlt0 hf
      rename_i n A b bi a'
      have hsnoc : instLams (Pure.instLevels (ConstantInfo.defnInfo dv).levelParams us body)
          (as' ++ [a']) = b.instantiate1' a' := by
        rw [instLams_snoc, ← hlam]
      have hlt' : (as' ++ [a']).length <
          lamArity (Pure.instLevels (ConstantInfo.defnInfo dv).levelParams us body) := by
        simp only [List.length_append, List.length_singleton] at hlt ⊢; omega
      obtain ⟨n', A', b', bi', hl⟩ := instLams_lam _ _ hlt'
      rw [hsnoc] at hl
      rw [hl] at hb
      refine ⟨as' ++ [a'], by simp [hlen], ?_, ?_⟩
      · intro i x x' hx hx'
        by_cases hi : i < as.length
        · rw [List.getElem?_append_left hi] at hx
          rw [List.getElem?_append_left (hlen ▸ hi)] at hx'
          exact hargs i x x' hx hx'
        · have hi' : as'.length ≤ i := hlen ▸ Nat.le_of_not_lt hi
          rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hx
          rw [List.getElem?_append_right hi'] at hx'
          have h1 : i - as.length = 0 := by
            rcases Nat.eq_zero_or_pos (i - as.length) with h | h
            · exact h
            · rw [List.getElem?_eq_none (by simp; omega)] at hx
              cases hx
          rw [h1] at hx
          rw [← hlen, h1] at hx'
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hx'
          subst hx hx'
          exact ha
      · rw [srcEval_lam_inv' hb, hsnoc, hl]
    | appCong hs hf hbc =>
      injection hx with hx1 hx2
      subst hx1 hx2
      obtain ⟨as', hlen, -, rfl⟩ := ih _ hlt0 hf
      have hlt' : as'.length <
          lamArity (Pure.instLevels (ConstantInfo.defnInfo dv).levelParams us body) := by
        rw [← hlen]; exact hlt0
      obtain ⟨n', A', b', bi', hl⟩ := instLams_lam _ _ hlt'
      rw [hl] at hbc
      exact absurd trivial hbc
    | delta => cases hx
    | constAtom => cases hx
    | eta h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [etaSpine?_none hsa] at h1; cases h1
    | deltaRec h1 _ _ _ _ h6 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [hfd] at h1; cases h1; rw [hrp] at h6; cases h6
    | ctor h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [hfd] at h1; cases h1
    | casesIota h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [hco] at h1; cases h1
    | casesLitZero h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [hco] at h1; cases h1
    | casesLitSucc h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [hco] at h1; cases h1
    | casesProof h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [hco] at h1; cases h1
    | quotMk h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [hfd] at h1; cases h1
    | quotLift h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [hfd] at h1; cases h1
    | recIota h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [hfd] at h1; cases h1
    | recIotaMut h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [hfd] at h1; cases h1
    | recIotaNested h1 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' ((mkAppN_snoc _ _ _).trans hx)
      rw [hfd] at h1; cases h1
    | zeta => cases hx
    | lit => cases hx
    | proj => cases hx
    | projProp => cases hx
    | mdata => cases hx
    | atom ha => cases hx; simp [SrcAtom] at ha

/-! ## The η-expansion of a spine determines the spine -/

theorem liftLooseBVars'_inj (s d : Nat) : ∀ (e e' : Expr),
    e.liftLooseBVars' s d = e'.liftLooseBVars' s d → e = e' := by
  intro e
  induction e generalizing s with
  | bvar i =>
    intro e' h
    cases e' <;> simp only [Expr.liftLooseBVars', reduceCtorEq] at h
    rename_i j
    simp only [Expr.bvar.injEq] at h ⊢
    split at h <;> split at h <;> omega
  | app f a ihf iha =>
    intro e' h
    cases e' <;> simp only [Expr.liftLooseBVars', reduceCtorEq, Expr.app.injEq] at h
    rw [ihf s _ h.1, iha s _ h.2]
  | lam n t b bi iht ihb =>
    intro e' h
    cases e' <;> simp only [Expr.liftLooseBVars', reduceCtorEq, Expr.lam.injEq] at h
    rw [h.1, iht s _ h.2.1, ihb (s+1) _ h.2.2.1, h.2.2.2]
  | forallE n t b bi iht ihb =>
    intro e' h
    cases e' <;> simp only [Expr.liftLooseBVars', reduceCtorEq, Expr.forallE.injEq] at h
    rw [h.1, iht s _ h.2.1, ihb (s+1) _ h.2.2.1, h.2.2.2]
  | letE n t v b nd iht ihv ihb =>
    intro e' h
    cases e' <;> simp only [Expr.liftLooseBVars', reduceCtorEq, Expr.letE.injEq] at h
    rw [h.1, iht s _ h.2.1, ihv s _ h.2.2.1, ihb (s+1) _ h.2.2.2.1, h.2.2.2.2]
  | mdata m e ih =>
    intro e' h
    cases e' <;> simp only [Expr.liftLooseBVars', reduceCtorEq, Expr.mdata.injEq] at h
    rw [h.1, ih s _ h.2]
  | proj n i e ih =>
    intro e' h
    cases e' <;> simp only [Expr.liftLooseBVars', reduceCtorEq, Expr.proj.injEq] at h
    rw [h.1, h.2.1, ih s _ h.2.2]
  | _ =>
    intro e' h
    cases e' <;> simp_all [Expr.liftLooseBVars']

/-- `e` without its first `k` leading λ-binders. -/
def stripLams : Nat → Expr → Expr
  | 0, e => e
  | k + 1, .lam _ _ b _ => stripLams k b
  | _ + 1, e => e

theorem lamsOf_spec : ∀ (k : Nat) (ty body e : Expr), lamsOf k ty body = some e →
    stripLams k e = body ∧ lamArity e = k + lamArity body
  | 0, ty, body, e, h => by
    simp only [lamsOf, Option.some.injEq] at h; subst h; simp [stripLams]
  | k + 1, .forallE n d b bi, body, e, h => by
    simp only [lamsOf, Option.map_eq_some_iff] at h
    obtain ⟨e', h', rfl⟩ := h
    obtain ⟨h1, h2⟩ := lamsOf_spec k b body e' h'
    refine ⟨by simp only [stripLams, h1], ?_⟩
    simp only [lamArity, h2]; omega
  | k + 1, .bvar _, _, _, h | k + 1, .fvar _, _, _, h | k + 1, .mvar _, _, _, h
  | k + 1, .sort _, _, _, h | k + 1, .const _ _, _, _, h | k + 1, .app _ _, _, _, h
  | k + 1, .lam _ _ _ _, _, _, h | k + 1, .letE _ _ _ _ _, _, _, h | k + 1, .lit _, _, _, h
  | k + 1, .mdata _ _, _, _, h | k + 1, .proj _ _ _, _, _, h => by simp [lamsOf] at h

theorem lamArity_mkAppN_const (c : Name) (us : List Level) (as : List Expr) :
    lamArity (mkAppN (.const c us) as.toArray) = 0 := by
  cases h : mkAppN (.const c us) as.toArray with
  | lam n A b bi => exact absurd h (mkAppN_const_ne_lam c us as n A b bi)
  | _ => rfl

/-- The η-expansion of a spine determines the spine. -/
theorem etaSpine?_inj {σ : EvalEnv} {c c' : Name} {us us' : List Level} {xs ys : List Expr}
    {e : Expr} (h : σ.etaSpine? c us xs = some e) (h' : σ.etaSpine? c' us' ys = some e) :
    c = c' ∧ us = us' ∧ xs = ys := by
  unfold EvalEnv.etaSpine? at h h'
  split at h <;> try (cases h)
  rename_i ci ar _ har
  split at h <;> try (cases h)
  split at h' <;> try (cases h')
  rename_i ci' ar' _ har'
  split at h' <;> try (cases h')
  obtain ⟨ty, -, hl⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ty', -, hl'⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨hs, ha⟩ := lamsOf_spec _ _ _ _ hl
  obtain ⟨hs', ha'⟩ := lamsOf_spec _ _ _ _ hl'
  rw [lamArity_mkAppN_const] at ha ha'
  have hk : ar - xs.length = ar' - ys.length := by omega
  rw [hk, hs'] at hs
  obtain ⟨rfl, rfl, hargs⟩ := mkAppN_const_inj' hs.symm
  have hm := List.append_cancel_right hargs
  refine ⟨rfl, rfl, ?_⟩
  exact (List.map_injective_iff.mpr (fun a b h => liftLooseBVars'_inj 0 _ a b h)) hm

/-! ## The β-step at a partial spine, from the induction hypothesis of the function -/

/-- The field `beta` of `SimStepsV` at `CasesRel` on `c as a`, for a nested `casesOn` `c` with
`as.length + 1` below its arity, from the induction hypothesis of the function `c as`: σ of
`c as` is a short spine of the recognized `casesOn` in `P'`, so its target value is its
η-expansion (`srcEval_casesShort_inv`); `hsep` excludes that this is σ of the source value, so
the induction hypothesis gives a `CasesPair`, whose spine is `σ as` (`etaSpine?_inj`); then
`simV_beta_casesSpine`. -/
theorem simV_beta_casesSpine_ih {ρ : Rho} {σ σ' : EvalEnv} {C C' : Expr → Expr → Prop}
    {c : Name} {us : List Level} {iv' : InductiveVal} {dv' : DefinitionVal}
    {ci0 : ConstantInfo} {body0 : Expr}
    {as : List Expr} {a a' A b : Expr} {n : Name} {bi : BinderInfo} {e' v : Expr}
    (hu0 : σ.unfold? c = some (ci0, body0))
    (hlam0 : as.length + 1 < lamArity (Pure.instLevels ci0.levelParams us body0))
    (hdef' : findDecl σ'.decls c = some (.defnInfo dv')) (hc' : σ'.casesOn? c = some iv')
    (hat' : σ'.isAtom c = false) (hk : as.length + 1 < casesArity iv')
    (hsig0 : ρ.sigma (mkAppN (.const c us) as.toArray) =
      mkAppN (.const c us) (as.map ρ.sigma).toArray)
    (hsig : ρ.sigma (mkAppN (.const c us) (as ++ [a]).toArray) =
      mkAppN (.const c us) ((as ++ [a]).map ρ.sigma).toArray)
    (heta : σ'.etaSpine? c us ((as ++ [a]).map ρ.sigma) = some e')
    (hih : SimV ρ σ' C' (CasesRel ρ σ σ' C') (mkAppN (.const c us) as.toArray) (.lam n A b bi))
    (hsep : ∀ f, σ'.etaSpine? c us (as.map ρ.sigma) = some f → f ≠ ρ.sigma (.lam n A b bi))
    (ha : SrcEval σ' C' (ρ.sigma a) (ρ.sigma a'))
    (hv : SrcEval σ C (b.instantiate1' a') v) :
    SimV ρ σ' C' (CasesRel ρ σ σ' C') (mkAppN (.const c us) (as ++ [a]).toArray) v := by
  obtain ⟨f, hf, hrel⟩ := hih
  rw [hsig0] at hf
  have hlt : (as.map ρ.sigma).length < casesArity iv' := by simp only [List.length_map]; omega
  have hfe := srcEval_casesShort_inv hdef' hc' hlt hat' hf
  rcases hrel with hrel | ⟨c₁, us₁, ci, body, iv₁, ar₁, as₁, as₁', hu, hco, hc₁, har₁, hlt₁,
    hlam₁, hlen₁, hargs₁, -, hlv, heta₁⟩
  · exact absurd hrel (hsep f hfe)
  obtain ⟨h1, h2, hm⟩ := etaSpine?_inj heta₁ hfe
  subst c₁
  subst us₁
  rw [hc'] at hc₁
  cases hc₁
  have har : specialArity σ' c = some (casesArity iv') := by
    unfold specialArity; rw [hdef']; simp [hc']
  have hlen : as.length = as₁'.length := by
    rw [← hlen₁, ← List.length_map (f := ρ.sigma), ← hm, List.length_map]
  have hlam : as.length + 1 < lamArity (Pure.instLevels ci.levelParams us body) := by
    rw [hu0] at hu
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    exact hlam0
  exact simV_beta_casesSpine hu hco hc' har hk hlam hlen
    (fun i x x' hx hx' => by
      have h1 : (as₁.map ρ.sigma)[i]? = some (ρ.sigma x) := by
        rw [hm, List.getElem?_map, hx]; rfl
      rw [List.getElem?_map] at h1
      cases hy : as₁[i]? with
      | none => rw [hy] at h1; cases h1
      | some y =>
        rw [hy] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        have := hargs₁ i y x' hy hx'
        rwa [h1] at this)
    ha hsig heta hlv.symm hv

/-! ## Saturated recursor spines of a mutual block (towards the saturated `casesOn` step) -/

theorem append4_inj {α : Type} {a b c a' b' c' : List α} {d d' : α}
    (h : a ++ b ++ c ++ [d] = a' ++ b' ++ c' ++ [d']) (ha : a.length = a'.length)
    (hb : b.length = b'.length) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h1 := List.append_inj h (by
    simp [ha, hb]; have := congrArg List.length h; simp at this; omega)
  obtain ⟨h2, h3⟩ := h1
  have h4 := List.append_inj h2 (by simp [ha, hb])
  obtain ⟨h5, h6⟩ := h4
  have h7 := List.append_inj h5 ha
  simp only [List.cons.injEq, and_true] at h3
  exact ⟨h7.1, h7.2, h6, h3⟩

/-- A saturated spine of a recursor of a mutual block without nested types evaluates by
`recIotaMut` only: its minors and major evaluate, the major to a constructor value, and the value
of the constructor's minor applied to the fields and the induction hypotheses' values is the value
of the spine. -/
theorem srcEval_recMut_inv {σ : EvalEnv} {C : Expr → Expr → Prop} {c : Name} {us : List Level}
    {rv : RecursorVal} {ps ms mins : List Expr} {maj w : Expr}
    (hrec : findDecl σ.decls c = some (.recInfo rv)) (hco : σ.casesOn? c = none)
    (hone : ∀ T, rv.all ≠ [T])
    (hnn : ∀ T₀ Ts iv₀, rv.all = T₀ :: Ts → σ.indOf? T₀ = some iv₀ → iv₀.numNested = 0)
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hidx : rv.numIndices = 0)
    (h : SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) w) :
    ∃ (mvs fs ihvs rfs : List Expr) (mj mk : Expr) (T : Name) (k j : Nat)
      (ivs : List InductiveVal) (cvs : List ConstructorVal) (motives : List (List Name))
      (minors : List RecMinor) (mi : RecMinor),
      mins.length = mvs.length ∧
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) ∧
      SrcEval σ C maj mj ∧ T ∈ rv.all ∧ σ.recBlock? rv = some (ivs, cvs) ∧
      rv.all.idxOf? T = some j ∧
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) ∧
      CtorValue σ T (natLitCtor mj) k fs ∧
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi ∧
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk ∧
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs ∧ rfs.length = ihvs.length ∧
      SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) w := by
  have har : specialArity σ c = some (rv.numParams + rv.numMotives + rv.numMinors +
      rv.numIndices + 1) := by unfold specialArity; rw [hrec]
  have hlen : (ps ++ ms ++ mins ++ [maj]).length = rv.numParams + rv.numMotives + rv.numMinors +
      rv.numIndices + 1 := by simp [hps, hms, hmins, hidx]; omega
  generalize hx : mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray = x at h
  cases h with
  | beta hs => exact absurd (SimCases.shortSpine_of hx.symm har (Nat.le_of_eq hlen)) hs
  | appCong hs => exact absurd (SimCases.shortSpine_of hx.symm har (Nat.le_of_eq hlen)) hs
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hms' hmaj h19 h20 h21 h22
      h23 hih hk =>
    obtain ⟨rfl, rfl, hl⟩ := mkAppN_const_inj' hx
    rw [hrec] at h1; cases h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := append4_inj hl (by rw [hps, h13]) (by rw [hms, h14])
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h16, hms', hmaj, h2, h4, h7, h8, h19, h20, h21,
      h22, h23, hk⟩
  | recIota h1 h2 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hrec] at h1; cases h1; exact absurd h2 (hone _)
  | recIotaNested h1 h2 h3 h4 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hrec] at h1; cases h1; exact absurd (hnn _ _ _ h2 h3) h4
  | eta h1 =>
    obtain ⟨rfl, -, rfl⟩ := mkAppN_const_inj' hx
    obtain ⟨ar, har', hlt⟩ := SimCases.etaSpine?_lt h1
    rw [har] at har'; cases har'; omega
  | deltaRec h1 h2 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hrec] at h1; cases h1; cases h2
  | ctor h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hrec] at h1; cases h1
  | casesIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | quotMk h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hrec] at h1; cases h1
  | quotLift h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hrec] at h1; cases h1
  | delta h1 =>
    obtain ⟨-, -, h0⟩ := mkAppN_const_inj' (as' := []) hx
    simp at h0
  | constAtom h1 =>
    obtain ⟨-, -, h0⟩ := mkAppN_const_inj' (as' := []) hx
    simp at h0
  | zeta => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | lit => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | proj => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | projProp => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | mdata => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | atom ha =>
    subst hx
    rw [mkAppN_toArray] at ha
    simp [List.foldl_append, SrcAtom] at ha

/-! ## β-instantiation of η-expansions -/

theorem inst_lift_succ (y : Expr) (k : Nat) : ∀ (x : Expr) (s : Nat),
    (x.liftLooseBVars' s (k + 1)).instantiate1' y (s + k) = x.liftLooseBVars' s k := by
  intro x
  induction x with
  | bvar i =>
    intro s
    simp only [Expr.liftLooseBVars', Expr.instantiate1']
    by_cases hi : i < s
    · simp [hi, show i < s + k by omega]
    · simp only [hi, ite_false]
      have h1 : ¬ i + (k + 1) < s + k := by omega
      have h2 : ¬ i + (k + 1) = s + k := by omega
      simp only [h1, h2, ite_false, Expr.bvar.injEq]
      omega
  | app f a ihf iha => intro s; simp only [Expr.liftLooseBVars', Expr.instantiate1', ihf, iha]
  | lam n t b bi iht ihb =>
    intro s
    simp only [Expr.liftLooseBVars', Expr.instantiate1', iht]
    rw [show s + k + 1 = (s + 1) + k by omega, ihb]
  | forallE n t b bi iht ihb =>
    intro s
    simp only [Expr.liftLooseBVars', Expr.instantiate1', iht]
    rw [show s + k + 1 = (s + 1) + k by omega, ihb]
  | letE n t v b nd iht ihv ihb =>
    intro s
    simp only [Expr.liftLooseBVars', Expr.instantiate1', iht, ihv]
    rw [show s + k + 1 = (s + 1) + k by omega, ihb]
  | mdata m e ih => intro s; simp only [Expr.liftLooseBVars', Expr.instantiate1', ih]
  | proj n i e ih => intro s; simp only [Expr.liftLooseBVars', Expr.instantiate1', ih]
  | _ => intro s; rfl

theorem lamsOf_inst (y : Expr) : ∀ (k : Nat) (ty body e : Expr) (d : Nat),
    lamsOf k ty body = some e →
    lamsOf k (ty.instantiate1' y d) (body.instantiate1' y (d + k)) = some (e.instantiate1' y d)
  | 0, ty, body, e, d, h => by
    simp only [lamsOf, Option.some.injEq] at h ⊢; subst h; rfl
  | k + 1, .forallE n dom b bi, body, e, d, h => by
    simp only [lamsOf, Option.map_eq_some_iff] at h
    obtain ⟨e', h', rfl⟩ := h
    have := lamsOf_inst y k b body e' (d + 1) h'
    simp only [Expr.instantiate1', lamsOf]
    rw [show d + (k + 1) = d + 1 + k by omega, this]
    rfl
  | k + 1, .bvar _, _, _, _, h | k + 1, .fvar _, _, _, _, h | k + 1, .mvar _, _, _, _, h
  | k + 1, .sort _, _, _, _, h | k + 1, .const _ _, _, _, _, h | k + 1, .app _ _, _, _, _, h
  | k + 1, .lam _ _ _ _, _, _, _, h | k + 1, .letE _ _ _ _ _, _, _, _, h
  | k + 1, .lit _, _, _, _, h | k + 1, .mdata _ _, _, _, _, h
  | k + 1, .proj _ _ _, _, _, _, h => by simp [lamsOf] at h

theorem piInst_append : ∀ (xs : List Expr) (y ty : Expr),
    piInst (xs ++ [y]) ty = (piInst xs ty).bind (piInst [y])
  | [], _, _ => rfl
  | x :: xs, y, .forallE _ _ b _ => piInst_append xs y (b.instantiate1' x)
  | _ :: _, _, .bvar _ | _ :: _, _, .fvar _ | _ :: _, _, .mvar _ | _ :: _, _, .sort _
  | _ :: _, _, .const _ _ | _ :: _, _, .app _ _ | _ :: _, _, .lam _ _ _ _
  | _ :: _, _, .letE _ _ _ _ _ | _ :: _, _, .lit _ | _ :: _, _, .mdata _ _
  | _ :: _, _, .proj _ _ _ => rfl

theorem inst_bvars (y : Expr) (k : Nat) :
    ((List.range (k + 1)).reverse.map Expr.bvar).map (·.instantiate1' y k) =
      y.liftLooseBVars' 0 k :: (List.range k).reverse.map Expr.bvar := by
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.map_cons]
  simp only [Expr.instantiate1', lt_irrefl, ite_false, ite_true, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_reverse, List.mem_range] at hj
  simp [Function.comp, Expr.instantiate1', hj]

/-- The β-instantiation of the η-expansion of a spine with at least two missing arguments is the
η-expansion of the spine with one more argument. -/
theorem etaSpine?_snoc {σ : EvalEnv} {c : Name} {us : List Level} {xs : List Expr} {y e : Expr}
    {ar : Nat} (har : specialArity σ c = some ar) (hk : xs.length + 1 < ar)
    (h : σ.etaSpine? c us xs = some e) :
    ∃ n A b bi, e = .lam n A b bi ∧ σ.etaSpine? c us (xs ++ [y]) = some (b.instantiate1' y) := by
  unfold EvalEnv.etaSpine? at h ⊢
  rw [har] at h ⊢
  split at h
  · split at h
    · rename_i ci ar' hci har' hlt'
      simp only [Option.some.injEq] at har'
      subst har'
      obtain ⟨k, hk1⟩ : ∃ k, ar - xs.length = k + 1 := ⟨ar - xs.length - 1, by omega⟩
      have hk2 : ar - (xs ++ [y]).length = k := by simp; omega
      rw [hk1] at h
      obtain ⟨ty, hty, hl⟩ := Option.bind_eq_some_iff.mp h
      cases ty with
      | forallE n dom b' bi =>
        simp only [lamsOf, Option.map_eq_some_iff] at hl
        obtain ⟨E', hE', rfl⟩ := hl
        refine ⟨n, dom, E', bi, rfl, ?_⟩
        have hlt : (xs ++ [y]).length < ar := by simp; omega
        simp only [hlt, ite_true, hk2, piInst_append, hty, Option.bind_some]
        have := lamsOf_inst y k b' _ E' 0 hE'
        rw [Nat.zero_add] at this
        simp only [piInst]
        rw [← this]
        simp only [Option.bind_some]
        congr 1
        rw [mkAppN_toArray, mkAppN_toArray, instantiate1'_foldl]
        have hL : List.map (fun x : Expr => x.instantiate1' y k)
            (List.map (fun x : Expr => x.liftLooseBVars' 0 (k + 1)) xs ++
              List.map Expr.bvar (List.range (k + 1)).reverse) =
            List.map (fun x : Expr => x.liftLooseBVars' 0 k) xs ++
              (y.liftLooseBVars' 0 k :: List.map Expr.bvar (List.range k).reverse) := by
          rw [List.map_append, inst_bvars, List.map_map]
          congr 1
          apply List.map_congr_left
          intro x _
          have := inst_lift_succ y k x 0
          rw [Nat.zero_add] at this
          exact this
        rw [hL]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append]
        rfl
      | _ => simp [lamsOf] at hl
    · cases h
  · cases h

/-! ## The β-step at a `CasesPair` function value, for any function term -/

/-- An η-expansion is a λ. -/
theorem etaSpine?_lam {σ : EvalEnv} {c : Name} {us : List Level} {xs : List Expr} {e : Expr}
    (h : σ.etaSpine? c us xs = some e) : ∃ n A b bi, e = .lam n A b bi := by
  unfold EvalEnv.etaSpine? at h
  split at h
  · split at h
    · rename_i ci ar hci har hlt
      obtain ⟨k, hk⟩ : ∃ k, ar - xs.length = k + 1 := ⟨ar - xs.length - 1, by omega⟩
      rw [hk] at h
      obtain ⟨ty, -, hl⟩ := Option.bind_eq_some_iff.mp h
      cases ty with
      | forallE n dom b bi =>
        simp only [lamsOf, Option.map_eq_some_iff] at hl
        obtain ⟨e', -, rfl⟩ := hl
        exact ⟨_, _, _, _, rfl⟩
      | _ => simp [lamsOf] at hl
    · cases h
  · cases h

/-- The field `beta` of `SimStepsV` at `CasesRel` on `f a`, for any function term `f` whose target
value `f''` is a `CasesPair` with the source value of `f`, at a spine `c as` with `as.length + 1`
below the arity: the target takes a `beta` step into the η-expansion (`etaSpine?_snoc`), whose
instantiation is the η-expansion of `c (as ++ [a'])` at σ of the source value `a'` of `a`. -/
theorem simV_beta_casesPair {ρ : Rho} {σ σ' : EvalEnv} {C C' : Expr → Expr → Prop}
    {c : Name} {us : List Level} {ci : ConstantInfo} {body : Expr} {iv' : InductiveVal}
    {ar : Nat} {as as' : List Expr} {f a a' A b : Expr} {n : Name} {bi : BinderInfo} {f'' v : Expr}
    (hu : σ.unfold? c = some (ci, body)) (hc : σ.casesOn? c = none)
    (hc' : σ'.casesOn? c = some iv') (har : specialArity σ' c = some ar)
    (hk : as.length + 1 < ar)
    (hlam : as.length + 1 < lamArity (Pure.instLevels ci.levelParams us body))
    (hlen : as.length = as'.length)
    (hargs : ∀ (i : Nat) x x', as[i]? = some x → as'[i]? = some x' →
      SrcEval σ' C' (ρ.sigma x) (ρ.sigma x'))
    (hlv : Expr.lam n A b bi = instLams (Pure.instLevels ci.levelParams us body) as')
    (heta : σ'.etaSpine? c us (as.map ρ.sigma) = some f'')
    (hf : SrcEval σ' C' (ρ.sigma f) f'')
    (happ : ρ.sigma (.app f a) = .app (ρ.sigma f) (ρ.sigma a))
    (hshort : ¬ ShortSpine σ' (.app (ρ.sigma f) (ρ.sigma a)))
    (ha : SrcEval σ' C' (ρ.sigma a) (ρ.sigma a'))
    (ha' : SrcEval σ' C' (ρ.sigma a') (ρ.sigma a'))
    (hsig : ρ.sigma (mkAppN (.const c us) (as ++ [a']).toArray) =
      mkAppN (.const c us) ((as ++ [a']).map ρ.sigma).toArray)
    (hv : SrcEval σ C (b.instantiate1' a') v) :
    SimV ρ σ' C' (CasesRel ρ σ σ' C') (.app f a) v := by
  obtain ⟨n', A', b', bi', rfl, heta'⟩ :=
    etaSpine?_snoc (y := ρ.sigma a') har (by simpa using hk) heta
  have hsnoc : instLams (Pure.instLevels ci.levelParams us body) (as' ++ [a']) =
      b.instantiate1' a' := by
    rw [instLams_snoc, ← hlv]
  have hlt : (as' ++ [a']).length < lamArity (Pure.instLevels ci.levelParams us body) := by
    simp only [List.length_append, List.length_singleton, ← hlen]; exact hlam
  obtain ⟨n₁, A₁, b₁, bi₁, hl⟩ := instLams_lam _ _ hlt
  rw [hsnoc] at hl
  rw [hl] at hv
  have hv' := srcEval_lam_inv' hv
  obtain ⟨n₂, A₂, b₂, bi₂, hl₂⟩ := etaSpine?_lam heta'
  refine ⟨b'.instantiate1' (ρ.sigma a'), ?_, .inr ⟨c, us, ci, body, iv', ar, as ++ [a'],
    as' ++ [a'], hu, hc, hc', har, by simpa using hk, by simpa using hlam, by simp [hlen], ?_, hsig,
    ?_, by rw [List.map_append]; exact heta'⟩⟩
  · rw [happ]
    refine SrcEval.beta hshort hf ha ?_
    rw [hl₂]
    exact .atom trivial
  · intro i x x' hx hx'
    by_cases hi : i < as.length
    · rw [List.getElem?_append_left hi] at hx
      rw [List.getElem?_append_left (hlen ▸ hi)] at hx'
      exact hargs i x x' hx hx'
    · have hi' : as'.length ≤ i := hlen ▸ Nat.le_of_not_lt hi
      rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hx
      rw [List.getElem?_append_right hi'] at hx'
      have h1 : i - as.length = 0 := by
        rcases Nat.eq_zero_or_pos (i - as.length) with h | h
        · exact h
        · rw [List.getElem?_eq_none (by simp; omega)] at hx
          cases hx
      rw [h1] at hx
      rw [← hlen, h1] at hx'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hx'
      subst hx hx'
      exact ha'
  · rw [hv', hsnoc, hl]

/-! ## Inversions of applications with a λ head, constructor spines and type formers -/

/-- An application whose head is not a constant, and whose function has the λ `lam n A b bi` as
its only value, evaluates by `beta`. -/
theorem srcEval_app_inv {σ : EvalEnv} {C : Expr → Expr → Prop} {F a w : Expr} {n : Name}
    {A b : Expr} {bi : BinderInfo}
    (hhead : ∀ c us, F.getAppFn ≠ .const c us)
    (hF : ∀ F', SrcEval σ C F F' → F' = .lam n A b bi) (h : SrcEval σ C (.app F a) w) :
    ∃ a', SrcEval σ C a a' ∧ SrcEval σ C (b.instantiate1' a') w := by
  have hspine : ∀ {c us} {as : List Expr}, mkAppN (.const c us) as.toArray = .app F a → False := by
    intro c us as hx
    have := congrArg Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const] at this
    exact hhead c us this.symm
  generalize hx : Expr.app F a = x at h
  cases h with
  | beta hs hf ha hb =>
    injection hx with h1 h2
    subst h1 h2
    have := hF _ hf
    injection this with _ _ h3 _
    subst h3
    exact ⟨_, ha, hb⟩
  | appCong hs hf hbc =>
    injection hx with h1 h2
    subst h1 h2
    rw [hF _ hf] at hbc
    exact absurd trivial hbc
  | deltaRec => exact (hspine hx.symm).elim
  | eta => exact (hspine hx.symm).elim
  | ctor => exact (hspine hx.symm).elim
  | casesIota => exact (hspine hx.symm).elim
  | casesLitZero => exact (hspine hx.symm).elim
  | casesLitSucc => exact (hspine hx.symm).elim
  | casesProof => exact (hspine hx.symm).elim
  | quotMk => exact (hspine hx.symm).elim
  | quotLift => exact (hspine hx.symm).elim
  | recIota => exact (hspine hx.symm).elim
  | recIotaMut => exact (hspine hx.symm).elim
  | recIotaNested => exact (hspine hx.symm).elim
  | delta => cases hx
  | constAtom => cases hx
  | zeta => cases hx
  | lit => cases hx
  | proj => cases hx
  | projProp => cases hx
  | mdata => cases hx
  | atom ha => subst hx; exact ha.elim

/-- A saturated constructor spine evaluates by `ctor` only. -/
theorem srcEval_ctorSpine_inv {σ : EvalEnv} {C : Expr → Expr → Prop} {c : Name} {us : List Level}
    {cv : ConstructorVal} {as : List Expr} {w : Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hco : σ.casesOn? c = none)
    (hlen : as.length = cv.numParams + cv.numFields)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) w) :
    ∃ vs : List Expr, as.length = vs.length ∧
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) ∧
      w = mkAppN (.const c us) vs.toArray := by
  have har : specialArity σ c = some (cv.numParams + cv.numFields) := by
    unfold specialArity; rw [hc]
  generalize hx : mkAppN (.const c us) as.toArray = x at h
  cases h with
  | ctor h1 h2 h3 has =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' hx
    exact ⟨_, h3, has, rfl⟩
  | beta hs => exact absurd (SimCases.shortSpine_of hx.symm har (Nat.le_of_eq hlen)) hs
  | appCong hs => exact absurd (SimCases.shortSpine_of hx.symm har (Nat.le_of_eq hlen)) hs
  | eta h1 =>
    obtain ⟨rfl, -, rfl⟩ := mkAppN_const_inj' hx
    obtain ⟨ar, har', hlt⟩ := SimCases.etaSpine?_lt h1
    rw [har] at har'; cases har'; omega
  | deltaRec h1 h2 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1; cases h2
  | casesIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | quotMk h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | quotLift h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | recIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | recIotaMut h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | recIotaNested h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | delta h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as' := []) hx
    unfold EvalEnv.unfold? at h1; rw [hc] at h1; cases h1
  | constAtom h1 =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' (as' := []) hx
    exact ⟨[], rfl, fun _ _ _ h => by simp at h, rfl⟩
  | zeta => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | lit => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | proj => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | projProp => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | mdata => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | atom ha =>
    subst hx
    exfalso
    rw [mkAppN_toArray] at ha
    induction as using List.reverseRecOn with
    | nil => simp [SrcAtom] at ha
    | append_singleton as a _ => simp [List.foldl_append, SrcAtom] at ha

/-- An inductive type former that is not a recognized `casesOn` evaluates only to itself. -/
theorem srcEval_indConst_inv {σ : EvalEnv} {C : Expr → Expr → Prop} {c : Name}
    {us : List Level} {iv : InductiveVal} {w : Expr}
    (hc : findDecl σ.decls c = some (.inductInfo iv)) (hco : σ.casesOn? c = none)
    (h : SrcEval σ C (.const c us) w) : w = .const c us := by
  have hu : σ.unfold? c = none := by unfold EvalEnv.unfold?; rw [hc]
  have hsa : specialArity σ c = none := by unfold specialArity; rw [hc]; simp [hco]
  generalize hx : Expr.const c us = x at h
  cases h with
  | constAtom => cases hx; rfl
  | delta h1 => cases hx; rw [hu] at h1; cases h1
  | eta h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx
    rw [etaSpine?_none hsa] at h1; cases h1
  | deltaRec h1 h2 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx
    rw [hc] at h1; cases h1; cases h2
  | ctor h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx; rw [hc] at h1; cases h1
  | casesIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx; rw [hco] at h1; cases h1
  | casesLitZero h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx; rw [hco] at h1; cases h1
  | casesLitSucc h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx; rw [hco] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx; rw [hco] at h1; cases h1
  | quotMk h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx; rw [hc] at h1; cases h1
  | quotLift h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx; rw [hc] at h1; cases h1
  | recIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx; rw [hc] at h1; cases h1
  | recIotaMut h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx; rw [hc] at h1; cases h1
  | recIotaNested h1 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' (as := []) hx; rw [hc] at h1; cases h1
  | beta => cases hx
  | appCong => cases hx
  | zeta => cases hx
  | lit => cases hx
  | proj => cases hx
  | projProp => cases hx
  | mdata => cases hx
  | atom ha => subst hx; exact ha.elim

end EraseProof.Nest
