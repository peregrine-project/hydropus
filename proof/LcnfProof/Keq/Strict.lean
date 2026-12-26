import LcnfProof.Keq.SimConv

/-!
# Strict arguments discharge the premise of `let`

In A-normal form a `let` computes an argument of a call before the call: the code
`let x := g a; f x` implements the kernel term `f (g a)`. The rule `VCode.let_` asks that the let's
value `e'` terminate whenever the kernel term `e` does (under every substitution related to the
run-time environment). `StrictArg e' e` (`e'` is `e`, or an argument, transitively, of a saturated
application that call-by-value `SrcEval` evaluates by evaluating its arguments: δ of a definition,
δ through a compiled pre-definition, a constructor) gives it (`letPre_of_strict`): every
evaluation of `e` contains one of `e'` (`StrictArg.eval`), and substitution keeps the relation
(`StrictArg.substF`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- `e'` is evaluated whenever `e` is: `e` itself, or (transitively) an argument of a saturated
δ-application, a saturated application of a declaration with a compiled pre-definition, or a
saturated constructor application, the major premise of a saturated `casesOn` (an inductive not
`Nat`, sort not evidently zero), or under metadata. -/
inductive StrictArg (σ : EvalEnv) (e' : Expr) : Expr → Prop
  | refl : StrictArg σ e' e'
  | delta {a : Expr} {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
      {es : List Expr} : σ.unfold? g = some (ci, eg) →
      es.length ≤ lamArity (Pure.instLevels ci.levelParams us eg) → a ∈ es → StrictArg σ e' a →
      StrictArg σ e' (mkAppN (.const g us) es.toArray)
  | deltaRec {a : Expr} {g : Name} {us : List Level} {ci : ConstantInfo} {pre : Expr}
      {es : List Expr} : findDecl σ.decls g = some ci → ci.isDefinition = true →
      σ.casesOn? g = none → σ.isAtom g = false → σ.recPre? ci = some pre →
      es.length = lamArity pre → a ∈ es → StrictArg σ e' a →
      StrictArg σ e' (mkAppN (.const g us) es.toArray)
  | ctor {a : Expr} {c : Name} {us : List Level} {cv : ConstructorVal} {es : List Expr} :
      findDecl σ.decls c = some (.ctorInfo cv) → σ.casesOn? c = none →
      es.length = cv.numParams + cv.numFields → a ∈ es → StrictArg σ e' a →
      StrictArg σ e' (mkAppN (.const c us) es.toArray)
  | cases {a : Expr} {c : Name} {us : List Level} {dv : DefinitionVal} {iv : InductiveVal}
      {as : List Expr} : findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name ≠ ``Nat →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some a → StrictArg σ e' a →
      StrictArg σ e' (mkAppN (.const c us) as.toArray)
  | mdata {e : Expr} {m : MData} : StrictArg σ e' e → StrictArg σ e' (.mdata m e)
  /-- An argument of a spine of a constant with δ, at any number of arguments. -/
  | deltaAll {a : Expr} {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
      {es : List Expr} : σ.unfold? g = some (ci, eg) → a ∈ es → StrictArg σ e' a →
      StrictArg σ e' (mkAppN (.const g us) es.toArray)

/-- An argument evaluates if one evaluation of every argument exists pointwise. -/
theorem eval_of_mem {as vs : List Expr} (hl : as.length = vs.length)
    (hargs : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v)
    {a : Expr} (ha : a ∈ as) : ∃ v, SrcEval σ C a v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ⟨vs[i], hargs i _ _ (List.getElem?_eq_getElem hi)
    (List.getElem?_eq_getElem (by omega))⟩

/-- **Every evaluation of `e` contains an evaluation of a strict argument.** -/
theorem StrictArg.eval {e' e : Expr} (h : StrictArg σ e' e) : ∀ {v : Expr}, SrcEval σ C e v →
    ∃ v', SrcEval σ C e' v' := by
  induction h with
  | refl => exact fun h => ⟨_, h⟩
  | delta hu hl hm _ ih =>
    intro v h
    obtain ⟨vs, hvl, hargs, -⟩ := srcEval_app_delta hu _ hl _ h
    obtain ⟨va, hva⟩ := eval_of_mem hvl hargs hm
    exact ih hva
  | deltaRec hf hdef hcs hat hpre hl hm _ ih =>
    intro v h
    obtain ⟨vs, hvl, hargs, -⟩ := srcEval_app_deltaRec_inv hf hdef hcs hat hpre hl h
    obtain ⟨va, hva⟩ := eval_of_mem hvl hargs hm
    exact ih hva
  | ctor hc hcs hl hm _ ih =>
    intro v h
    obtain ⟨vs, hvl, hargs, -⟩ := srcEval_ctor_inv hc hcs hl h
    obtain ⟨va, hva⟩ := eval_of_mem hvl hargs hm
    exact ih hva
  | cases hdef hcs hlen hnat hsort hm _ ih =>
    intro v h
    obtain ⟨m, mv, -, -, -, hm', hmv, -⟩ := srcEval_cases_inv hdef hcs hlen hnat hsort h
    rw [hm] at hm'
    cases hm'
    exact ih hmv
  | mdata _ ih => exact fun h => ih (srcEval_mdata_inv h)
  | deltaAll hu hm _ ih =>
    intro v h
    obtain ⟨va, hva⟩ := srcEval_app_unfold_args hu _ _ h _ hm
    exact ih hva

/-- Substitution keeps the relation. -/
theorem StrictArg.substF (θ : List (FVarId × Expr)) (k : Nat) {e' e : Expr}
    (h : StrictArg σ e' e) : StrictArg σ (LcnfProof.Keq.substF θ k e') (LcnfProof.Keq.substF θ k e) := by
  induction h with
  | refl => exact .refl
  | delta hu hl hm _ ih =>
    rw [substF_mkAppN, substF_const]
    exact .delta hu (by simpa using hl) (List.mem_map_of_mem hm) ih
  | deltaRec hf hdef hcs hat hpre hl hm _ ih =>
    rw [substF_mkAppN, substF_const]
    exact .deltaRec hf hdef hcs hat hpre (by simpa using hl) (List.mem_map_of_mem hm) ih
  | ctor hc hcs hl hm _ ih =>
    rw [substF_mkAppN, substF_const]
    exact .ctor hc hcs (by simpa using hl) (List.mem_map_of_mem hm) ih
  | cases hdef hcs hlen hnat hsort hm _ ih =>
    rw [substF_mkAppN, substF_const]
    exact .cases hdef hcs (by simpa using hlen) hnat hsort (by rw [List.getElem?_map, hm]; rfl) ih
  | mdata _ ih =>
    simp only [LcnfProof.Keq.substF]
    exact .mdata ih
  | deltaAll hu hm _ ih =>
    rw [substF_mkAppN, substF_const]
    exact .deltaAll hu (List.mem_map_of_mem hm) ih

/-- **The premise of `VCode.let_` for a strict argument.** -/
theorem letPre_of_strict {e' e : Expr} (h : StrictArg σ e' e) :
    ∀ θ (ρ : Env) v, SubstRel σ C θ ρ → SrcEval σ C (substF θ 0 e) v →
      ∃ v', SrcEval σ C (substF θ 0 e') v' :=
  fun θ _ _ _ hev => (h.substF θ 0).eval hev

end LcnfProof.Keq
