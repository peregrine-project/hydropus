import LcnfProof.Nest.Eval

/-!
# The head and the arguments of a constant spine

For a constant `c.{us}` applied to a list `as` of arguments, the head of the application is `c.{us}`
(`getAppFn_mkAppN_const'`) and its arguments are `as` (`argsOf_mkAppN_const`).
-/

open Lean Erasure

namespace EraseProof.Nest

theorem getAppFn_mkAppN_const' (c : Name) (us : List Level) :
    ∀ as : List Expr, (mkAppN (.const c us) as.toArray).getAppFn = .const c us := by
  intro as
  rw [mkAppN_toArray]
  suffices ∀ (f : Expr) (as : List Expr), (as.foldl .app f).getAppFn = f.getAppFn from this _ as
  intro f as
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => rw [List.foldl_cons, ih]; rfl

theorem argsOf_mkAppN_const (c : Name) (us : List Level) :
    ∀ as : List Expr, argsOf (mkAppN (.const c us) as.toArray) = as := by
  intro as
  rw [mkAppN_toArray]
  suffices ∀ (f : Expr) (as : List Expr), argsOf (as.foldl .app f) = argsOf f ++ as from
    by rw [this]; rfl
  intro f as
  induction as generalizing f with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih]
    show Steps.spineArgs f ++ [a] ++ as = _
    simp

theorem mkAppN_const_inj' {c c' : Name} {us us' : List Level} {as as' : List Expr}
    (h : mkAppN (.const c us) as.toArray = mkAppN (.const c' us') as'.toArray) :
    c = c' ∧ us = us' ∧ as = as' := by
  have h1 := congrArg Expr.getAppFn h
  have h2 := congrArg argsOf h
  rw [getAppFn_mkAppN_const', getAppFn_mkAppN_const'] at h1
  rw [argsOf_mkAppN_const, argsOf_mkAppN_const] at h2
  cases h1
  exact ⟨rfl, rfl, h2⟩

theorem mkAppN_const_app {c : Name} {us : List Level} {as : List Expr} (h : as ≠ []) :
    ∃ f a, mkAppN (.const c us) as.toArray = .app f a := by
  rcases List.eq_nil_or_concat as with rfl | ⟨L, b, rfl⟩
  · exact absurd rfl h
  · exact ⟨mkAppN (.const c us) L.toArray, b, by
      rw [mkAppN_toArray, mkAppN_toArray, List.concat_eq_append, List.foldl_append]; rfl⟩

theorem srcEval_mutualRec_stuck {σ : EvalEnv} {C : Expr → Expr → Prop} {r : Name}
    {rv : RecursorVal} {us : List Level} {args : List Expr} {w : Expr}
    (hr : findDecl σ.decls r = some (.recInfo rv)) (hall : ∀ T, rv.all ≠ [T])
    (hmut : ∀ T ∈ rv.all, r ≠ mkRecName T)
    (hnest : ∀ T₀ Ts iv₀, rv.all = T₀ :: Ts → σ.indOf? T₀ = some iv₀ → iv₀.numNested = 0)
    (hc : σ.casesOn? r = none)
    (hlen : args.length = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) :
    ¬ SrcEval σ C (mkAppN (.const r us) args.toArray) w := by
  intro h
  have hne : args ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
  obtain ⟨f0, a0, happ⟩ := mkAppN_const_app (c := r) (us := us) hne
  have hshort : ShortSpine σ (mkAppN (.const r us) args.toArray) := by
    refine ⟨r, us, rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1,
      getAppFn_mkAppN_const' r us args, ?_, ?_⟩
    · simp only [specialArity, hr]
    · rw [getAppNumArgs_eq, argsOf_mkAppN_const, hlen]
  generalize hx : mkAppN (.const r us) args.toArray = x at h hshort
  cases h with
  | beta hs => exact hs hshort
  | appCong hs => exact hs hshort
  | zeta => rw [happ] at hx; cases hx
  | delta => rw [happ] at hx; cases hx
  | constAtom => rw [happ] at hx; cases hx
  | lit => rw [happ] at hx; cases hx
  | proj => rw [happ] at hx; cases hx
  | projProp => rw [happ] at hx; cases hx
  | mdata => rw [happ] at hx; cases hx
  | atom ha => subst hx; rw [happ] at ha; exact ha
  | deltaRec h1 h2 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hr] at h1; cases h1; cases h2
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' hx
    unfold EvalEnv.etaSpine? at he
    simp only [hr, specialArity] at he
    split at he
    · omega
    · cases he
  | ctor h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hr] at h1; cases h1
  | casesIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | quotMk h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hr] at h1; cases h1
  | quotLift h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hr] at h1; cases h1
  | recIota h1 h2 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hr] at h1; cases h1
    exact hall _ h2
  | recIotaMut h1 h2 h3 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hr] at h1; cases h1
    exact hmut _ h2 h3
  | recIotaNested h1 h2 h3 h4 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hr] at h1; cases h1
    exact h4 (hnest _ _ _ h2 h3)

/-! ## Inversion on constants and constructor spines -/

/-- A constant without δ, constructor, `casesOn` or η rule evaluates only to itself. -/
theorem srcEval_const_inv {σ : EvalEnv} {C : Expr → Expr → Prop} {c : Name} {us : List Level}
    {v : Expr} (h : SrcEval σ C (.const c us) v) (hu : σ.unfold? c = none)
    (hd : (findDecl σ.decls c).all (fun ci => !ci.isDefinition && !ci.isCtor) = true)
    (he : σ.etaSpine? c us [] = none) (hc : σ.casesOn? c = none) : v = .const c us := by
  have hnil : ∀ {c' : Name} {us' : List Level} {as : List Expr},
      Expr.const c us = mkAppN (.const c' us') as.toArray → c' = c ∧ us' = us ∧ as = [] := by
    intro c' us' as hx
    have := mkAppN_const_inj' (c := c) (us := us) (as := []) (c' := c') (us' := us') (as' := as) hx
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
  generalize hx : Expr.const c us = x at h
  cases h with
  | beta => cases hx
  | zeta => cases hx
  | appCong => cases hx
  | lit => cases hx
  | proj => cases hx
  | projProp => cases hx
  | mdata => cases hx
  | atom ha => subst hx; exact ha.elim
  | delta h1 => cases hx; rw [hu] at h1; cases h1
  | constAtom => cases hx; rfl
  | deltaRec h1 h2 =>
    obtain ⟨rfl, -, -⟩ := hnil hx
    rw [h1] at hd; simp [h2] at hd
  | eta h1 => obtain ⟨rfl, rfl, rfl⟩ := hnil hx; rw [he] at h1; cases h1
  | ctor h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [h1] at hd; simp [ConstantInfo.isCtor] at hd
  | casesIota h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | quotMk => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | quotLift => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIota => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIotaMut => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIotaNested => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3

/-- A saturated constructor spine with arguments evaluates only by `ctor`. -/
theorem srcEval_ctor_inv {σ : EvalEnv} {C : Expr → Expr → Prop} {c : Name} {us : List Level}
    {as : List Expr} {v : Expr} {cv : ConstructorVal}
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v)
    (hcv : findDecl σ.decls c = some (.ctorInfo cv)) (hlen : as.length = cv.numParams + cv.numFields)
    (hne : as ≠ []) (hc : σ.casesOn? c = none) :
    ∃ vs : List Expr, v = mkAppN (.const c us) vs.toArray ∧ as.length = vs.length ∧
      ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ C a w := by
  obtain ⟨f0, a0, happ⟩ := mkAppN_const_app (c := c) (us := us) hne
  have hshort : ShortSpine σ (mkAppN (.const c us) as.toArray) := by
    refine ⟨c, us, cv.numParams + cv.numFields, getAppFn_mkAppN_const' c us as, ?_, ?_⟩
    · simp only [specialArity, hcv]
    · rw [getAppNumArgs_eq, argsOf_mkAppN_const, hlen]
  generalize hx : mkAppN (.const c us) as.toArray = x at h hshort
  cases h with
  | beta hs => exact (hs hshort).elim
  | appCong hs => exact (hs hshort).elim
  | zeta => rw [happ] at hx; cases hx
  | delta => rw [happ] at hx; cases hx
  | constAtom => rw [happ] at hx; cases hx
  | lit => rw [happ] at hx; cases hx
  | proj => rw [happ] at hx; cases hx
  | projProp => rw [happ] at hx; cases hx
  | mdata => rw [happ] at hx; cases hx
  | atom ha => subst hx; rw [happ] at ha; exact ha.elim
  | deltaRec h1 h2 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hcv] at h1; cases h1; cases h2
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' hx
    unfold EvalEnv.etaSpine? at he
    simp only [hcv, specialArity] at he
    split at he
    · omega
    · cases he
  | ctor h1 h2 h3 h4 =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' hx
    exact ⟨_, rfl, h3, h4⟩
  | casesIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | quotMk h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hcv] at h1; cases h1
  | quotLift h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hcv] at h1; cases h1
  | recIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hcv] at h1; cases h1
  | recIotaMut h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hcv] at h1; cases h1
  | recIotaNested h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hcv] at h1; cases h1

/-! ## More inversion lemmas -/

section Inv

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem mkAppN_const_ne {c : Name} {us : List Level} {as : List Expr} {x : Expr}
    (hx : ∀ c us, x.getAppFn ≠ .const c us) : mkAppN (.const c us) as.toArray ≠ x := by
  intro h
  have := congrArg Expr.getAppFn h
  rw [getAppFn_mkAppN_const'] at this
  exact hx c us this.symm

/-- A λ evaluates only to itself. -/
theorem srcEval_lam_inv {e v : Expr} (he : e.isLambda = true) (h : SrcEval σ C e v) : v = e := by
  cases e with
  | lam n A b bi =>
    have hn : ∀ c us, (Expr.lam n A b bi).getAppFn ≠ .const c us := fun _ _ h => by cases h
    generalize hx : Expr.lam n A b bi = x at h hn
    cases h with
    | atom => exact hx.symm ▸ rfl
    | beta => cases hx
    | zeta => cases hx
    | appCong => cases hx
    | lit => cases hx
    | proj => cases hx
    | projProp => cases hx
    | mdata => cases hx
    | delta => cases hx
    | constAtom => cases hx
    | _ => exact absurd rfl (mkAppN_const_ne hn)
  | _ => simp [Expr.isLambda] at he

theorem unfold_some_facts {c : Name} {ci : ConstantInfo} {body : Expr}
    (hu : σ.unfold? c = some (ci, body)) :
    findDecl σ.decls c = some ci ∧ ci.isDefinition = true ∧ σ.casesOn? c = none ∧
      σ.recPre? ci = none ∧ σ.isAtom c = false := by
  unfold EvalEnv.unfold? at hu
  split at hu
  · rename_i ci' v hci
    split at hu
    · cases hu
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, -⟩ := hu
      simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none, ne_eq, not_not] at hn
      refine ⟨hci, rfl, hn.1.2, hn.2, ?_⟩
      unfold EvalEnv.isAtom
      rw [hci]
      have : (σ.unfold? c).isNone = false := by
        unfold EvalEnv.unfold?
        rw [hci]
        simp [hn.1.1, hn.1.2, hn.2]
      simp [this]
  · cases hu

/-- A δ-constant without arity evaluates through its body. -/
theorem srcEval_delta_inv {c : Name} {us : List Level} {ci : ConstantInfo} {body v : Expr}
    (hu : σ.unfold? c = some (ci, body)) (ha : specialArity σ c = none)
    (h : SrcEval σ C (.const c us) v) : SrcEval σ C (Pure.instLevels ci.levelParams us body) v := by
  obtain ⟨hf, hd, hc, -, hat⟩ := unfold_some_facts hu
  have hnil : ∀ {c' : Name} {us' : List Level} {as : List Expr},
      Expr.const c us = mkAppN (.const c' us') as.toArray → c' = c ∧ us' = us ∧ as = [] := by
    intro c' us' as hx
    have := mkAppN_const_inj' (c := c) (us := us) (as := []) (c' := c') (us' := us') (as' := as) hx
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
  generalize hx : Expr.const c us = x at h
  cases h with
  | delta h1 h2 => cases hx; rw [hu] at h1; cases h1; exact h2
  | constAtom h1 => cases hx; rw [hat] at h1; cases h1
  | atom ha' => subst hx; exact ha'.elim
  | beta => cases hx
  | zeta => cases hx
  | appCong => cases hx
  | lit => cases hx
  | proj => cases hx
  | projProp => cases hx
  | mdata => cases hx
  | deltaRec _ _ _ _ _ _ h7 h8 =>
    obtain ⟨-, -, rfl⟩ := hnil hx; simp at h8; omega
  | eta h1 =>
    obtain ⟨rfl, rfl, rfl⟩ := hnil hx
    unfold EvalEnv.etaSpine? at h1
    rw [ha] at h1
    generalize findDecl σ.decls _ = o at h1
    cases o <;> simp at h1
  | ctor h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hf] at h1; cases h1; cases hd
  | casesIota h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | quotMk => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | quotLift => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIota => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIotaMut => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIotaNested => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3

/-- An application headed by a δ-constant without arity evaluates by β or by congruence. -/
theorem srcEval_app_def_inv {f a w : Expr} {c : Name} {us : List Level} {ci : ConstantInfo}
    {body : Expr} (hfn : (Expr.app f a).getAppFn = .const c us)
    (hu : σ.unfold? c = some (ci, body)) (ha : specialArity σ c = none)
    (h : SrcEval σ C (.app f a) w) :
    (∃ n A b bi a', SrcEval σ C f (.lam n A b bi) ∧ SrcEval σ C a a' ∧
      SrcEval σ C (b.instantiate1' a') w) ∨
    (∃ f' a', w = .app f' a' ∧ SrcEval σ C f f' ∧ ¬ BlocksCong σ f' ∧ SrcEval σ C a a') := by
  obtain ⟨hf, hd, hc, hpre, -⟩ := unfold_some_facts hu
  have hhead : ∀ {c' : Name} {us' : List Level} {as : List Expr},
      Expr.app f a = mkAppN (.const c' us') as.toArray → c' = c := by
    intro c' us' as hx
    have := congrArg Expr.getAppFn hx
    rw [getAppFn_mkAppN_const', hfn] at this
    cases this; rfl
  generalize hx : Expr.app f a = x at h hfn
  cases h with
  | beta _ h1 h2 h3 => cases hx; exact .inl ⟨_, _, _, _, _, h1, h2, h3⟩
  | appCong _ h1 h2 h3 => cases hx; exact .inr ⟨_, _, rfl, h1, h2, h3⟩
  | atom ha' => subst hx; exact ha'.elim
  | zeta => cases hx
  | lit => cases hx
  | proj => cases hx
  | projProp => cases hx
  | mdata => cases hx
  | delta => cases hx
  | constAtom => cases hx
  | deltaRec h1 _ _ _ _ h6 =>
    have := hhead hx; subst this
    rw [hf] at h1; cases h1; rw [hpre] at h6; cases h6
  | eta h1 =>
    have := hhead hx; subst this
    unfold EvalEnv.etaSpine? at h1
    rw [ha] at h1
    split at h1 <;> simp_all
  | ctor h1 => have := hhead hx; subst this; rw [hf] at h1; cases h1; cases hd
  | casesIota h1 => have := hhead hx; subst this; rw [hc] at h1; cases h1
  | casesLitZero h1 => have := hhead hx; subst this; rw [hc] at h1; cases h1
  | casesLitSucc h1 => have := hhead hx; subst this; rw [hc] at h1; cases h1
  | casesProof h1 => have := hhead hx; subst this; rw [hc] at h1; cases h1
  | quotMk h1 => have := hhead hx; subst this; rw [hf] at h1; cases h1; cases hd
  | quotLift h1 => have := hhead hx; subst this; rw [hf] at h1; cases h1; cases hd
  | recIota h1 => have := hhead hx; subst this; rw [hf] at h1; cases h1; cases hd
  | recIotaMut h1 => have := hhead hx; subst this; rw [hf] at h1; cases h1; cases hd
  | recIotaNested h1 => have := hhead hx; subst this; rw [hf] at h1; cases h1; cases hd

/-- An unsaturated recursor spine with arguments evaluates only by η. -/
theorem srcEval_shortRec_inv {r : Name} {rv : RecursorVal} {us : List Level} {args : List Expr}
    {w : Expr} (hr : findDecl σ.decls r = some (.recInfo rv)) (hc : σ.casesOn? r = none)
    (hne : args ≠ [])
    (hlt : args.length < rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)
    (h : SrcEval σ C (mkAppN (.const r us) args.toArray) w) : σ.etaSpine? r us args = some w := by
  obtain ⟨f0, a0, happ⟩ := mkAppN_const_app (c := r) (us := us) hne
  have hshort : ShortSpine σ (mkAppN (.const r us) args.toArray) := by
    refine ⟨r, us, rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1,
      getAppFn_mkAppN_const' r us args, ?_, ?_⟩
    · simp only [specialArity, hr]
    · rw [getAppNumArgs_eq, argsOf_mkAppN_const]; omega
  generalize hx : mkAppN (.const r us) args.toArray = x at h hshort
  cases h with
  | beta hs => exact (hs hshort).elim
  | appCong hs => exact (hs hshort).elim
  | zeta => rw [happ] at hx; cases hx
  | delta => rw [happ] at hx; cases hx
  | constAtom => rw [happ] at hx; cases hx
  | lit => rw [happ] at hx; cases hx
  | proj => rw [happ] at hx; cases hx
  | projProp => rw [happ] at hx; cases hx
  | mdata => rw [happ] at hx; cases hx
  | atom ha => subst hx; rw [happ] at ha; exact ha.elim
  | eta he => obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' hx; exact he
  | deltaRec h1 h2 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hr] at h1; cases h1; cases h2
  | ctor h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hr] at h1; cases h1
  | casesIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
  | quotMk h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hr] at h1; cases h1
  | quotLift h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hr] at h1; cases h1
  | recIota h1 _ _ _ _ _ _ h8 h9 h10 =>
    obtain ⟨rfl, -, rfl⟩ := mkAppN_const_inj' hx
    rw [hr] at h1; cases h1
    simp only [List.length_append, List.length_singleton] at hlt
    omega
  | recIotaMut h1 _ _ _ _ _ _ _ _ _ _ _ h13 h14 h15 =>
    obtain ⟨rfl, -, rfl⟩ := mkAppN_const_inj' hx
    rw [hr] at h1; cases h1
    simp only [List.length_append, List.length_singleton] at hlt
    omega
  | recIotaNested h1 _ _ _ _ _ _ _ _ _ _ _ h13 h14 h15 =>
    obtain ⟨rfl, -, rfl⟩ := mkAppN_const_inj' hx
    rw [hr] at h1; cases h1
    simp only [List.length_append, List.length_singleton] at hlt
    omega

/-- A constructor without parameters and fields evaluates only to itself. -/
theorem srcEval_ctor0_inv {c : Name} {us : List Level} {cv : ConstructorVal} {v : Expr}
    (hcv : findDecl σ.decls c = some (.ctorInfo cv)) (h0 : cv.numParams + cv.numFields = 0)
    (hc : σ.casesOn? c = none) (h : SrcEval σ C (.const c us) v) : v = .const c us := by
  have hu : σ.unfold? c = none := by unfold EvalEnv.unfold?; rw [hcv]
  have hat : σ.isAtom c = false := by unfold EvalEnv.isAtom; rw [hcv]; simp [OwnRules]
  have hnil : ∀ {c' : Name} {us' : List Level} {as : List Expr},
      Expr.const c us = mkAppN (.const c' us') as.toArray → c' = c ∧ us' = us ∧ as = [] := by
    intro c' us' as hx
    have := mkAppN_const_inj' (c := c) (us := us) (as := []) (c' := c') (us' := us') (as' := as) hx
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
  generalize hx : Expr.const c us = x at h
  cases h with
  | ctor h1 h2 h3 =>
    obtain ⟨rfl, rfl, rfl⟩ := hnil hx
    simp only [List.length_nil] at h3
    obtain rfl := List.eq_nil_of_length_eq_zero h3.symm
    rfl
  | delta h1 => cases hx; simp [hu] at h1
  | constAtom h1 => cases hx; simp [hat] at h1
  | atom ha' => subst hx; exact ha'.elim
  | beta => cases hx
  | zeta => cases hx
  | appCong => cases hx
  | lit => cases hx
  | proj => cases hx
  | projProp => cases hx
  | mdata => cases hx
  | deltaRec h1 h2 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hcv] at h1; cases h1; cases h2
  | eta h1 =>
    obtain ⟨rfl, rfl, rfl⟩ := hnil hx
    unfold EvalEnv.etaSpine? at h1
    simp only [hcv, specialArity, h0, List.length_nil, Nat.lt_irrefl, ite_false] at h1
    cases h1
  | casesIota h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | quotMk => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | quotLift => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIota => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIotaMut => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIotaNested => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3

end Inv

end EraseProof.Nest
