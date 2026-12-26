import LcnfProof.Init.FunAppN

/-!
# The spine of a result whose head is a constant

`LRel.appN` (`Init/CloRel.lean`) reads the evaluation of `f x₁ … xₖ` through the values of its
prefixes (`SpineEval`). `spineEval_of_eval` (`Init/FunAppN.lean`) gives it when the head of `f` is
not a constant. A result (`SimIota.Res`) whose head is a constant is an atom spine, a saturated
constructor spine or a `Quot.mk` spine (`res_const_head`); applied to further arguments such a
spine has no rule of its own (`srcEval_app_long`: no δ, no arity left, no ι), so the application
evaluates by `beta` or `appCong` through the value of its function part, as for a head that is not
a constant.

* `spineEval_of_eval_const`: the decomposition for a result with a constant head;
* `spineEval_of_eval_res`: the decomposition for every result.

Counterpart: MetaRocq's inversion of the evaluation of an application spine into the evaluations of
its prefixes (MetaRocq's `eval_mkApps_inv`, `PCUIC/PCUICWcbvEval.v`; the name is not checked against a
MetaRocq checkout); CertiRocq has none (its λANF applications take all arguments at once).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.FunSpineC

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunAppN

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-! ## Heads without a rule of their own -/

/-- The head `c` of a spine with `k` arguments has no rule of its own: an atom, or a constructor
or `Quot.mk` with fewer arguments in its arity than `k`. -/
def LongHead (σ : EvalEnv) (c : Name) (k : Nat) : Prop :=
  σ.isAtom c = true ∨
    (((∃ cv, findDecl σ.decls c = some (.ctorInfo cv)) ∨
      (∃ qv, findDecl σ.decls c = some (.quotInfo qv) ∧ qv.kind = .ctor)) ∧
      ∃ ar, specialArity σ c = some ar ∧ ar < k)

theorem isAtom_own {c : Name} {ci : ConstantInfo} (ha : σ.isAtom c = true)
    (hc : findDecl σ.decls c = some ci) : OwnRules ci = false := by
  unfold EvalEnv.isAtom at ha
  rw [hc] at ha
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at ha
  exact ha.1.2

theorem isAtom_casesOn {c : Name} (ha : σ.isAtom c = true) : σ.casesOn? c = none := by
  unfold EvalEnv.isAtom at ha
  split at ha
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
    exact ha.1.1.2
  · cases ha

theorem LongHead.not_cases {c : Name} {k : Nat} (h : LongHead σ c k) : σ.casesOn? c = none := by
  rcases h with ha | ⟨hcq, -⟩
  · exact isAtom_casesOn ha
  · cases hco : σ.casesOn? c with
    | none => rfl
    | some iv =>
      obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
      rcases hcq with ⟨cv, hc⟩ | ⟨qv, hc, -⟩ <;> rw [hc] at hd <;> cases hd

theorem LongHead.not_own {c : Name} {k : Nat} {ci : ConstantInfo} (h : LongHead σ c k)
    (hc : findDecl σ.decls c = some ci) (ho : OwnRules ci = true)
    (hnc : ∀ cv, ci ≠ .ctorInfo cv) (hnq : ∀ qv, ci = .quotInfo qv → qv.kind ≠ .ctor) : False := by
  rcases h with ha | ⟨hcq, -⟩
  · rw [isAtom_own ha hc] at ho; cases ho
  · rcases hcq with ⟨cv, hc'⟩ | ⟨qv, hc', hk⟩
    · rw [hc] at hc'; cases hc'; exact hnc cv rfl
    · rw [hc] at hc'; cases hc'; exact hnq qv rfl hk

theorem LongHead.not_def {c : Name} {k : Nat} {ci : ConstantInfo} (h : LongHead σ c k)
    (hc : findDecl σ.decls c = some ci) (hd : ci.isDefinition = true)
    (ha : σ.isAtom c = false) : False := by
  rcases h with ha' | ⟨hcq, -⟩
  · rw [ha] at ha'; cases ha'
  · rcases hcq with ⟨cv, hc'⟩ | ⟨qv, hc', -⟩ <;> rw [hc] at hc' <;> cases hc' <;> cases hd

theorem specialArity_ctor' {c : Name} {cv : ConstructorVal}
    (h : findDecl σ.decls c = some (.ctorInfo cv)) :
    specialArity σ c = some (cv.numParams + cv.numFields) := by
  unfold specialArity; rw [h]

theorem specialArity_quotMk {c : Name} {qv : QuotVal} (h : findDecl σ.decls c = some (.quotInfo qv))
    (hk : qv.kind = .ctor) : specialArity σ c = some 3 := by
  unfold specialArity; rw [h]; simp [quotEvalArity, hk]

theorem LongHead.arity {c : Name} {k ar : Nat} (h : LongHead σ c k)
    (har : specialArity σ c = some ar) : ar < k := by
  rcases h with ha | ⟨-, ar', har', hlt⟩
  · rw [(SimIota.isAtom_spec ha).2] at har; cases har
  · rw [har] at har'; cases har'; exact hlt

/-- **An application whose head has no rule of its own evaluates through a value of its function
part** (rules `beta` and `appCong`), as `srcEval_app_split` for a head that is not a constant. -/
theorem srcEval_app_long {F x v : Expr} {c : Name} {us : List Level}
    (hfn : (Expr.app F x).getAppFn = .const c us)
    (hl : LongHead σ c (Expr.app F x).getAppNumArgs) (h : SrcEval σ C (.app F x) v) :
    ∃ g, SrcEval σ C F g ∧ SrcEval σ C (.app g x) v ∧ ∃ a', SrcEval σ C x a' := by
  have hno : ∀ {c' : Name} {us' : List Level} {as : List Expr},
      Expr.app F x = mkAppN (.const c' us') as.toArray → c' = c ∧ LongHead σ c as.length := by
    intro c' us' as hx
    have h1 := congrArg Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const, hfn] at h1
    cases h1
    refine ⟨rfl, ?_⟩
    have h2 := congrArg Expr.getAppNumArgs hx
    rw [SrcDefeq.getAppNumArgs_mkAppN_const] at h2
    rw [← h2]; exact hl
  generalize hX : Expr.app F x = X at h
  cases h with
  | beta _ hG ha hb =>
    cases hX
    refine ⟨_, hG, .beta ?_ (SrcSelf.srcEval_self hG) ha hb, _, ha⟩
    rintro ⟨c, us, ar, hfn, -, -⟩
    simp [Expr.getAppFn] at hfn
  | appCong _ hG hnb ha =>
    cases hX
    cases SimIota.res_of_eval hG with
    | mk hv _ _ =>
      exact ⟨_, hG, .appCong (not_short_app hv hnb) (SrcSelf.srcEval_self hG) hnb ha, _, ha⟩
  | atom ha => subst hX; exact ha.elim
  | zeta => cases hX
  | lit => cases hX
  | proj => cases hX
  | projProp => cases hX
  | mdata => cases hX
  | delta => cases hX
  | constAtom => cases hX
  | deltaRec h1 h2 _ h4 =>
    obtain ⟨rfl, hl'⟩ := hno hX
    exact (hl'.not_def h1 h2 h4).elim
  | eta h1 =>
    obtain ⟨rfl, hl'⟩ := hno hX
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt h1
    have := hl'.arity har
    omega
  | ctor h1 h2 =>
    obtain ⟨rfl, hl'⟩ := hno hX
    have := hl'.arity (specialArity_ctor' h1)
    omega
  | casesIota h1 => obtain ⟨rfl, hl'⟩ := hno hX; rw [hl'.not_cases] at h1; cases h1
  | casesLitZero h1 => obtain ⟨rfl, hl'⟩ := hno hX; rw [hl'.not_cases] at h1; cases h1
  | casesLitSucc h1 => obtain ⟨rfl, hl'⟩ := hno hX; rw [hl'.not_cases] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, hl'⟩ := hno hX; rw [hl'.not_cases] at h1; cases h1
  | quotMk h1 h2 =>
    obtain ⟨rfl, hl'⟩ := hno hX
    have := hl'.arity (specialArity_quotMk h1 h2)
    simp at this
  | quotLift h1 h2 =>
    obtain ⟨rfl, hl'⟩ := hno hX
    exact (hl'.not_own h1 (by simp [OwnRules, h2]) (fun _ h => by cases h)
      (fun qv h => by cases h; rw [h2]; intro h; cases h)).elim
  | recIota h1 =>
    obtain ⟨rfl, hl'⟩ := hno hX
    exact (hl'.not_own h1 rfl (fun _ h => by cases h) (fun _ h => by cases h)).elim
  | recIotaMut h1 =>
    obtain ⟨rfl, hl'⟩ := hno hX
    exact (hl'.not_own h1 rfl (fun _ h => by cases h) (fun _ h => by cases h)).elim
  | recIotaNested h1 =>
    obtain ⟨rfl, hl'⟩ := hno hX
    exact (hl'.not_own h1 rfl (fun _ h => by cases h) (fun _ h => by cases h)).elim

/-! ## Results with a constant head -/

/-- **A result whose head is a constant** is an atom spine, or a constructor spine with as many
arguments as its arity, or a `Quot.mk` spine with its three arguments. -/
theorem res_const_head {f : Expr} {c : Name} {us : List Level} (hf : SimIota.Res σ C f)
    (hc : f.getAppFn = .const c us) :
    σ.isAtom c = true ∨ ∃ fs : List Expr, f = mkAppN (.const c us) fs.toArray ∧
      ((∃ cv, findDecl σ.decls c = some (.ctorInfo cv) ∧ fs.length = cv.numParams + cv.numFields) ∨
        (∃ qv, findDecl σ.decls c = some (.quotInfo qv) ∧ qv.kind = .ctor ∧ fs.length = 3)) := by
  cases hf with
  | mk hv _ _ =>
    cases hv with
    | lam => simp [Expr.getAppFn] at hc
    | sort => simp [Expr.getAppFn] at hc
    | forallE => simp [Expr.getAppFn] at hc
    | lit => simp [Expr.getAppFn] at hc
    | spine h =>
      obtain ⟨c', us', h1, h2⟩ := atomSpine_head h
      rw [hc] at h1; cases h1
      exact .inl h2
    | propProj h =>
      obtain ⟨S, i, y, h1⟩ := propProj_head h
      rw [hc] at h1; cases h1
    | ctor h1 h2 =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at hc
      cases hc
      exact .inr ⟨_, rfl, .inl ⟨_, h1, h2⟩⟩
    | quotMk h1 h2 _ =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at hc
      cases hc
      exact .inr ⟨_, rfl, .inr ⟨_, h1, h2, rfl⟩⟩

/-- The head of a result with a constant head, applied to one more argument than the prefix
`xs`, has no rule of its own. -/
theorem longHead_of_res {f : Expr} {c : Name} {us : List Level} (hf : SimIota.Res σ C f)
    (hc : f.getAppFn = .const c us) (xs : List Expr) (x : Expr) :
    LongHead σ c (Expr.app (xs.foldl .app f) x).getAppNumArgs := by
  rcases res_const_head hf hc with ha | ⟨fs, rfl, hcq⟩
  · exact .inl ha
  · have hn : (Expr.app (xs.foldl .app (mkAppN (.const c us) fs.toArray)) x).getAppNumArgs =
        fs.length + xs.length + 1 := by
      rw [mkAppN_eq_foldl, ← List.foldl_append,
        show Expr.app ((fs ++ xs).foldl .app (.const c us)) x = (fs ++ xs ++ [x]).foldl .app
          (.const c us) by simp, ← mkAppN_eq_foldl, SrcDefeq.getAppNumArgs_mkAppN_const]
      simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hn]
    refine .inr ⟨?_, ?_⟩
    · rcases hcq with ⟨cv, h1, -⟩ | ⟨qv, h1, h2, -⟩
      · exact .inl ⟨cv, h1⟩
      · exact .inr ⟨qv, h1, h2⟩
    · rcases hcq with ⟨cv, h1, h2⟩ | ⟨qv, h1, h2, h3⟩
      · exact ⟨_, specialArity_ctor' h1, by omega⟩
      · exact ⟨3, specialArity_quotMk h1 h2, by omega⟩

/-- **The constant-headed spine decomposition**: the evaluation of `f x₁ … xₖ`, `f` a result
whose head is a constant, goes through the values of its prefixes, and its arguments evaluate. -/
theorem spineEval_of_eval_const' {f : Expr} {c : Name} {us : List Level}
    (hf : SimIota.Res σ C f) (hc : f.getAppFn = .const c us) :
    ∀ (xs : List Expr) (v : Expr), SrcEval σ C (xs.foldl .app f) v →
      SpineEval σ C f xs v ∧ ∀ x ∈ xs, ∃ a', SrcEval σ C x a' := by
  have hfix : SimIota.Fixed σ C f := by cases hf with | mk _ h _ => exact h
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro v h
    rw [hfix v h]
    exact ⟨.nil, by simp⟩
  | append_singleton xs x ih =>
    intro v h
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    have hfn : (Expr.app (xs.foldl .app f) x).getAppFn = .const c us := by
      show (xs.foldl .app f).getAppFn = _
      rw [foldl_app_getAppFn]; exact hc
    obtain ⟨g, hg, hgx, a', ha⟩ := srcEval_app_long hfn (longHead_of_res hf hc xs x) h
    obtain ⟨hs, hargs⟩ := ih g hg
    refine ⟨spineEval_snoc hs hgx (SimIota.res_of_eval hgx), ?_⟩
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hargs y hy
    · simp only [List.mem_singleton] at hy
      subst hy
      exact ⟨_, ha⟩

/-- **`spineEval_of_eval_const`**. -/
theorem spineEval_of_eval_const {f : Expr} {c : Name} {us : List Level}
    (hf : SimIota.Res σ C f) (hc : f.getAppFn = .const c us) (xs : List Expr) (v : Expr)
    (h : SrcEval σ C (xs.foldl .app f) v) : SpineEval σ C f xs v :=
  (spineEval_of_eval_const' hf hc xs v h).1

/-- **The spine decomposition for every result**: a constant head by `spineEval_of_eval_const'`,
another head by `spineEval_of_eval`. -/
theorem spineEval_of_eval_res {f : Expr} (hf : SimIota.Res σ C f) (xs : List Expr) (v : Expr)
    (h : SrcEval σ C (xs.foldl .app f) v) :
    SpineEval σ C f xs v ∧ ∀ x ∈ xs, ∃ a', SrcEval σ C x a' := by
  by_cases hc : ∃ c us, f.getAppFn = .const c us
  · obtain ⟨c, us, hc⟩ := hc
    exact spineEval_of_eval_const' hf hc xs v h
  · have hfix : SimIota.Fixed σ C f := by cases hf with | mk _ h _ => exact h
    exact spineEval_of_eval hfix (fun c us he => hc ⟨c, us, he⟩) xs v h

end LcnfProof.Init.FunSpineC
