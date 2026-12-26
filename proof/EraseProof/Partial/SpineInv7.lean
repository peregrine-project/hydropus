import EraseProof.Partial.Ctor7

/-!
# The runs of the quotient, `casesOn` and projection spines over `SrcEvalDC`

Inversion lemmas for the spine cases of the fundamental lemma that are still fields of
`FundC7Open` (`quotMk`, `quotLift`, `cases`, `casesReduced`, `proj`), in the form of
`srcEvalDC_ctor_inv7` (`Ctor7.lean`): a costed run of a spine at its head's special arity is a run
by the head's own rules or by the head rule, with the costs of the premises.

* `srcEvalDC_quot_inv7`: a quotient constant applied to as many arguments as its arity
  (`quotEvalArity`) runs by `quotMk`, by `quotLift` or by the head rule.
* `srcEvalDC_quot_over_inv7`: with an argument beyond the arity it runs by `beta`, `appCong` or the
  head rule.
* `srcEvalDC_app_inv7`: an application runs by `beta`, `appCong`, the head rule or a rule at a
  constant spine whose head has a pre-definition or a special arity.
* `srcEvalDC_cases_inv7`: a recognized `casesOn` applied to `casesArity` arguments runs by
  `casesIota`, `casesLitZero`, `casesLitSucc`, `casesProof` or the head rule.
* `srcEvalDC_proj_inv7`: a projection runs by `proj` or `projProp`, when the rule's conclusions are
  constant spines.

Counterparts: the inversions of `eval` at `tCase` and `tProj` in MetaRocq's `erases_correct`
(`MR E/ErasureCorrectness.v`, by `depelim` on the evaluation); CertiRocq has none (its source
evaluation is a function of the term's head). Rocq has no quotient rules.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop}

/-- **The runs of a quotient spine at its arity**: `quotMk` (the constructor `Quot.mk α r a`),
`quotLift` (`Quot.lift α r β f h q`) and the head rule. -/
theorem srcEvalDC_quot_inv7 {c : Name} {us : List Level} {qv : QuotVal}
    {as : List Lean.Expr} {m : Nat} {v : Lean.Expr}
    (hc : findDecl σ.decls c = some (.quotInfo qv))
    (hlen : quotEvalArity qv.kind = some as.length)
    (h : SrcEvalDC Rule σ C m (mkAppN (.const c us) as.toArray) v) :
    (qv.kind = .ctor ∧ ∃ (α r a a' : Lean.Expr) (c1 : Nat), as = [α, r, a] ∧ m = c1 + 1 ∧
      SrcEvalDC Rule σ C c1 a a' ∧ v = mkAppN (.const c us) [α, r, a'].toArray) ∨
    (qv.kind = .lift ∧ ∃ (α r β f hh q : Lean.Expr) (c1 c2 c3 : Nat) (x : Name)
      (A b : Lean.Expr) (bi : BinderInfo) (c' : Name) (us' : List Level) (α' r' a : Lean.Expr)
      (qv' : QuotVal), as = [α, r, β, f, hh, q] ∧ m = c1 + c2 + c3 + 1 ∧
      SrcEvalDC Rule σ C c1 f (.lam x A b bi) ∧
      SrcEvalDC Rule σ C c2 q (mkAppN (.const c' us') [α', r', a].toArray) ∧
      findDecl σ.decls c' = some (.quotInfo qv') ∧ qv'.kind = .ctor ∧
      SrcEvalDC Rule σ C c3 (b.instantiate1' a) v) ∨
    ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (mkAppN (.const c us) as.toArray) v prems ∧
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ m = (prems.map cs1).sum + 1 := by
  have hsa : specialArity σ c = some as.length := by
    unfold specialArity; rw [hc]; exact hlen
  have hhead : ∀ {x : Lean.Expr}, mkAppN (.const c us) as.toArray = x →
      ∀ c' us', x.getAppFn = .const c' us' → c' = c := by
    intro x hx c' us' h1
    rw [← hx, SrcDefeq.getAppFn_mkAppN_const] at h1
    cases h1; rfl
  generalize hx : mkAppN (.const c us) as.toArray = x at h
  cases h with
  | quotMk hq hk hrun =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq
    cases hq
    exact .inl ⟨hk, _, _, _, _, _, rfl, rfl, hrun, rfl⟩
  | quotLift hq hk hf hq' hc' hk' hrun =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq
    cases hq
    exact .inr (.inl ⟨hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, hf,
      hq', hc', hk', hrun⟩)
  | head hr hp => subst hx; exact .inr (.inr ⟨_, _, hr, hp, rfl⟩)
  | beta hns | appCong hns =>
    exfalso
    apply hns
    refine ⟨c, us, _, ?_, hsa, ?_⟩
    · rw [← hx]; exact SrcDefeq.getAppFn_mkAppN_const c us as
    · rw [← hx, SrcDefeq.getAppNumArgs_mkAppN_const]
  | zeta | proj | projProp | lit | mdata =>
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    simp [Lean.Expr.getAppFn] at h1
  | atom ha => subst hx; exact absurd ha (mkAppN_const_not_atom6 _)
  | delta hu =>
    have h1 := hhead hx _ _ rfl
    subst h1
    unfold EvalEnv.unfold? at hu
    rw [hc] at hu
    cases hu
  | constAtom ha =>
    have h1 := hhead hx _ _ rfl
    subst h1
    unfold EvalEnv.isAtom at ha
    rw [hc] at ha
    cases hk : qv.kind <;> simp [hk, quotEvalArity] at hlen <;> simp [OwnRules, hk] at ha
  | deltaRec hfd hdef =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hfd
    cases hfd
    cases hdef
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt he
    rw [hsa] at har
    cases har
    omega
  | casesIota hcs' | casesLitZero hcs' | casesLitSucc hcs' | casesProof hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs'
    rw [hc] at hd
    cases hd
  | ctor hq =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq
    cases hq
  | recIota hq | recIotaMut hq | recIotaNested hq =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq
    cases hq

/-- **The runs of a quotient spine with an argument beyond its arity**: `beta`, `appCong` and the
head rule (the quotient rules and `eta` need at most the arity). -/
theorem srcEvalDC_quot_over_inv7 {c : Name} {us : List Level} {qv : QuotVal}
    {as : List Lean.Expr} {e : Lean.Expr} {ar m : Nat} {v : Lean.Expr}
    (hc : findDecl σ.decls c = some (.quotInfo qv))
    (har : quotEvalArity qv.kind = some ar) (hle : ar ≤ as.length)
    (h : SrcEvalDC Rule σ C m (.app (mkAppN (.const c us) as.toArray) e) v) :
    (∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      m = c1 + c2 + c3 + 1 ∧
      SrcEvalDC Rule σ C c1 (mkAppN (.const c us) as.toArray) (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 e a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) ∨
    (∃ (c1 c2 : Nat) (f' a' : Lean.Expr), m = c1 + c2 + 1 ∧ v = .app f' a' ∧
      SrcEvalDC Rule σ C c1 (mkAppN (.const c us) as.toArray) f' ∧ ¬ BlocksCong σ f' ∧
      SrcEvalDC Rule σ C c2 e a') ∨
    ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (.app (mkAppN (.const c us) as.toArray) e) v prems ∧
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ m = (prems.map cs1).sum + 1 := by
  have hsa : specialArity σ c = some ar := by
    unfold specialArity; rw [hc]; exact har
  generalize hx : Lean.Expr.app (mkAppN (.const c us) as.toArray) e = x at h
  cases h with
  | beta _ h1 h2 h3 => cases hx; exact .inl ⟨_, _, _, _, _, _, _, _, rfl, h1, h2, h3⟩
  | appCong _ h1 hnb h2 => cases hx; exact .inr (.inl ⟨_, _, _, _, rfl, rfl, h1, hnb, h2⟩)
  | head hr hp => subst hx; exact .inr (.inr ⟨_, _, hr, hp, rfl⟩)
  | zeta | proj | projProp | lit | mdata | delta | constAtom => cases hx
  | atom ha => subst hx; simp [SrcAtom] at ha
  | deltaRec hfd hdef =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hfd
    cases hfd
    cases hdef
  | eta he =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar', har', hlt⟩ := SimCases.etaSpine?_lt he
    rw [hsa] at har'
    cases har'
    simp only [List.length_append, List.length_cons, List.length_nil] at hlt
    omega
  | casesIota hcs' | casesLitZero hcs' | casesLitSucc hcs' | casesProof hcs' =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs'
    rw [hc] at hd
    cases hd
  | ctor hq | recIota hq | recIotaMut hq | recIotaNested hq =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq
    cases hq
  | quotMk hq hk =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, hl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq
    cases hq
    have h1 := congrArg List.length hl
    rw [hk] at har
    simp only [quotEvalArity, Option.some.injEq] at har
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    omega
  | quotLift hq hk =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, hl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq
    cases hq
    have h1 := congrArg List.length hl
    rw [hk] at har
    simp only [quotEvalArity, Option.some.injEq] at har
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    omega

/-- **The runs of an application**: `beta`, `appCong`, the head rule, or a rule at a constant
spine: `deltaRec` (the head has a compiled pre-definition) or a rule of a head with a special
arity (`eta`, `ctor`, the `casesOn`, quotient and recursor rules). A sub-lemma of the open case
`appOther` of `FundC7Open`: its runs are the last kind and the head rule. -/
theorem srcEvalDC_app_inv7 {f a : Lean.Expr} {m : Nat} {v : Lean.Expr}
    (h : SrcEvalDC Rule σ C m (.app f a) v) :
    (∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      m = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 f (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 a a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) ∨
    (∃ (c1 c2 : Nat) (f' a' : Lean.Expr), m = c1 + c2 + 1 ∧ v = .app f' a' ∧
      SrcEvalDC Rule σ C c1 f f' ∧ ¬ BlocksCong σ f' ∧ SrcEvalDC Rule σ C c2 a a') ∨
    (∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (.app f a) v prems ∧ (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧
      m = (prems.map cs1).sum + 1) ∨
    ∃ (c : Name) (us : List Level) (as : List Lean.Expr),
      Lean.Expr.app f a = mkAppN (.const c us) as.toArray ∧
      ((specialArity σ c).isSome ∨
        ∃ ci pre, findDecl σ.decls c = some ci ∧ σ.recPre? ci = some pre) := by
  generalize hx : Lean.Expr.app f a = x at h
  cases h with
  | beta _ h1 h2 h3 => cases hx; exact .inl ⟨_, _, _, _, _, _, _, _, rfl, h1, h2, h3⟩
  | appCong _ h1 hnb h2 => cases hx; exact .inr (.inl ⟨_, _, _, _, rfl, rfl, h1, hnb, h2⟩)
  | head hr hp => subst hx; exact .inr (.inr (.inl ⟨_, _, hr, hp, rfl⟩))
  | zeta | proj | projProp | lit | mdata | delta | constAtom => cases hx
  | atom ha => subst hx; simp [SrcAtom] at ha
  | deltaRec hfd _ _ _ _ hpre =>
    exact .inr (.inr (.inr ⟨_, _, _, rfl, .inr ⟨_, _, hfd, hpre⟩⟩))
  | eta he =>
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt he
    exact .inr (.inr (.inr ⟨_, _, _, rfl, .inl (by rw [har]; rfl)⟩))
  | ctor hq =>
    exact .inr (.inr (.inr ⟨_, _, _, rfl, .inl (by unfold specialArity; rw [hq]; rfl)⟩))
  | casesIota hcs' | casesLitZero hcs' | casesLitSucc hcs' | casesProof hcs' =>
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs'
    exact .inr (.inr (.inr ⟨_, _, _, rfl, .inl (by unfold specialArity; rw [hd]; simp [hcs'])⟩))
  | quotMk hq hk =>
    exact .inr (.inr (.inr ⟨_, _, _, rfl,
      .inl (by unfold specialArity; rw [hq]; simp [hk, quotEvalArity])⟩))
  | quotLift hq hk =>
    exact .inr (.inr (.inr ⟨_, _, _, rfl,
      .inl (by unfold specialArity; rw [hq]; simp [hk, quotEvalArity])⟩))
  | recIota hq | recIotaMut hq | recIotaNested hq =>
    exact .inr (.inr (.inr ⟨_, _, _, rfl, .inl (by unfold specialArity; rw [hq]; rfl)⟩))

/-- **The runs of a recognized `casesOn` spine at its arity**: the four `casesOn` rules and the
head rule. -/
theorem srcEvalDC_cases_inv7 {c : Name} {us : List Level} {iv : InductiveVal}
    {as : List Lean.Expr} {m : Nat} {v : Lean.Expr}
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (h : SrcEvalDC Rule σ C m (mkAppN (.const c us) as.toArray) v) :
    (∃ (c1 c2 : Nat) (mj mv alt : Lean.Expr) (i : Nat) (fs : List Lean.Expr),
      m = c1 + c2 + 1 ∧ as[casesMajor iv]? = some mj ∧ SrcEvalDC Rule σ C c1 mj mv ∧
      CtorValue σ iv.name mv i fs ∧ as[casesMajor iv + 1 + i]? = some alt ∧
      SrcEvalDC Rule σ C c2 (mkAppN alt fs.toArray) v) ∨
    (∃ (c1 c2 : Nat) (mj alt : Lean.Expr), m = c1 + c2 + 1 ∧ iv.name = ``Nat ∧
      as[casesMajor iv]? = some mj ∧ SrcEvalDC Rule σ C c1 mj (.lit (.natVal 0)) ∧
      as[casesMajor iv + 1]? = some alt ∧ SrcEvalDC Rule σ C c2 alt v) ∨
    (∃ (c1 c2 : Nat) (mj alt : Lean.Expr) (k : Nat), m = c1 + c2 + 1 ∧ iv.name = ``Nat ∧
      as[casesMajor iv]? = some mj ∧ SrcEvalDC Rule σ C c1 mj (.lit (.natVal (k + 1))) ∧
      as[casesMajor iv + 2]? = some alt ∧
      SrcEvalDC Rule σ C c2 (.app alt (.lit (.natVal k))) v) ∨
    (∃ (c1 c2 : Nat) (mj mv alt : Lean.Expr), m = c1 + c2 + 1 ∧
      as[casesMajor iv]? = some mj ∧ SrcEvalDC Rule σ C c1 mj mv ∧ AtomSpine σ mv ∧
      as[casesMajor iv + 1]? = some alt ∧ SrcEvalDC Rule σ C c2 alt v) ∨
    ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (mkAppN (.const c us) as.toArray) v prems ∧
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ m = (prems.map cs1).sum + 1 := by
  obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
  have hsa : specialArity σ c = some (casesArity iv) := by
    unfold specialArity; rw [hd]; simp [hcs]
  have hhead : ∀ {x : Lean.Expr}, mkAppN (.const c us) as.toArray = x →
      ∀ c' us', x.getAppFn = .const c' us' → c' = c := by
    intro x hx c' us' h1
    rw [← hx, SrcDefeq.getAppFn_mkAppN_const] at h1
    cases h1; rfl
  generalize hx : mkAppN (.const c us) as.toArray = x at h
  cases h with
  | casesIota hcs' hl hm hrun hcv halt hrun2 =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcs'
    cases hcs'
    exact .inl ⟨_, _, _, _, _, _, _, rfl, hm, hrun, hcv, halt, hrun2⟩
  | casesLitZero hcs' hn hl hm hrun halt hrun2 =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcs'
    cases hcs'
    exact .inr (.inl ⟨_, _, _, _, rfl, hn, hm, hrun, halt, hrun2⟩)
  | casesLitSucc hcs' hn hl hm hrun halt hrun2 =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcs'
    cases hcs'
    exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl, hn, hm, hrun, halt, hrun2⟩))
  | casesProof hcs' hl hm hrun hat _ _ _ _ _ _ _ _ halt hrun2 =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcs'
    cases hcs'
    exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, hm, hrun, hat, halt, hrun2⟩)))
  | head hr hp => subst hx; exact .inr (.inr (.inr (.inr ⟨_, _, hr, hp, rfl⟩)))
  | beta hns | appCong hns =>
    exfalso
    apply hns
    refine ⟨c, us, _, ?_, hsa, ?_⟩
    · rw [← hx]; exact SrcDefeq.getAppFn_mkAppN_const c us as
    · rw [← hx, SrcDefeq.getAppNumArgs_mkAppN_const]; omega
  | zeta | proj | projProp | lit | mdata =>
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    simp [Lean.Expr.getAppFn] at h1
  | atom ha => subst hx; exact absurd ha (mkAppN_const_not_atom6 _)
  | delta hu =>
    have h1 := hhead hx _ _ rfl
    subst h1
    unfold EvalEnv.unfold? at hu
    rw [hd] at hu
    simp [hcs] at hu
  | constAtom ha =>
    have h1 := hhead hx _ _ rfl
    subst h1
    unfold EvalEnv.isAtom at ha
    rw [hd] at ha
    simp [hcs] at ha
  | deltaRec hfd hdef hcn =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcn
    cases hcn
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt he
    rw [hsa] at har
    cases har
    omega
  | ctor hq | quotMk hq | quotLift hq =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hd] at hq
    cases hq
  | recIota hq | recIotaMut hq | recIotaNested hq =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hd] at hq
    cases hq

/-- **The runs of a projection**: `proj` (the major runs to a constructor value) and `projProp`
(a structure in `Prop`, the major runs to a neutral value), when the rule's conclusions are
constant spines. -/
theorem srcEvalDC_proj_inv7
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {S : Name} {i : Nat} {e v : Lean.Expr} {m : Nat}
    (h : SrcEvalDC Rule σ C m (.proj S i e) v) :
    (∃ (c1 : Nat) (mv : Lean.Expr) (fs : List Lean.Expr), m = c1 + 1 ∧
      SrcEvalDC Rule σ C c1 e mv ∧ CtorValue σ S mv 0 fs ∧ fs[i]? = some v) ∨
    ∃ (c1 : Nat) (mv : Lean.Expr), m = c1 + 1 ∧ σ.propInd S = true ∧
      SrcEvalDC Rule σ C c1 e mv ∧ (AtomSpine σ mv ∨ PropProj σ mv) ∧ v = .proj S i mv := by
  generalize hx : Lean.Expr.proj S i e = x at h
  cases h with
  | proj hrun hcv hf => cases hx; exact .inl ⟨_, _, _, rfl, hrun, hcv, hf⟩
  | projProp hp hrun hn => cases hx; exact .inr ⟨_, _, rfl, hp, hrun, hn, rfl⟩
  | atom ha => subst hx; simp [SrcAtom] at ha
  | head hr _ =>
    obtain ⟨c, us, hc⟩ := hhc _ _ _ hr
    subst hx
    simp [Lean.Expr.getAppFn] at hc
  | beta | appCong | zeta | delta | constAtom | lit | mdata => cases hx
  | deltaRec | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | recIota
  | recIotaMut | recIotaNested | quotMk | quotLift =>
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    simp [Lean.Expr.getAppFn] at h1

end

end EraseProof.Partial
