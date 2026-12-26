import EraseProof.Partial.FixEval10
import EraseProof.Partial.AppBVar9

/-!
# The `deltaRec` runs taken apart

`srcEvalDC_app_deltaRec_inv10`: a run of an application whose function has a constant head
without a saturating arity is a β run, an `appCong` run, an instance of the head rule, or a
`deltaRec` run at exactly the pre-definition's arity, with its premises (the arguments' runs and
costs, the conversion `C` at the values, the run of the pre-definition applied to the values).

Counterpart: the inversion of `eval_fix` in MetaRocq's `erases_correct`.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop}

/-- **The runs of an application with a non-saturating constant head, with the premises of
`deltaRec`.** -/
theorem srcEvalDC_app_deltaRec_inv10 {F A v : Lean.Expr} {m : Nat} {c : Name} {us : List Level}
    (hF : F.getAppFn = .const c us) (hsa : specialArity σ c = none)
    (h : SrcEvalDC Rule σ C m (.app F A) v) :
    (∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      m = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 F (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 A a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) ∨
    (∃ (c1 c2 : Nat) (f' a' : Lean.Expr), m = c1 + c2 + 1 ∧ v = .app f' a' ∧
      SrcEvalDC Rule σ C c1 F f' ∧ ¬ BlocksCong σ f' ∧ SrcEvalDC Rule σ C c2 A a') ∨
    (∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (.app F A) v prems ∧ (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧
      m = (prems.map cs1).sum + 1) ∨
    ∃ (as vs : List Lean.Expr) (ci : ConstantInfo) (pre : Lean.Expr) (cs1 : Nat → Nat) (c2 : Nat),
      Lean.Expr.app F A = mkAppN (.const c us) as.toArray ∧ findDecl σ.decls c = some ci ∧
      ci.isDefinition = true ∧ σ.casesOn? c = none ∧ σ.isAtom c = false ∧
      σ.axiomatized ci = false ∧ σ.recPre? ci = some pre ∧ 0 < lamArity pre ∧
      as.length = lamArity pre ∧ as.length = vs.length ∧
      (∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEvalDC Rule σ C (cs1 i) a w) ∧
      C (mkAppN (.const c us) vs.toArray)
        (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) ∧
      SrcEvalDC Rule σ C c2 (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v ∧
      m = sumBelow cs1 as.length + c2 + 1 := by
  have hhd : ∀ {c0 : Name} {us0 : List Level} {as : List Lean.Expr},
      Lean.Expr.app F A = mkAppN (.const c0 us0) as.toArray → c0 = c ∧ us0 = us := by
    intro c0 us0 as hx
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    simp only [Lean.Expr.getAppFn] at h1
    rw [hF] at h1
    cases h1
    exact ⟨rfl, rfl⟩
  have hns : ∀ {c0 : Name} {us0 : List Level} {as : List Lean.Expr},
      Lean.Expr.app F A = mkAppN (.const c0 us0) as.toArray → (specialArity σ c0).isSome →
      False := by
    intro c0 us0 as hx hs
    obtain ⟨rfl, -⟩ := hhd hx
    rw [hsa] at hs
    cases hs
  generalize hx : Lean.Expr.app F A = x at h
  cases h with
  | beta _ h1 h2 h3 => cases hx; exact .inl ⟨_, _, _, _, _, _, _, _, rfl, h1, h2, h3⟩
  | appCong _ h1 hnb h2 => cases hx; exact .inr (.inl ⟨_, _, _, _, rfl, rfl, h1, hnb, h2⟩)
  | head hr hp => subst hx; exact .inr (.inr (.inl ⟨_, _, hr, hp, rfl⟩))
  | zeta | proj | projProp | lit | mdata | delta | constAtom => cases hx
  | atom ha => subst hx; simp [SrcAtom] at ha
  | deltaRec hfd hdef hco hat hax hrp hpos hlen hlv hargs hC hbody =>
    obtain ⟨rfl, rfl⟩ := hhd hx
    exact .inr (.inr (.inr ⟨_, _, _, _, _, _, rfl, hfd, hdef, hco, hat, hax, hrp, hpos, hlen, hlv,
      hargs, hC, hbody, rfl⟩))
  | eta he =>
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt he
    exact (hns hx (by rw [har]; rfl)).elim
  | ctor hq =>
    exact (hns hx (by unfold specialArity; rw [hq]; rfl)).elim
  | casesIota hcs' | casesLitZero hcs' | casesLitSucc hcs' | casesProof hcs' =>
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs'
    exact (hns hx (by unfold specialArity; rw [hd]; simp [hcs'])).elim
  | recIota hq | recIotaMut hq | recIotaNested hq =>
    exact (hns hx (by unfold specialArity; rw [hq]; rfl)).elim
  | quotMk hq hk | quotLift hq hk =>
    exact (hns hx (by unfold specialArity; simp [hq, hk, quotEvalArity])).elim

end

end EraseProof.Partial
