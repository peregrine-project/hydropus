import EraseProof.Partial.LogRel6

/-!
# Determinism of source evaluation at a saturated recursor spine: the inversion

`RecRun6 σ C c us as v`: a run of `c.{us} as` by one of the three recursor rules of the source
evaluation (`recIota`, `recIotaMut`, `recIotaNested`), with their premises. `srcEval_rec_inv`: at a saturated spine of a recursor (its special arity) every
run is such a run. The head is a recursor (`rec_facts`): `delta` (no δ), `constAtom` (a recursor has
its own rules), `deltaRec` (no definition), `eta` (not fewer arguments than the arity), `ctor`, the
`cases*` rules (no recognized `casesOn`) and the quotient rules (other declarations) do not apply,
and `beta`, `appCong` need a spine longer than the special arity. The file does not prove
determinism between or within the three rules.

Counterpart: the `eval_iota` case of MetaRocq's `eval_deterministic` (`MR E/EWcbvEval.v`); none
for recursors (MetaRocq has no recursor nodes).
-/

open Lean Erasure

namespace EraseProof.Partial

/-- **A run of a recursor spine by one of the recursor rules**, with the rules' premises. -/
inductive RecRun6 (σ : EvalEnv) (C : Expr → Expr → Prop) :
    Name → List Level → List Expr → Expr → Prop
  | recIota {ps ms mins mvs fs rfs ihvs : List Expr} : findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
        mi.ihs.map (fun h => (h.field, h.binders)) ≠
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
        SrcAtom m) →
      SrcEval σ C maj mj → CtorValue σ T (natLitCtor mj) k fs → minors[k]? = some mi →
      mvs[k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
        SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      RecRun6 σ C c us (ps ++ ms ++ mins ++ [maj]) v
  | recIotaMut {ps ms mins mvs fs rfs ihvs : List Expr} {ivs : List InductiveVal} {j : Nat} :
      findDecl σ.decls c = some (.recInfo rv) → T ∈ rv.all → c = mkRecName T →
      σ.recBlock? rv = some (ivs, cvs) → rv.numIndices = 0 → (∀ iv ∈ ivs, iv.numIndices = 0) →
      rv.all.idxOf? T = some j →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length) →
      (∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
        rv'.all = rv.all ∧
        recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
          some (motives, minors)) →
      (∀ iv ∈ ivs, ∀ iv' ∈ ivs,
        (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) →
      SrcEval σ C maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEval σ C (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      RecRun6 σ C c us (ps ++ ms ++ mins ++ [maj]) v
  | recIotaNested {ps ms mins mvs fs rfs ihvs : List Expr} {rvs : List RecursorVal}
      {Ts : List Name} {j k : Nat} :
      findDecl σ.decls c = some (.recInfo rv) → rv.all = T₀ :: Ts → σ.indOf? T₀ = some iv₀ →
      iv₀.numNested ≠ 0 → rv.numMotives = rv.all.length + iv₀.numNested →
      σ.blockRecs? rv = some rvs → rvs[j]? = some rv →
      c = blockRecName rv.all j → rv.numIndices = 0 →
      (∀ r ∈ rvs, r.all = rv.all ∧ r.numParams = rv.numParams ∧ r.numMotives = rv.numMotives ∧
        r.numMinors = rv.numMinors ∧ r.numIndices = 0 ∧
        recShape r.numParams r.numMotives r.type ((rvs.flatMap (·.rules)).map (·.nfields)) =
          some (motives, minors)) →
      (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.numMotives) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) →
      SrcEval σ C maj mj → rv.rules[k]? = some rl → RuleValue σ rl mj fs →
      minors[((rvs.take j).map (·.rules.length)).sum + k]? = some mi →
      mvs[((rvs.take j).map (·.rules.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEval σ C (mkAppN (.const (blockRecName rv.all h.member) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      RecRun6 σ C c us (ps ++ ms ++ mins ++ [maj]) v

/-- **The facts of a recursor head**: its special arity, no δ, no atom, no recognized `casesOn`. -/
theorem rec_facts {σ : EvalEnv} {c : Name} {rv : RecursorVal}
    (hr : findDecl σ.decls c = some (.recInfo rv)) :
    specialArity σ c = some (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) ∧
      σ.unfold? c = none ∧ σ.isAtom c = false ∧ σ.casesOn? c = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold specialArity; rw [hr]
  · unfold EvalEnv.unfold?; rw [hr]
  · unfold EvalEnv.isAtom; rw [hr]; simp [OwnRules]
  · cases h : σ.casesOn? c with
    | none => rfl
    | some iv =>
      obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn h
      rw [hr] at hd; cases hd

/-- **The inversion at a saturated recursor spine**: its runs are by the recursor rules. -/
theorem srcEval_rec_inv {σ : EvalEnv} {C : Expr → Expr → Prop} {c : Name} {us : List Level}
    {rv : RecursorVal} {as : List Expr} {v : Expr} (hr : findDecl σ.decls c = some (.recInfo rv))
    (hlen : as.length = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) : RecRun6 σ C c us as v := by
  obtain ⟨hsa, hun, hat, hco⟩ := rec_facts hr
  have hhead : ∀ {x : Expr}, mkAppN (.const c us) as.toArray = x →
      ∀ c' us', x.getAppFn = .const c' us' → c' = c := by
    intro x hx c' us' h1
    rw [← hx, SrcDefeq.getAppFn_mkAppN_const] at h1
    cases h1; rfl
  generalize hx : mkAppN (.const c us) as.toArray = x at h
  cases h with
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
    rw [hun] at hu
    cases hu
  | constAtom ha =>
    have h1 := hhead hx _ _ rfl
    subst h1
    rw [hat] at ha
    cases ha
  | deltaRec hfd hdef =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hr] at hfd
    cases hfd
    cases hdef
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    unfold EvalEnv.etaSpine? at he
    rw [hr, hsa] at he
    simp [hlen] at he
  | ctor hc' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hr] at hc'
    cases hc'
  | casesIota hcs' | casesLitZero hcs' | casesLitSucc hcs' | casesProof hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hco] at hcs'
    cases hcs'
  | quotMk hq | quotLift hq =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hr] at hq
    cases hq
  | recIota =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    apply RecRun6.recIota <;> assumption
  | recIotaMut =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    apply RecRun6.recIotaMut <;> assumption
  | recIotaNested =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    apply RecRun6.recIotaNested <;> assumption

end EraseProof.Partial
