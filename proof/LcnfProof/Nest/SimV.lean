import LcnfProof.Nest.Sim

/-!
# Source simulation up to a value relation

`srcEval_nestElim` concludes `SrcEval σ' C' (σ e) (σ v)`: the target value is σ of the source
value. In `P` the `casesOn` constant of a nested type unfolds by δ to a λ over its recursor; in
`P'` the constant itself is a recognized `casesOn`, whose only value is its η-expansion.
σ maps the constant to σ of its δ-unfolding (`ruleCases`), so the target
value of that step is σ of the source value; a value relation is the alternative that keeps the
constant.

This file generalizes the conclusion to a value relation `V`, a parameter: `SimV ρ σ' C' V e v`
says that σ of `e` evaluates in `P'` to some `v'` with `V v v'`. `SimStepsV` is `SimSteps` with
every simulation premise and conclusion in this form; its fields for `beta`, `zeta`, `appCong`,
`proj` and `projProp` are step fields too, since the local conditions `BetaOK`, … of `SimSteps`
speak of σ of the values. `srcEval_nestElimV` is the induction. With `V v v' := v' = σ v` the
structure follows from `SimSteps` (`SimSteps.toV`), so the earlier theorem is the special case
(`srcEval_nestElim_of_V`). `CasesRel` (`CasesRel.lean`) relates the δ-value of the nested
`T.casesOn` in `P` to σ of it or to the η-expansion of `T.casesOn` in `P'`.
-/

open Lean Erasure
open LeanToLambdaBox.Nested

namespace EraseProof.Nest

/-- σ of `e` evaluates in `P'` to a value related to `v` by `V`. -/
def SimV (ρ : Rho) (σ' : EvalEnv) (C' : Expr → Expr → Prop) (V : Expr → Expr → Prop)
    (e v : Expr) : Prop :=
  ∃ v', SrcEval σ' C' (ρ.sigma e) v' ∧ V v v'

/-- The open steps of the simulation up to `V`, on the terms that satisfy the guard `R`. `refl`:
σ of a value is related to it (used at literals and atoms). -/
structure SimStepsV (ρ : Rho) (σ σ' : EvalEnv) (C C' : Expr → Expr → Prop) (R : Expr → Prop)
    (V : Expr → Expr → Prop) : Prop where
  refl : ∀ {v}, V v (ρ.sigma v)
  mdata : ∀ {d e}, R (.mdata d e) → R e
  beta : ∀ {f a n A b bi a' v}, R (.app f a) → ¬ ShortSpine σ (.app f a) →
    SrcEval σ C f (.lam n A b bi) → SrcEval σ C a a' → SrcEval σ C (b.instantiate1' a') v →
    (R f → SimV ρ σ' C' V f (.lam n A b bi)) → (R a → SimV ρ σ' C' V a a') →
    (R (b.instantiate1' a') → SimV ρ σ' C' V (b.instantiate1' a') v) →
    SimV ρ σ' C' V (.app f a) v
  zeta : ∀ {n T val b nd val' v}, R (.letE n T val b nd) → SrcEval σ C val val' →
    SrcEval σ C (b.instantiate1' val') v → (R val → SimV ρ σ' C' V val val') →
    (R (b.instantiate1' val') → SimV ρ σ' C' V (b.instantiate1' val') v) →
    SimV ρ σ' C' V (.letE n T val b nd) v
  appCong : ∀ {f a f' a'}, R (.app f a) → ¬ ShortSpine σ (.app f a) → SrcEval σ C f f' →
    ¬ BlocksCong σ f' → SrcEval σ C a a' → (R f → SimV ρ σ' C' V f f') →
    (R a → SimV ρ σ' C' V a a') → SimV ρ σ' C' V (.app f a) (.app f' a')
  proj : ∀ {S i e m fs a}, R (.proj S i e) → SrcEval σ C e m → CtorValue σ S m 0 fs →
    fs[i]? = some a → (R e → SimV ρ σ' C' V e m) → SimV ρ σ' C' V (.proj S i e) a
  projProp : ∀ {S i e m}, R (.proj S i e) → σ.propInd S = true → SrcEval σ C e m →
    (AtomSpine σ m ∨ PropProj σ m) → (R e → SimV ρ σ' C' V e m) →
    SimV ρ σ' C' V (.proj S i e) (.proj S i m)
  delta : ∀ {c ci body us v}, R (.const c us) → σ.unfold? c = some (ci, body) →
    SrcEval σ C (Pure.instLevels ci.levelParams us body) v →
    (R (Pure.instLevels ci.levelParams us body) →
      SimV ρ σ' C' V (Pure.instLevels ci.levelParams us body) v) →
    SimV ρ σ' C' V (.const c us) v
  deltaRec : ∀ {c ci pre us v} {as vs : List Expr}, R (mkAppN (.const c us) as.toArray) →
    findDecl σ.decls c = some ci →
    ci.isDefinition = true → σ.casesOn? c = none → σ.isAtom c = false →
    σ.axiomatized ci = false → σ.recPre? ci = some pre → 0 < lamArity pre →
    as.length = lamArity pre → as.length = vs.length →
    (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) →
    (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → R a →
      SimV ρ σ' C' V a v) →
    C' (ρ.sigma (mkAppN (.const c us) vs.toArray))
      (ρ.sigma (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray)) →
    SrcEval σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
    (R (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) →
      SimV ρ σ' C' V (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray)
        v) →
    SimV ρ σ' C' V (mkAppN (.const c us) as.toArray) v
  constAtom : ∀ {c us}, R (.const c us) → σ.isAtom c = true →
    SimV ρ σ' C' V (.const c us) (.const c us)
  eta : ∀ {c us e'} {as : List Expr}, R (mkAppN (.const c us) as.toArray) →
    σ.etaSpine? c us as = some e' →
    SimV ρ σ' C' V (mkAppN (.const c us) as.toArray) e'
  ctor : ∀ {c cv us} {as vs : List Expr}, R (mkAppN (.const c us) as.toArray) →
    findDecl σ.decls c = some (.ctorInfo cv) →
    as.length = cv.numParams + cv.numFields → as.length = vs.length →
    (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) →
    (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → R a →
      SimV ρ σ' C' V a v) →
    SimV ρ σ' C' V (mkAppN (.const c us) as.toArray)
      (mkAppN (.const c us) vs.toArray)
  casesIota : ∀ {c iv m mv i fs alt v us} {as : List Expr}, R (mkAppN (.const c us) as.toArray) →
    σ.casesOn? c = some iv →
    as.length = casesArity iv → as[casesMajor iv]? = some m → SrcEval σ C m mv →
    (R m → SimV ρ σ' C' V m mv) → CtorValue σ iv.name mv i fs →
    as[casesMajor iv + 1 + i]? = some alt → SrcEval σ C (mkAppN alt fs.toArray) v →
    (R (mkAppN alt fs.toArray) → SimV ρ σ' C' V (mkAppN alt fs.toArray) v) →
    SimV ρ σ' C' V (mkAppN (.const c us) as.toArray) v
  casesLitZero : ∀ {c iv m alt v us} {as : List Expr}, R (mkAppN (.const c us) as.toArray) →
    σ.casesOn? c = some iv → iv.name = ``Nat →
    as.length = casesArity iv → as[casesMajor iv]? = some m →
    (R m → SimV ρ σ' C' V m (.lit (.natVal 0))) →
    as[casesMajor iv + 1]? = some alt →
    (R alt → SimV ρ σ' C' V alt v) →
    SimV ρ σ' C' V (mkAppN (.const c us) as.toArray) v
  casesLitSucc : ∀ {c iv m alt v us k} {as : List Expr}, R (mkAppN (.const c us) as.toArray) →
    σ.casesOn? c = some iv →
    iv.name = ``Nat → as.length = casesArity iv → as[casesMajor iv]? = some m →
    (R m → SimV ρ σ' C' V m (.lit (.natVal (k + 1)))) →
    as[casesMajor iv + 2]? = some alt →
    (R (.app alt (.lit (.natVal k))) →
      SimV ρ σ' C' V (.app alt (.lit (.natVal k))) v) →
    SimV ρ σ' C' V (mkAppN (.const c us) as.toArray) v
  casesProof : ∀ {c iv m mv l cn cv st alt v us vs} {as ps : List Expr},
    R (mkAppN (.const c us) as.toArray) → σ.casesOn? c = some iv →
    as.length = casesArity iv → as[casesMajor iv]? = some m → SrcEval σ C m mv →
    (R m → SimV ρ σ' C' V m mv) → AtomSpine σ mv →
    casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] →
    findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
    σ.spineType? mv = some st → ps.length = cv.numParams →
    piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st →
    as[casesMajor iv + 1]? = some alt →
    (R alt → SimV ρ σ' C' V alt v) →
    SimV ρ σ' C' V (mkAppN (.const c us) as.toArray) v
  quotMk : ∀ {c qv us α r a a'}, R (mkAppN (.const c us) [α, r, a].toArray) →
    findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor →
    (R a → SimV ρ σ' C' V a a') →
    SimV ρ σ' C' V (mkAppN (.const c us) [α, r, a].toArray)
      (mkAppN (.const c us) [α, r, a'].toArray)
  quotLift : ∀ {c qv us α r β f h q x A b bi c' us' α' r' a v qv'},
    R (mkAppN (.const c us) [α, r, β, f, h, q].toArray) →
    findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
    SrcEval σ C f (.lam x A b bi) → (R f → SimV ρ σ' C' V f (.lam x A b bi)) →
    SrcEval σ C q (mkAppN (.const c' us') [α', r', a].toArray) →
    (R q → SimV ρ σ' C' V q (mkAppN (.const c' us') [α', r', a].toArray)) →
    findDecl σ.decls c' = some (.quotInfo qv') → qv'.kind = .ctor →
    SrcEval σ C (b.instantiate1' a) v →
    (R (b.instantiate1' a) → SimV ρ σ' C' V (b.instantiate1' a) v) →
    SimV ρ σ' C' V (mkAppN (.const c us) [α, r, β, f, h, q].toArray) v
  recIota : ∀ {c rv T iv cvs us motives maj mj k fs mi mk v} {ps ms mins mvs rfs ihvs : List Expr}
    {minors : List RecMinor},
    R (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) →
    findDecl σ.decls c = some (.recInfo rv) →
    rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
    recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
    (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
    ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
    mins.length = mvs.length →
    (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) →
    (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → R m →
      SimV ρ σ' C' V m mv) →
    (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m) →
    SrcEval σ C maj mj → (R maj → SimV ρ σ' C' V maj mj) →
    CtorValue σ T (natLitCtor mj) k fs → minors[k]? = some mi → mvs[k]? = some mk →
    (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
    (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
    (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      R (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) →
      SimV ρ σ' C' V (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray)
        w) →
    SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
    (R (mkAppN mk (fs ++ ihvs).toArray) →
      SimV ρ σ' C' V (mkAppN mk (fs ++ ihvs).toArray) v) →
    SimV ρ σ' C' V (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray)
      v
  recIotaMut : ∀ {c rv T cvs us motives maj mj k fs mi mk v} {ps ms mins mvs rfs ihvs : List Expr}
    {minors : List RecMinor} {ivs : List InductiveVal} {j : Nat},
    R (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) →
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
    (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → R m →
      SimV ρ σ' C' V m mv) →
    SrcEval σ C maj mj → (R maj → SimV ρ σ' C' V maj mj) →
    CtorValue σ T (natLitCtor mj) k fs →
    minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
    mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
    (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
    (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEval σ C (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w) →
    (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      R (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) →
      SimV ρ σ' C' V (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w) →
    SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
    (R (mkAppN mk (fs ++ ihvs).toArray) →
      SimV ρ σ' C' V (mkAppN mk (fs ++ ihvs).toArray) v) →
    SimV ρ σ' C' V (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray)
      v

  recIotaNested : ∀ {c rv T₀ iv₀ motives maj mj rl mi mk us v}
    {ps ms mins mvs fs rfs ihvs : List Expr} {minors : List RecMinor} {rvs : List RecursorVal}
    {Ts : List Name} {j k : Nat},
    R (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) →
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
    (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → R m →
      SimV ρ σ' C' V m mv) →
    SrcEval σ C maj mj → (R maj → SimV ρ σ' C' V maj mj) →
    rv.rules[k]? = some rl → RuleValue σ rl mj fs →
    minors[((rvs.take j).map (·.rules.length)).sum + k]? = some mi →
    mvs[((rvs.take j).map (·.rules.length)).sum + k]? = some mk →
    (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
    (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEval σ C (mkAppN (.const (blockRecName rv.all h.member) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w) →
    (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      R (mkAppN (.const (blockRecName rv.all h.member) us) (ps ++ ms ++ mvs ++ [f]).toArray) →
      SimV ρ σ' C' V (mkAppN (.const (blockRecName rv.all h.member) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w) →
    SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
    (R (mkAppN mk (fs ++ ihvs).toArray) →
      SimV ρ σ' C' V (mkAppN mk (fs ++ ihvs).toArray) v) →
    SimV ρ σ' C' V (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray)
      v

/-- The source simulation up to `V`: by induction on `SrcEval`, on the terms that satisfy the
guard `R`. -/
theorem srcEval_nestElimV {ρ : Rho} {σ σ' : EvalEnv} {C C' : Expr → Expr → Prop}
    {R : Expr → Prop} {V : Expr → Expr → Prop} (H : SimStepsV ρ σ σ' C C' R V)
    (hconv : ConvPull ρ C C') {e v : Expr} (hev : SrcEval σ C e v) (hR : R e) :
    SimV ρ σ' C' V e v := by
  induction hev with
  | beta hs hf ha hb ihf iha ihb => exact H.beta hR hs hf ha hb ihf iha ihb
  | zeta hv hb ihv ihb => exact H.zeta hR hv hb ihv ihb
  | delta hu hb ih => exact H.delta hR hu hb ih
  | deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 has hc hp ihs ihp =>
    exact H.deltaRec hR h1 h2 h3 h4 h5 h6 h7 h8 h9 has (fun i a v h1 h2 r => ihs i a v h1 h2 r)
      (hconv _ _ hc) hp ihp
  | constAtom h => exact H.constAtom hR h
  | eta h => exact H.eta hR h
  | ctor h1 h2 h3 has ihs => exact H.ctor hR h1 h2 h3 has (fun i a v h1 h2 r => ihs i a v h1 h2 r)
  | casesIota h1 h2 h3 hm h5 h6 ha ihm iha => exact H.casesIota hR h1 h2 h3 hm ihm h5 h6 ha iha
  | casesLitZero h1 h2 h3 h4 _ h6 _ ihm iha => exact H.casesLitZero hR h1 h2 h3 h4 ihm h6 iha
  | casesLitSucc h1 h2 h3 h4 _ h6 _ ihm iha => exact H.casesLitSucc hR h1 h2 h3 h4 ihm h6 iha
  | casesProof h1 h2 h3 hm h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ ihm iha =>
    exact H.casesProof hR h1 h2 h3 hm ihm h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 iha
  | quotMk h1 h2 _ iha => exact H.quotMk hR h1 h2 iha
  | quotLift h1 h2 hf hq h5 h6 hb ihf ihq ihb =>
    exact H.quotLift hR h1 h2 hf ihf hq ihq h5 h6 hb ihb
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hms hatom hmaj h14 h15 h16 h17 h18 hih hk ihms ihmaj
      ihih ihk =>
    exact H.recIota hR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hms
      (fun i m mv h1 h2 r => ihms i m mv h1 h2 r) hatom hmaj ihmaj h14 h15 h16 h17 h18
      hih (fun i f w h1 h2 r => ihih i f w h1 h2 r) hk ihk
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hms hmaj h19 h20 h21 h22
      h23 hih hk ihms ihmaj ihih ihk =>
    exact H.recIotaMut hR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hms
      (fun i m mv h1 h2 r => ihms i m mv h1 h2 r) hmaj ihmaj h19 h20 h21 h22 h23
      hih (fun i h f w h1 h2 h3 r => ihih i h f w h1 h2 h3 r) hk ihk
  | recIotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hms hmaj h19 h20 h21
      h22 h23 h24 hih hk ihms ihmaj ihih ihk =>
    exact H.recIotaNested hR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hms
      (fun i m mv h1 h2 r => ihms i m mv h1 h2 r) hmaj ihmaj h19 h20 h21 h22 h23 h24
      hih (fun i h f w h1 h2 h3 r => ihih i h f w h1 h2 h3 r) hk ihk
  | proj he hc hf ih => exact H.proj hR he hc hf ih
  | projProp hp he hm ih => exact H.projProp hR hp he hm ih
  | lit => exact ⟨_, sim_lit (ρ := ρ) (σ' := σ') (C' := C') _, H.refl⟩
  | appCong hs hf hb ha ihf iha => exact H.appCong hR hs hf hb ha ihf iha
  | @mdata e _ d _ ih =>
    obtain ⟨v', hv', hV⟩ := ih (H.mdata hR)
    refine ⟨v', ?_, hV⟩
    rcases sigma_mdata ρ d e with h | ⟨h1, h2⟩
    · rw [h]; exact hv'
    · rw [h1]; rw [h2] at hv'; exact .mdata hv'
  | atom h => exact ⟨_, sim_atom (ρ := ρ) (σ' := σ') (C' := C') h, H.refl⟩

/-! ## The earlier simulation is the case `V v v' := v' = σ v` -/

/-- The value relation of `srcEval_nestElim`. -/
def SigmaRel (ρ : Rho) : Expr → Expr → Prop := fun v v' => v' = ρ.sigma v

theorem simV_sigma {ρ : Rho} {σ' : EvalEnv} {C' : Expr → Expr → Prop} {e v : Expr} :
    SimV ρ σ' C' (SigmaRel ρ) e v ↔ SrcEval σ' C' (ρ.sigma e) (ρ.sigma v) :=
  ⟨fun ⟨_, h, hV⟩ => hV ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem simV_sigma_eq (ρ : Rho) (σ' : EvalEnv) (C' : Expr → Expr → Prop) :
    SimV ρ σ' C' (SigmaRel ρ) = fun e v => SrcEval σ' C' (ρ.sigma e) (ρ.sigma v) := by
  funext e v
  exact propext simV_sigma

/-- `SimSteps` gives `SimStepsV` at `SigmaRel`. -/
theorem SimSteps.toV {ρ : Rho} {σ σ' : EvalEnv} {C C' : Expr → Expr → Prop} {R : Expr → Prop}
    (H : SimSteps ρ σ σ' C C' R) : SimStepsV ρ σ σ' C C' R (SigmaRel ρ) := by
  have e := simV_sigma_eq ρ σ' C'
  refine
    { refl := rfl
      mdata := H.mdata
      beta := fun hR hs hf ha hb ihf iha ihb => ?_
      zeta := fun hR hv hb ihv ihb => ?_
      appCong := fun hR hs hf hbc ha ihf iha => ?_
      proj := fun hR he hc hfs ih => ?_
      projProp := fun hR hp he hm ih => ?_
      delta := by rw [e]; exact H.delta
      deltaRec := by rw [e]; exact H.deltaRec
      constAtom := by rw [e]; exact H.constAtom
      eta := by rw [e]; exact H.eta
      ctor := by rw [e]; exact H.ctor
      casesIota := by rw [e]; exact H.casesIota
      casesLitZero := by rw [e]; exact H.casesLitZero
      casesLitSucc := by rw [e]; exact H.casesLitSucc
      casesProof := by rw [e]; exact H.casesProof
      quotMk := by rw [e]; exact H.quotMk
      quotLift := by rw [e]; exact H.quotLift
      recIota := by rw [e]; exact H.recIota
      recIotaMut := by rw [e]; exact H.recIotaMut
      recIotaNested := by rw [e]; exact H.recIotaNested }
  · obtain ⟨hok, rf, ra, rb⟩ := H.beta hR hs hf ha hb
    rw [e] at ihf iha ihb ⊢
    exact sim_beta hok (ihf rf) (iha ra) (ihb rb)
  · obtain ⟨hok, rv, rb⟩ := H.zeta hR hv hb
    rw [e] at ihv ihb ⊢
    exact sim_zeta hok (ihv rv) (ihb rb)
  · obtain ⟨hok, rf, ra⟩ := H.appCong hR hs hf hbc ha
    rw [e] at ihf iha ⊢
    exact sim_appCong hok (ihf rf) (iha ra)
  · obtain ⟨hok, re⟩ := H.proj hR he hc hfs
    rw [e] at ih ⊢
    exact sim_proj hok hfs (ih re)
  · obtain ⟨hok, re⟩ := H.projProp hR hp he hm
    rw [e] at ih ⊢
    exact sim_projProp hok (ih re)

/-- `srcEval_nestElim` is `srcEval_nestElimV` at `SigmaRel`. -/
theorem srcEval_nestElim_of_V {ρ : Rho} {σ σ' : EvalEnv} {C C' : Expr → Expr → Prop}
    {R : Expr → Prop} (H : SimSteps ρ σ σ' C C' R) (hconv : ConvPull ρ C C') {e v : Expr}
    (hev : SrcEval σ C e v) (hR : R e) : SrcEval σ' C' (ρ.sigma e) (ρ.sigma v) :=
  simV_sigma.mp (srcEval_nestElimV H.toV hconv hev hR)

end EraseProof.Nest
