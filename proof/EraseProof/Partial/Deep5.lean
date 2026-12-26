import EraseProof.Spec

/-!
# The head rule at every depth

`SrcEvalD Rule σ C`: the rules of `SrcEval σ C`, each of whose evaluation premises is again a run of
`SrcEvalD Rule σ C`, and the instances of a rule set `Rule` (a head rule given by its premise
pairs) at every depth: at the head of the main term, inside the alternative of a `casesOn`, under
the body of a β-redex, in an argument. So the run of a `partial def` whose implementation calls
itself under a branch is the run of Lean's compiled code, the recursive call unfolding to the
implementation again.

* `SrcEval.toD`: `SrcEval` embeds (every rule set);
* `SrcEvalD.toSrcEval`: without rule instances a run is a `SrcEval` run (the converse);
* `SrcEvalD.mono`: monotone in the rule set and in the conversion premise.

The simulation is in `EraseProof/Partial/`.

Counterpart: PCUIC's `eval` (`MR P/PCUICWcbvEval.v:231`) is closed (no external rule); CompCert's
external calls are a rule of each language's semantics (`exec_function_external`) that applies at
every call, which is the shape of `head` here; CertiRocq's `Extract Constant`: none.
-/

open Lean Erasure

namespace EraseProof.Partial

/-- **The source semantics with the head rule at every depth**: the rules of `SrcEval` (in the
same order, with the same premises; their documentation is at `SrcEval`, `EraseProof/Spec.lean`),
every evaluation premise a run of `SrcEvalD`, and `head`: an instance of `Rule` with the runs of
its premise pairs. -/
inductive SrcEvalD (Rule : Expr → Expr → List (Expr × Expr) → Prop) (σ : EvalEnv)
    (C : Expr → Expr → Prop) : Expr → Expr → Prop
  | beta : ¬ ShortSpine σ (.app f a) → SrcEvalD Rule σ C f (.lam n A b bi) → SrcEvalD Rule σ C a a' →
      SrcEvalD Rule σ C (b.instantiate1' a') v → SrcEvalD Rule σ C (.app f a) v
  | zeta : SrcEvalD Rule σ C val val' → SrcEvalD Rule σ C (b.instantiate1' val') v →
      SrcEvalD Rule σ C (.letE n T val b nd) v
  | delta : σ.unfold? c = some (ci, body) →
      SrcEvalD Rule σ C (Pure.instLevels ci.levelParams us body) v → SrcEvalD Rule σ C (.const c us) v
  | deltaRec {as vs : List Expr} : findDecl σ.decls c = some ci → ci.isDefinition = true →
      σ.casesOn? c = none → σ.isAtom c = false → σ.axiomatized ci = false →
      σ.recPre? ci = some pre → 0 < lamArity pre → as.length = lamArity pre →
      as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalD Rule σ C a v) →
      C (mkAppN (.const c us) vs.toArray)
        (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) →
      SrcEvalD Rule σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
      SrcEvalD Rule σ C (mkAppN (.const c us) as.toArray) v
  | constAtom : σ.isAtom c = true → SrcEvalD Rule σ C (.const c us) (.const c us)
  | eta {as : List Expr} : σ.etaSpine? c us as = some e' →
      SrcEvalD Rule σ C (mkAppN (.const c us) as.toArray) e'
  | ctor {as vs : List Expr} : findDecl σ.decls c = some (.ctorInfo cv) →
      as.length = cv.numParams + cv.numFields → as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalD Rule σ C a v) →
      SrcEvalD Rule σ C (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) vs.toArray)
  | casesIota {as : List Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalD Rule σ C m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalD Rule σ C (mkAppN alt fs.toArray) v →
      SrcEvalD Rule σ C (mkAppN (.const c us) as.toArray) v
  | casesLitZero {as : List Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalD Rule σ C m (.lit (.natVal 0)) → as[casesMajor iv + 1]? = some alt → SrcEvalD Rule σ C alt v →
      SrcEvalD Rule σ C (mkAppN (.const c us) as.toArray) v
  | casesLitSucc {as : List Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalD Rule σ C m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalD Rule σ C (.app alt (.lit (.natVal k))) v → SrcEvalD Rule σ C (mkAppN (.const c us) as.toArray) v
  | casesProof {as ps : List Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalD Rule σ C m mv → AtomSpine σ mv →
      casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
      σ.spineType? mv = some st → ps.length = cv.numParams →
      piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st →
      as[casesMajor iv + 1]? = some alt → SrcEvalD Rule σ C alt v →
      SrcEvalD Rule σ C (mkAppN (.const c us) as.toArray) v
  | quotMk : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → SrcEvalD Rule σ C a a' →
      SrcEvalD Rule σ C (mkAppN (.const c us) [α, r, a].toArray) (mkAppN (.const c us) [α, r, a'].toArray)
  | quotLift : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      SrcEvalD Rule σ C f (.lam x A b bi) → SrcEvalD Rule σ C q (mkAppN (.const c' us') [α', r', a].toArray) →
      findDecl σ.decls c' = some (.quotInfo qv') → qv'.kind = .ctor →
      SrcEvalD Rule σ C (b.instantiate1' a) v →
      SrcEvalD Rule σ C (mkAppN (.const c us) [α, r, β, f, h, q].toArray) v
  | recIota {ps ms mins mvs fs rfs ihvs : List Expr} : findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalD Rule σ C m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
        mi.ihs.map (fun h => (h.field, h.binders)) ≠
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
        SrcAtom m) →
      SrcEvalD Rule σ C maj mj → CtorValue σ T (natLitCtor mj) k fs → minors[k]? = some mi →
      mvs[k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalD Rule σ C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalD Rule σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalD Rule σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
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
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalD Rule σ C m mv) →
      SrcEvalD Rule σ C maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalD Rule σ C (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalD Rule σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalD Rule σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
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
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalD Rule σ C m mv) →
      SrcEvalD Rule σ C maj mj → rv.rules[k]? = some rl → RuleValue σ rl mj fs →
      minors[((rvs.take j).map (·.rules.length)).sum + k]? = some mi →
      mvs[((rvs.take j).map (·.rules.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalD Rule σ C (mkAppN (.const (blockRecName rv.all h.member) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalD Rule σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalD Rule σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  | proj : SrcEvalD Rule σ C e m → CtorValue σ S m 0 fs → fs[i]? = some a → SrcEvalD Rule σ C (.proj S i e) a
  | projProp : σ.propInd S = true → SrcEvalD Rule σ C e m → (AtomSpine σ m ∨ PropProj σ m) →
      SrcEvalD Rule σ C (.proj S i e) (.proj S i m)
  | lit : SrcEvalD Rule σ C (.lit (.natVal k)) (.lit (.natVal k))
  | appCong : ¬ ShortSpine σ (.app f a) → SrcEvalD Rule σ C f f' → ¬ BlocksCong σ f' → SrcEvalD Rule σ C a a' →
      SrcEvalD Rule σ C (.app f a) (.app f' a')
  | mdata : SrcEvalD Rule σ C e v → SrcEvalD Rule σ C (.mdata d e) v
  | atom : SrcAtom e → SrcEvalD Rule σ C e e
  /-- The head rule: an instance of `Rule` concludes `e ⇓ v` from the runs of its premise pairs,
  which are runs of this relation (at any depth). -/
  | head {prems : List (Expr × Expr)} : Rule e v prems →
      (∀ p ∈ prems, SrcEvalD Rule σ C p.1 p.2) → SrcEvalD Rule σ C e v

/-- **`SrcEval` embeds in `SrcEvalD`** for every rule set. -/
theorem SrcEval.toD {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {e v : Expr} (h : SrcEval σ C e v) : SrcEvalD Rule σ C e v := by
  induction h
  case beta => apply SrcEvalD.beta <;> assumption
  case zeta => apply SrcEvalD.zeta <;> assumption
  case delta => apply SrcEvalD.delta <;> assumption
  case deltaRec => apply SrcEvalD.deltaRec <;> assumption
  case constAtom => exact SrcEvalD.constAtom ‹_›
  case eta => exact SrcEvalD.eta ‹_›
  case ctor => apply SrcEvalD.ctor <;> assumption
  case casesIota => apply SrcEvalD.casesIota <;> assumption
  case casesLitZero => apply SrcEvalD.casesLitZero <;> assumption
  case casesLitSucc => apply SrcEvalD.casesLitSucc <;> assumption
  case casesProof => apply SrcEvalD.casesProof <;> assumption
  case quotMk => apply SrcEvalD.quotMk <;> assumption
  case quotLift => apply SrcEvalD.quotLift <;> assumption
  case recIota => apply SrcEvalD.recIota <;> assumption
  case recIotaMut => apply SrcEvalD.recIotaMut <;> assumption
  case recIotaNested => apply SrcEvalD.recIotaNested <;> assumption
  case proj => apply SrcEvalD.proj <;> assumption
  case projProp => apply SrcEvalD.projProp <;> assumption
  case lit => exact SrcEvalD.lit
  case appCong => apply SrcEvalD.appCong <;> assumption
  case mdata => exact SrcEvalD.mdata ‹_›
  case atom => exact SrcEvalD.atom ‹_›

/-- **Without rule instances a run of `SrcEvalD` is a `SrcEval` run.** -/
theorem SrcEvalD.toSrcEval {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} (hno : ∀ e v prems, ¬ Rule e v prems) {e v : Expr}
    (h : SrcEvalD Rule σ C e v) : SrcEval σ C e v := by
  induction h
  case beta => apply SrcEval.beta <;> assumption
  case zeta => apply SrcEval.zeta <;> assumption
  case delta => apply SrcEval.delta <;> assumption
  case deltaRec => apply SrcEval.deltaRec <;> assumption
  case constAtom => exact SrcEval.constAtom ‹_›
  case eta => exact SrcEval.eta ‹_›
  case ctor => apply SrcEval.ctor <;> assumption
  case casesIota => apply SrcEval.casesIota <;> assumption
  case casesLitZero => apply SrcEval.casesLitZero <;> assumption
  case casesLitSucc => apply SrcEval.casesLitSucc <;> assumption
  case casesProof => apply SrcEval.casesProof <;> assumption
  case quotMk => apply SrcEval.quotMk <;> assumption
  case quotLift => apply SrcEval.quotLift <;> assumption
  case recIota => apply SrcEval.recIota <;> assumption
  case recIotaMut => apply SrcEval.recIotaMut <;> assumption
  case recIotaNested => apply SrcEval.recIotaNested <;> assumption
  case proj => apply SrcEval.proj <;> assumption
  case projProp => apply SrcEval.projProp <;> assumption
  case lit => exact SrcEval.lit
  case appCong => apply SrcEval.appCong <;> assumption
  case mdata => exact SrcEval.mdata ‹_›
  case atom => exact SrcEval.atom ‹_›
  case head hr _ _ => exact absurd hr (hno _ _ _)

/-- **`SrcEvalD` is monotone** in the rule set and in the conversion premise. -/
theorem SrcEvalD.mono {Rule Rule' : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C C' : Expr → Expr → Prop} (hR : ∀ e v prems, Rule e v prems → Rule' e v prems)
    (hC : ∀ a b, C a b → C' a b) {e v : Expr} (h : SrcEvalD Rule σ C e v) :
    SrcEvalD Rule' σ C' e v := by
  induction h
  case beta => apply SrcEvalD.beta <;> assumption
  case zeta => apply SrcEvalD.zeta <;> assumption
  case delta => apply SrcEvalD.delta <;> assumption
  case deltaRec => apply SrcEvalD.deltaRec <;> first | assumption | exact hC _ _ (by assumption)
  case constAtom => exact SrcEvalD.constAtom ‹_›
  case eta => exact SrcEvalD.eta ‹_›
  case ctor => apply SrcEvalD.ctor <;> assumption
  case casesIota => apply SrcEvalD.casesIota <;> assumption
  case casesLitZero => apply SrcEvalD.casesLitZero <;> assumption
  case casesLitSucc => apply SrcEvalD.casesLitSucc <;> assumption
  case casesProof => apply SrcEvalD.casesProof <;> assumption
  case quotMk => apply SrcEvalD.quotMk <;> assumption
  case quotLift => apply SrcEvalD.quotLift <;> assumption
  case recIota => apply SrcEvalD.recIota <;> assumption
  case recIotaMut => apply SrcEvalD.recIotaMut <;> assumption
  case recIotaNested => apply SrcEvalD.recIotaNested <;> assumption
  case proj => apply SrcEvalD.proj <;> assumption
  case projProp => apply SrcEvalD.projProp <;> assumption
  case lit => exact SrcEvalD.lit
  case appCong => apply SrcEvalD.appCong <;> assumption
  case mdata => exact SrcEvalD.mdata ‹_›
  case atom => exact SrcEvalD.atom ‹_›
  case head hr _ ih => exact .head (hR _ _ _ hr) ih

/-- `SrcEval` at a conversion premise is `SrcEvalD` at it without rule instances. -/
theorem srcEval_iff_D_noRule {σ : EvalEnv} {C : Expr → Expr → Prop} {e v : Expr} :
    SrcEval σ C e v ↔ SrcEvalD (fun _ _ _ => False) σ C e v :=
  ⟨SrcEval.toD, SrcEvalD.toSrcEval fun _ _ _ h => h⟩

end EraseProof.Partial
