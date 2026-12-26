import EraseProof.Partial.DeepN6

/-!
# The head rule at every depth with additive costs

`SrcEvalDC Rule σ C c e v`: `SrcEvalD` (`Deep5.lean`) with the cost `c` of the derivation: every
rule concludes at one plus the sum of the costs of its premises (a family of premises contributes
the sum over its indices, `sumBelow`); the leaves cost `1`. The height bound of `SrcEvalDN`
(`DeepN6.lean`) does not support the index arithmetic of the application case of a step-indexed
fundamental lemma: the function, the argument and the body are run one after the other, and the
index left after the three runs is the index minus the sum of their costs, not of their maximum. `SrcEvalDC.toD` and `SrcEvalD.toC` are the embeddings.

Counterpart: CertiRocq `bstep_e` (L6 `eval.v`), the big-step semantics with an exact cost under
`preord_exp`; the cost of a CertiRocq derivation is likewise additive in the costs of its premises.
-/

open Lean Erasure

namespace EraseProof.Partial

/-- `sumBelow f n = f 0 + ⋯ + f (n - 1)`. Counterpart: none (list sum over `List.range`). -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

/-- **A summand is below the sum.** -/
theorem le_sumBelow {f : Nat → Nat} : ∀ {n i : Nat}, i < n → f i ≤ sumBelow f n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    show f i ≤ sumBelow f n + f n
    by_cases hi : i < n
    · exact Nat.le_trans (le_sumBelow hi) (Nat.le_add_right _ _)
    · obtain rfl : i = n := by omega
      exact Nat.le_add_left _ _

/-- **A member's summand is below the sum of a mapped list.** -/
theorem le_sum_map {α : Type} {f : α → Nat} : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | _ :: l, x, .head _ => by simp only [List.map_cons, List.sum_cons]; omega
  | y :: l, x, .tail _ h => by
    simp only [List.map_cons, List.sum_cons]
    have := le_sum_map (f := f) h
    omega

/-- **The source semantics with the head rule at every depth and the cost of the derivation**:
the rules of `SrcEvalD`, each concluding at one plus the sum of the costs of its premises.
Counterpart: CertiRocq `bstep_e`. -/
inductive SrcEvalDC (Rule : Expr → Expr → List (Expr × Expr) → Prop) (σ : EvalEnv)
    (C : Expr → Expr → Prop) : Nat → Expr → Expr → Prop
  | beta {c1 c2 c3 : Nat} : ¬ ShortSpine σ (.app f a) → SrcEvalDC Rule σ C c1 f (.lam n A b bi) → SrcEvalDC Rule σ C c2 a a' →
      SrcEvalDC Rule σ C c3 (b.instantiate1' a') v → SrcEvalDC Rule σ C (c1 + c2 + c3 + 1) (.app f a) v
  | zeta {c1 c2 : Nat} : SrcEvalDC Rule σ C c1 val val' → SrcEvalDC Rule σ C c2 (b.instantiate1' val') v →
      SrcEvalDC Rule σ C (c1 + c2 + 1) (.letE n T val b nd) v
  | delta {c1 : Nat} : σ.unfold? c = some (ci, body) →
      SrcEvalDC Rule σ C c1 (Pure.instLevels ci.levelParams us body) v → SrcEvalDC Rule σ C (c1 + 1) (.const c us) v
  | deltaRec {c2 : Nat} {cs1 : Nat → Nat} {as vs : List Expr} : findDecl σ.decls c = some ci → ci.isDefinition = true →
      σ.casesOn? c = none → σ.isAtom c = false → σ.axiomatized ci = false →
      σ.recPre? ci = some pre → 0 < lamArity pre → as.length = lamArity pre →
      as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalDC Rule σ C (cs1 i) a v) →
      C (mkAppN (.const c us) vs.toArray)
        (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) →
      SrcEvalDC Rule σ C c2 (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
      SrcEvalDC Rule σ C (sumBelow cs1 as.length + c2 + 1) (mkAppN (.const c us) as.toArray) v
  | constAtom : σ.isAtom c = true → SrcEvalDC Rule σ C 1 (.const c us) (.const c us)
  | eta {as : List Expr} : σ.etaSpine? c us as = some e' →
      SrcEvalDC Rule σ C 1 (mkAppN (.const c us) as.toArray) e'
  | ctor {cs1 : Nat → Nat} {as vs : List Expr} : findDecl σ.decls c = some (.ctorInfo cv) →
      as.length = cv.numParams + cv.numFields → as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalDC Rule σ C (cs1 i) a v) →
      SrcEvalDC Rule σ C (sumBelow cs1 as.length + 1) (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) vs.toArray)
  | casesIota {c1 c2 : Nat} {as : List Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalDC Rule σ C c1 m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalDC Rule σ C c2 (mkAppN alt fs.toArray) v →
      SrcEvalDC Rule σ C (c1 + c2 + 1) (mkAppN (.const c us) as.toArray) v
  | casesLitZero {c1 c2 : Nat} {as : List Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalDC Rule σ C c1 m (.lit (.natVal 0)) → as[casesMajor iv + 1]? = some alt → SrcEvalDC Rule σ C c2 alt v →
      SrcEvalDC Rule σ C (c1 + c2 + 1) (mkAppN (.const c us) as.toArray) v
  | casesLitSucc {c1 c2 : Nat} {as : List Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalDC Rule σ C c1 m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalDC Rule σ C c2 (.app alt (.lit (.natVal k))) v → SrcEvalDC Rule σ C (c1 + c2 + 1) (mkAppN (.const c us) as.toArray) v
  | casesProof {c1 c2 : Nat} {as ps : List Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalDC Rule σ C c1 m mv → AtomSpine σ mv →
      casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
      σ.spineType? mv = some st → ps.length = cv.numParams →
      piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st →
      as[casesMajor iv + 1]? = some alt → SrcEvalDC Rule σ C c2 alt v →
      SrcEvalDC Rule σ C (c1 + c2 + 1) (mkAppN (.const c us) as.toArray) v
  | quotMk {c1 : Nat} : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → SrcEvalDC Rule σ C c1 a a' →
      SrcEvalDC Rule σ C (c1 + 1) (mkAppN (.const c us) [α, r, a].toArray) (mkAppN (.const c us) [α, r, a'].toArray)
  | quotLift {c1 c2 c3 : Nat} : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      SrcEvalDC Rule σ C c1 f (.lam x A b bi) → SrcEvalDC Rule σ C c2 q (mkAppN (.const c' us') [α', r', a].toArray) →
      findDecl σ.decls c' = some (.quotInfo qv') → qv'.kind = .ctor →
      SrcEvalDC Rule σ C c3 (b.instantiate1' a) v →
      SrcEvalDC Rule σ C (c1 + c2 + c3 + 1) (mkAppN (.const c us) [α, r, β, f, h, q].toArray) v
  | recIota {c2 c4 : Nat} {cs1 cs3 : Nat → Nat} {ps ms mins mvs fs rfs ihvs : List Expr} : findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalDC Rule σ C (cs1 i) m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
        mi.ihs.map (fun h => (h.field, h.binders)) ≠
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
        SrcAtom m) →
      SrcEvalDC Rule σ C c2 maj mj → CtorValue σ T (natLitCtor mj) k fs → minors[k]? = some mi →
      mvs[k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalDC Rule σ C (cs3 i) (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalDC Rule σ C c4 (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalDC Rule σ C (sumBelow cs1 mins.length + c2 + sumBelow cs3 rfs.length + c4 + 1) (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  | recIotaMut {c2 c4 : Nat} {cs1 cs3 : Nat → Nat} {ps ms mins mvs fs rfs ihvs : List Expr} {ivs : List InductiveVal} {j : Nat} :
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
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalDC Rule σ C (cs1 i) m mv) →
      SrcEvalDC Rule σ C c2 maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalDC Rule σ C (cs3 i) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalDC Rule σ C c4 (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalDC Rule σ C (sumBelow cs1 mins.length + c2 + sumBelow cs3 rfs.length + c4 + 1) (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  | recIotaNested {c2 c4 : Nat} {cs1 cs3 : Nat → Nat} {ps ms mins mvs fs rfs ihvs : List Expr} {rvs : List RecursorVal}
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
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalDC Rule σ C (cs1 i) m mv) →
      SrcEvalDC Rule σ C c2 maj mj → rv.rules[k]? = some rl → RuleValue σ rl mj fs →
      minors[((rvs.take j).map (·.rules.length)).sum + k]? = some mi →
      mvs[((rvs.take j).map (·.rules.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalDC Rule σ C (cs3 i) (mkAppN (.const (blockRecName rv.all h.member) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalDC Rule σ C c4 (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalDC Rule σ C (sumBelow cs1 mins.length + c2 + sumBelow cs3 rfs.length + c4 + 1) (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  | proj {c1 : Nat} : SrcEvalDC Rule σ C c1 e m → CtorValue σ S m 0 fs → fs[i]? = some a → SrcEvalDC Rule σ C (c1 + 1) (.proj S i e) a
  | projProp {c1 : Nat} : σ.propInd S = true → SrcEvalDC Rule σ C c1 e m → (AtomSpine σ m ∨ PropProj σ m) →
      SrcEvalDC Rule σ C (c1 + 1) (.proj S i e) (.proj S i m)
  | lit : SrcEvalDC Rule σ C 1 (.lit (.natVal k)) (.lit (.natVal k))
  | appCong {c1 c2 : Nat} : ¬ ShortSpine σ (.app f a) → SrcEvalDC Rule σ C c1 f f' → ¬ BlocksCong σ f' → SrcEvalDC Rule σ C c2 a a' →
      SrcEvalDC Rule σ C (c1 + c2 + 1) (.app f a) (.app f' a')
  | mdata {c1 : Nat} : SrcEvalDC Rule σ C c1 e v → SrcEvalDC Rule σ C (c1 + 1) (.mdata d e) v
  | atom : SrcAtom e → SrcEvalDC Rule σ C 1 e e
  /-- The head rule: an instance of `Rule` concludes `e ⇓ v` from the runs of its premise pairs,
  which are runs of this relation (at any depth). -/
  | head {cs1 : Expr × Expr → Nat} {prems : List (Expr × Expr)} : Rule e v prems →
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) → SrcEvalDC Rule σ C ((prems.map cs1).sum + 1) e v

/-- **A costed run is a run.** -/
theorem SrcEvalDC.toD {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {n : Nat} {e v : Expr} (h : SrcEvalDC Rule σ C n e v) :
    SrcEvalD Rule σ C e v := by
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
  case head hr _ ih => exact .head hr ih

/-- **A costed run has a positive cost.** -/
theorem SrcEvalDC.pos {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {n : Nat} {e v : Expr} (h : SrcEvalDC Rule σ C n e v) : 0 < n := by
  cases h <;> omega


/-! ## Every run has a cost -/

/-- **A choice of costs for a family of runs indexed by a functional relation.** -/
theorem famCost {X : Type} {Q : Nat → X → Prop} {R : Nat → X → Prop}
    (hQ : ∀ i x y, Q i x → Q i y → x = y) (h : ∀ i x, Q i x → ∃ n, R n x) :
    ∃ cs : Nat → Nat, ∀ i x, Q i x → R (cs i) x := by
  have hc : ∀ i, ∃ n, ∀ x, Q i x → R n x := fun i => by
    by_cases hx : ∃ x, Q i x
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨n, hn⟩ := h i x hx
      exact ⟨n, fun y hy => by rw [hQ i y x hy hx]; exact hn⟩
    · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ hx⟩
  obtain ⟨cs, hcs⟩ := Classical.axiomOfChoice hc
  exact ⟨cs, fun i x hx => hcs i x hx⟩

theorem famCost2 {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {α : Type} {as : List α} {vs : List Expr} {g : α → Expr}
    (h : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → ∃ n, SrcEvalDC Rule σ C n (g a) v) :
    ∃ cs : Nat → Nat, ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v →
      SrcEvalDC Rule σ C (cs i) (g a) v := by
  obtain ⟨cs, hcs⟩ := famCost (X := α × Expr) (Q := fun i x => as[i]? = some x.1 ∧ vs[i]? = some x.2)
    (R := fun n x => SrcEvalDC Rule σ C n (g x.1) x.2)
    (fun i x y hx hy => by
      obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
      simp only at hx hy
      rw [hx.1] at hy; rw [hx.2] at hy
      simp only [Option.some.injEq] at hy
      rw [hy.1, hy.2])
    (fun i x hx => h i x.1 x.2 hx.1 hx.2)
  exact ⟨cs, fun i a v h1 h2 => hcs i (a, v) ⟨h1, h2⟩⟩

theorem famCost3 {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {β : Type} {hs : List β} {fs vs : List Expr}
    {g : β → Expr → Expr}
    (h : ∀ (i : Nat) b f v, hs[i]? = some b → fs[i]? = some f → vs[i]? = some v →
      ∃ n, SrcEvalDC Rule σ C n (g b f) v) :
    ∃ cs : Nat → Nat, ∀ (i : Nat) b f v, hs[i]? = some b → fs[i]? = some f → vs[i]? = some v →
      SrcEvalDC Rule σ C (cs i) (g b f) v := by
  obtain ⟨cs, hcs⟩ := famCost (X := β × Expr × Expr)
    (Q := fun i x => hs[i]? = some x.1 ∧ fs[i]? = some x.2.1 ∧ vs[i]? = some x.2.2)
    (R := fun n x => SrcEvalDC Rule σ C n (g x.1 x.2.1) x.2.2)
    (fun i x y hx hy => by
      obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
      simp only at hx hy
      rw [hx.1] at hy; rw [hx.2.1] at hy; rw [hx.2.2] at hy
      simp only [Option.some.injEq] at hy
      rw [hy.1, hy.2.1, hy.2.2])
    (fun i x hx => h i x.1 x.2.1 x.2.2 hx.1 hx.2.1 hx.2.2)
  exact ⟨cs, fun i b f v h1 h2 h3 => hcs i (b, f, v) ⟨h1, h2, h3⟩⟩

theorem famCostMem {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {prems : List (Expr × Expr)}
    (h : ∀ p ∈ prems, ∃ n, SrcEvalDC Rule σ C n p.1 p.2) :
    ∃ cs : Expr × Expr → Nat, ∀ p ∈ prems, SrcEvalDC Rule σ C (cs p) p.1 p.2 := by
  have hc : ∀ p : Expr × Expr, ∃ n, p ∈ prems → SrcEvalDC Rule σ C n p.1 p.2 := fun p => by
    by_cases hp : p ∈ prems
    · obtain ⟨n, hn⟩ := h p hp
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => absurd h' hp⟩
  obtain ⟨cs, hcs⟩ := Classical.axiomOfChoice hc
  exact ⟨cs, fun p hp => hcs p hp⟩

/-- **Every run has a cost** (`SrcEvalDC.toD`'s converse). -/
theorem SrcEvalD.toC {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {e v : Expr} (h : SrcEvalD Rule σ C e v) :
    ∃ n, SrcEvalDC Rule σ C n e v := by
  induction h
  case beta =>
    rename_i i1 i2 i3
    obtain ⟨_, _⟩ := i1; obtain ⟨_, _⟩ := i2; obtain ⟨_, _⟩ := i3
    apply Exists.intro; apply SrcEvalDC.beta <;> assumption
  case zeta =>
    rename_i i1 i2
    obtain ⟨_, _⟩ := i1; obtain ⟨_, _⟩ := i2
    apply Exists.intro; apply SrcEvalDC.zeta <;> assumption
  case delta =>
    rename_i i1
    obtain ⟨_, _⟩ := i1
    apply Exists.intro; apply SrcEvalDC.delta <;> assumption
  case deltaRec =>
    rename_i i1 i2
    obtain ⟨_, _⟩ := famCost2 (g := fun a => a) i1
    obtain ⟨_, _⟩ := i2
    apply Exists.intro; apply SrcEvalDC.deltaRec <;> assumption
  case constAtom => exact ⟨_, SrcEvalDC.constAtom ‹_›⟩
  case eta => exact ⟨_, SrcEvalDC.eta ‹_›⟩
  case ctor =>
    rename_i i1
    obtain ⟨_, _⟩ := famCost2 (g := fun a => a) i1
    apply Exists.intro; apply SrcEvalDC.ctor <;> assumption
  case casesIota =>
    rename_i i1 i2
    obtain ⟨_, _⟩ := i1; obtain ⟨_, _⟩ := i2
    apply Exists.intro; apply SrcEvalDC.casesIota <;> assumption
  case casesLitZero =>
    rename_i i1 i2
    obtain ⟨_, _⟩ := i1; obtain ⟨_, _⟩ := i2
    apply Exists.intro; apply SrcEvalDC.casesLitZero <;> assumption
  case casesLitSucc =>
    rename_i i1 i2
    obtain ⟨_, _⟩ := i1; obtain ⟨_, _⟩ := i2
    apply Exists.intro; apply SrcEvalDC.casesLitSucc <;> assumption
  case casesProof =>
    rename_i i1 i2
    obtain ⟨_, _⟩ := i1; obtain ⟨_, _⟩ := i2
    apply Exists.intro; apply SrcEvalDC.casesProof <;> assumption
  case quotMk =>
    rename_i i1
    obtain ⟨_, _⟩ := i1
    apply Exists.intro; apply SrcEvalDC.quotMk <;> assumption
  case quotLift =>
    rename_i i1 i2 i3
    obtain ⟨_, _⟩ := i1; obtain ⟨_, _⟩ := i2; obtain ⟨_, _⟩ := i3
    apply Exists.intro; apply SrcEvalDC.quotLift <;> assumption
  case recIota =>
    rename_i i1 i2 i3 i4
    obtain ⟨_, _⟩ := famCost2 (g := fun a => a) i1
    obtain ⟨_, _⟩ := i2
    obtain ⟨_, _⟩ := famCost2 i3
    obtain ⟨_, _⟩ := i4
    apply Exists.intro; apply SrcEvalDC.recIota <;> assumption
  case recIotaMut =>
    rename_i i1 i2 i3 i4
    obtain ⟨_, _⟩ := famCost2 (g := fun a => a) i1
    obtain ⟨_, _⟩ := i2
    obtain ⟨_, _⟩ := famCost3 i3
    obtain ⟨_, _⟩ := i4
    apply Exists.intro; apply SrcEvalDC.recIotaMut <;> assumption
  case recIotaNested =>
    rename_i i1 i2 i3 i4
    obtain ⟨_, _⟩ := famCost2 (g := fun a => a) i1
    obtain ⟨_, _⟩ := i2
    obtain ⟨_, _⟩ := famCost3 i3
    obtain ⟨_, _⟩ := i4
    apply Exists.intro; apply SrcEvalDC.recIotaNested <;> assumption
  case proj =>
    rename_i i1
    obtain ⟨_, _⟩ := i1
    apply Exists.intro; apply SrcEvalDC.proj <;> assumption
  case projProp =>
    rename_i i1
    obtain ⟨_, _⟩ := i1
    apply Exists.intro; apply SrcEvalDC.projProp <;> assumption
  case lit => exact ⟨_, SrcEvalDC.lit⟩
  case appCong =>
    rename_i i1 i2
    obtain ⟨_, _⟩ := i1; obtain ⟨_, _⟩ := i2
    apply Exists.intro; apply SrcEvalDC.appCong <;> assumption
  case mdata =>
    rename_i i1
    obtain ⟨_, _⟩ := i1
    exact ⟨_, SrcEvalDC.mdata ‹_›⟩
  case atom => exact ⟨_, SrcEvalDC.atom ‹_›⟩
  case head hr _ ih =>
    obtain ⟨_, h1⟩ := famCostMem ih
    exact ⟨_, .head hr h1⟩

end EraseProof.Partial
