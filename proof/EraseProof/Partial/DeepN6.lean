import EraseProof.Partial.Deep5

/-!
# The head rule at every depth with step counts

`SrcEvalDN Rule σ C n e v`: `SrcEvalD` (`Deep5.lean`) with a bound `n` on the height of the
derivation: every rule concludes at `n + 1` from premises at `n`. The step index of a logical
relation for `SrcEvalD` must decrease along the source run (CertiRocq's `preord_exp` over
`bstep_e`, whose derivations carry a cost): with an unindexed big-step semantics the fundamental
lemma cannot close its application case. `SrcEvalDN.toD` and `SrcEvalD.toN` are the
embeddings, `SrcEvalDN.mono` the monotonicity in the bound.

Counterpart: CertiRocq `bstep_e` / `bstep_fuel` (L6 `eval.v`), the cost-indexed big-step semantics
under `preord_exp`.
-/

open Lean Erasure

namespace EraseProof.Partial

/-- **The source semantics with the head rule at every depth and a bound on the height of the
derivation**: the rules of `SrcEvalD`, each concluding at `fuel + 1` from premises at `fuel`. -/
inductive SrcEvalDN (Rule : Expr → Expr → List (Expr × Expr) → Prop) (σ : EvalEnv)
    (C : Expr → Expr → Prop) : Nat → Expr → Expr → Prop
  | beta : ¬ ShortSpine σ (.app f a) → SrcEvalDN Rule σ C fuel f (.lam n A b bi) → SrcEvalDN Rule σ C fuel a a' →
      SrcEvalDN Rule σ C fuel (b.instantiate1' a') v → SrcEvalDN Rule σ C (fuel + 1) (.app f a) v
  | zeta : SrcEvalDN Rule σ C fuel val val' → SrcEvalDN Rule σ C fuel (b.instantiate1' val') v →
      SrcEvalDN Rule σ C (fuel + 1) (.letE n T val b nd) v
  | delta : σ.unfold? c = some (ci, body) →
      SrcEvalDN Rule σ C fuel (Pure.instLevels ci.levelParams us body) v → SrcEvalDN Rule σ C (fuel + 1) (.const c us) v
  | deltaRec {as vs : List Expr} : findDecl σ.decls c = some ci → ci.isDefinition = true →
      σ.casesOn? c = none → σ.isAtom c = false → σ.axiomatized ci = false →
      σ.recPre? ci = some pre → 0 < lamArity pre → as.length = lamArity pre →
      as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalDN Rule σ C fuel a v) →
      C (mkAppN (.const c us) vs.toArray)
        (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) →
      SrcEvalDN Rule σ C fuel (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
      SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) as.toArray) v
  | constAtom : σ.isAtom c = true → SrcEvalDN Rule σ C (fuel + 1) (.const c us) (.const c us)
  | eta {as : List Expr} : σ.etaSpine? c us as = some e' →
      SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) as.toArray) e'
  | ctor {as vs : List Expr} : findDecl σ.decls c = some (.ctorInfo cv) →
      as.length = cv.numParams + cv.numFields → as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalDN Rule σ C fuel a v) →
      SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) vs.toArray)
  | casesIota {as : List Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalDN Rule σ C fuel m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalDN Rule σ C fuel (mkAppN alt fs.toArray) v →
      SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) as.toArray) v
  | casesLitZero {as : List Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalDN Rule σ C fuel m (.lit (.natVal 0)) → as[casesMajor iv + 1]? = some alt → SrcEvalDN Rule σ C fuel alt v →
      SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) as.toArray) v
  | casesLitSucc {as : List Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalDN Rule σ C fuel m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalDN Rule σ C fuel (.app alt (.lit (.natVal k))) v → SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) as.toArray) v
  | casesProof {as ps : List Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalDN Rule σ C fuel m mv → AtomSpine σ mv →
      casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
      σ.spineType? mv = some st → ps.length = cv.numParams →
      piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st →
      as[casesMajor iv + 1]? = some alt → SrcEvalDN Rule σ C fuel alt v →
      SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) as.toArray) v
  | quotMk : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → SrcEvalDN Rule σ C fuel a a' →
      SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) [α, r, a].toArray) (mkAppN (.const c us) [α, r, a'].toArray)
  | quotLift : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      SrcEvalDN Rule σ C fuel f (.lam x A b bi) → SrcEvalDN Rule σ C fuel q (mkAppN (.const c' us') [α', r', a].toArray) →
      findDecl σ.decls c' = some (.quotInfo qv') → qv'.kind = .ctor →
      SrcEvalDN Rule σ C fuel (b.instantiate1' a) v →
      SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) [α, r, β, f, h, q].toArray) v
  | recIota {ps ms mins mvs fs rfs ihvs : List Expr} : findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalDN Rule σ C fuel m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
        mi.ihs.map (fun h => (h.field, h.binders)) ≠
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
        SrcAtom m) →
      SrcEvalDN Rule σ C fuel maj mj → CtorValue σ T (natLitCtor mj) k fs → minors[k]? = some mi →
      mvs[k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalDN Rule σ C fuel (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalDN Rule σ C fuel (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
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
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalDN Rule σ C fuel m mv) →
      SrcEvalDN Rule σ C fuel maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalDN Rule σ C fuel (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalDN Rule σ C fuel (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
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
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalDN Rule σ C fuel m mv) →
      SrcEvalDN Rule σ C fuel maj mj → rv.rules[k]? = some rl → RuleValue σ rl mj fs →
      minors[((rvs.take j).map (·.rules.length)).sum + k]? = some mi →
      mvs[((rvs.take j).map (·.rules.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalDN Rule σ C fuel (mkAppN (.const (blockRecName rv.all h.member) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalDN Rule σ C fuel (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalDN Rule σ C (fuel + 1) (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  | proj : SrcEvalDN Rule σ C fuel e m → CtorValue σ S m 0 fs → fs[i]? = some a → SrcEvalDN Rule σ C (fuel + 1) (.proj S i e) a
  | projProp : σ.propInd S = true → SrcEvalDN Rule σ C fuel e m → (AtomSpine σ m ∨ PropProj σ m) →
      SrcEvalDN Rule σ C (fuel + 1) (.proj S i e) (.proj S i m)
  | lit : SrcEvalDN Rule σ C (fuel + 1) (.lit (.natVal k)) (.lit (.natVal k))
  | appCong : ¬ ShortSpine σ (.app f a) → SrcEvalDN Rule σ C fuel f f' → ¬ BlocksCong σ f' → SrcEvalDN Rule σ C fuel a a' →
      SrcEvalDN Rule σ C (fuel + 1) (.app f a) (.app f' a')
  | mdata : SrcEvalDN Rule σ C fuel e v → SrcEvalDN Rule σ C (fuel + 1) (.mdata d e) v
  | atom : SrcAtom e → SrcEvalDN Rule σ C (fuel + 1) e e
  /-- The head rule: an instance of `Rule` concludes `e ⇓ v` from the runs of its premise pairs,
  which are runs of this relation (at any depth). -/
  | head {prems : List (Expr × Expr)} : Rule e v prems →
      (∀ p ∈ prems, SrcEvalDN Rule σ C fuel p.1 p.2) → SrcEvalDN Rule σ C (fuel + 1) e v

/-- **A bounded run is a run.** -/
theorem SrcEvalDN.toD {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {n : Nat} {e v : Expr} (h : SrcEvalDN Rule σ C n e v) :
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


/-- **One more step of bound.** -/
theorem SrcEvalDN.succ {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {n : Nat} {e v : Expr} (h : SrcEvalDN Rule σ C n e v) :
    SrcEvalDN Rule σ C (n + 1) e v := by
  induction h
  case beta => apply SrcEvalDN.beta <;> assumption
  case zeta => apply SrcEvalDN.zeta <;> assumption
  case delta => apply SrcEvalDN.delta <;> assumption
  case deltaRec => apply SrcEvalDN.deltaRec <;> assumption
  case constAtom => exact SrcEvalDN.constAtom ‹_›
  case eta => exact SrcEvalDN.eta ‹_›
  case ctor => apply SrcEvalDN.ctor <;> assumption
  case casesIota => apply SrcEvalDN.casesIota <;> assumption
  case casesLitZero => apply SrcEvalDN.casesLitZero <;> assumption
  case casesLitSucc => apply SrcEvalDN.casesLitSucc <;> assumption
  case casesProof => apply SrcEvalDN.casesProof <;> assumption
  case quotMk => apply SrcEvalDN.quotMk <;> assumption
  case quotLift => apply SrcEvalDN.quotLift <;> assumption
  case recIota => apply SrcEvalDN.recIota <;> assumption
  case recIotaMut => apply SrcEvalDN.recIotaMut <;> assumption
  case recIotaNested => apply SrcEvalDN.recIotaNested <;> assumption
  case proj => apply SrcEvalDN.proj <;> assumption
  case projProp => apply SrcEvalDN.projProp <;> assumption
  case lit => exact SrcEvalDN.lit
  case appCong => apply SrcEvalDN.appCong <;> assumption
  case mdata => exact SrcEvalDN.mdata ‹_›
  case atom => exact SrcEvalDN.atom ‹_›
  case head hr _ ih => exact .head hr ih

/-- **Monotonicity in the bound.** -/
theorem SrcEvalDN.mono {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {n m : Nat} {e v : Expr} (h : SrcEvalDN Rule σ C n e v)
    (hnm : n ≤ m) : SrcEvalDN Rule σ C m e v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction d with
  | zero => exact h
  | succ d ih => exact ih.succ


/-! ## Every run has a bounded height -/

/-- A family of bounds over the indices below `L` has a common bound. -/
theorem boundFin {P : Nat → Nat → Prop} (hmono : ∀ i n m, n ≤ m → P n i → P m i) :
    ∀ L, (∀ i, i < L → ∃ n, P n i) → ∃ N, ∀ i, i < L → P N i
  | 0, _ => ⟨0, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | L + 1, h => by
    obtain ⟨N, hN⟩ := boundFin hmono L (fun i hi => h i (by omega))
    obtain ⟨n, hn⟩ := h L (by omega)
    refine ⟨N + n, fun i hi => ?_⟩
    by_cases hlt : i < L
    · exact hmono _ _ _ (by omega) (hN i hlt)
    · obtain rfl : i = L := by omega
      exact hmono _ _ _ (by omega) hn

/-- **A common bound for a family of runs indexed by a functional relation with bounded indices.** -/
theorem famBound {X : Type} {Q : Nat → X → Prop} {R : Nat → X → Prop} (L : Nat)
    (hL : ∀ i x, Q i x → i < L) (hQ : ∀ i x y, Q i x → Q i y → x = y)
    (hmono : ∀ n m x, n ≤ m → R n x → R m x) (h : ∀ i x, Q i x → ∃ n, R n x) :
    ∃ N, ∀ i x, Q i x → R N x := by
  have hb := boundFin (P := fun n i => ∀ x, Q i x → R n x)
    (fun i n m hnm hp x hx => hmono n m x hnm (hp x hx)) L (fun i _ => by
      by_cases hx : ∃ x, Q i x
      · obtain ⟨x, hx⟩ := hx
        obtain ⟨n, hn⟩ := h i x hx
        exact ⟨n, fun y hy => by rw [hQ i y x hy hx]; exact hn⟩
      · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ hx⟩)
  obtain ⟨N, hN⟩ := hb
  exact ⟨N, fun i x hx => hN i (hL i x hx) x hx⟩

theorem famBound2 {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {α : Type} {as : List α} {vs : List Expr} {g : α → Expr}
    (h : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → ∃ n, SrcEvalDN Rule σ C n (g a) v) :
    ∃ N, ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalDN Rule σ C N (g a) v := by
  obtain ⟨N, hN⟩ := famBound (X := α × Expr) (Q := fun i x => as[i]? = some x.1 ∧ vs[i]? = some x.2)
    (R := fun n x => SrcEvalDN Rule σ C n (g x.1) x.2) as.length
    (fun i x hx => (List.getElem?_eq_some_iff.mp hx.1).1)
    (fun i x y hx hy => by
      obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
      simp only at hx hy
      rw [hx.1] at hy; rw [hx.2] at hy
      simp only [Option.some.injEq] at hy
      rw [hy.1, hy.2])
    (fun n m x hnm hx => hx.mono hnm) (fun i x hx => h i x.1 x.2 hx.1 hx.2)
  exact ⟨N, fun i a v h1 h2 => hN i (a, v) ⟨h1, h2⟩⟩

theorem famBound3 {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {β : Type} {hs : List β} {fs vs : List Expr}
    {g : β → Expr → Expr}
    (h : ∀ (i : Nat) b f v, hs[i]? = some b → fs[i]? = some f → vs[i]? = some v →
      ∃ n, SrcEvalDN Rule σ C n (g b f) v) :
    ∃ N, ∀ (i : Nat) b f v, hs[i]? = some b → fs[i]? = some f → vs[i]? = some v →
      SrcEvalDN Rule σ C N (g b f) v := by
  obtain ⟨N, hN⟩ := famBound (X := β × Expr × Expr)
    (Q := fun i x => hs[i]? = some x.1 ∧ fs[i]? = some x.2.1 ∧ vs[i]? = some x.2.2)
    (R := fun n x => SrcEvalDN Rule σ C n (g x.1 x.2.1) x.2.2) hs.length
    (fun i x hx => (List.getElem?_eq_some_iff.mp hx.1).1)
    (fun i x y hx hy => by
      obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
      simp only at hx hy
      rw [hx.1] at hy; rw [hx.2.1] at hy; rw [hx.2.2] at hy
      simp only [Option.some.injEq] at hy
      rw [hy.1, hy.2.1, hy.2.2])
    (fun n m x hnm hx => hx.mono hnm) (fun i x hx => h i x.1 x.2.1 x.2.2 hx.1 hx.2.1 hx.2.2)
  exact ⟨N, fun i b f v h1 h2 h3 => hN i (b, f, v) ⟨h1, h2, h3⟩⟩

theorem famBoundMem {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {prems : List (Expr × Expr)}
    (h : ∀ p ∈ prems, ∃ n, SrcEvalDN Rule σ C n p.1 p.2) :
    ∃ N, ∀ p ∈ prems, SrcEvalDN Rule σ C N p.1 p.2 := by
  obtain ⟨N, hN⟩ := famBound (X := Expr × Expr) (Q := fun i x => prems[i]? = some x)
    (R := fun n x => SrcEvalDN Rule σ C n x.1 x.2) prems.length
    (fun i x hx => (List.getElem?_eq_some_iff.mp hx).1)
    (fun i x y hx hy => by rw [hx] at hy; exact Option.some.inj hy)
    (fun n m x hnm hx => hx.mono hnm) (fun i x hx => h x (List.mem_of_getElem? hx))
  refine ⟨N, fun p hp => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact hN i _ (List.getElem?_eq_getElem hi)


/-- **Every run has a bounded height** (`SrcEvalDN.toD`'s converse). -/
theorem SrcEvalD.toN {Rule : Expr → Expr → List (Expr × Expr) → Prop} {σ : EvalEnv}
    {C : Expr → Expr → Prop} {e v : Expr} (h : SrcEvalD Rule σ C e v) :
    ∃ n, SrcEvalDN Rule σ C n e v := by
  induction h
  case beta =>
    rename_i i1 i2 i3
    obtain ⟨n1, h1⟩ := i1
    obtain ⟨n2, h2⟩ := i2
    obtain ⟨n3, h3⟩ := i3
    refine ⟨n1 + n2 + n3 + 1, ?_⟩
    apply SrcEvalDN.beta <;> first | assumption | exact SrcEvalDN.mono ‹_› (by omega)
  case zeta =>
    rename_i i1 i2
    obtain ⟨n1, h1⟩ := i1
    obtain ⟨n2, h2⟩ := i2
    refine ⟨n1 + n2 + 1, ?_⟩
    apply SrcEvalDN.zeta <;> exact SrcEvalDN.mono ‹_› (by omega)
  case delta =>
    rename_i i1
    obtain ⟨n1, h1⟩ := i1
    refine ⟨n1 + 1, ?_⟩
    apply SrcEvalDN.delta <;> assumption
  case deltaRec =>
    rename_i i1 i2
    obtain ⟨n1, h1⟩ := famBound2 (g := fun a => a) i1
    obtain ⟨n2, h2⟩ := i2
    refine ⟨n1 + n2 + 1, ?_⟩
    apply SrcEvalDN.deltaRec <;> first
      | assumption
      | exact SrcEvalDN.mono ‹_› (by omega)
      | exact fun i a v ha hv => SrcEvalDN.mono (h1 i a v ha hv) (by omega)
  case constAtom => exact ⟨_, SrcEvalDN.constAtom (fuel := 0) ‹_›⟩
  case eta => exact ⟨_, SrcEvalDN.eta (fuel := 0) ‹_›⟩
  case ctor =>
    rename_i i1
    obtain ⟨n1, h1⟩ := famBound2 (g := fun a => a) i1
    refine ⟨n1 + 1, ?_⟩
    apply SrcEvalDN.ctor <;> assumption
  case casesIota =>
    rename_i i1 i2
    obtain ⟨n1, h1⟩ := i1
    obtain ⟨n2, h2⟩ := i2
    refine ⟨n1 + n2 + 1, ?_⟩
    apply SrcEvalDN.casesIota <;> first | assumption | exact SrcEvalDN.mono ‹_› (by omega)
  case casesLitZero =>
    rename_i i1 i2
    obtain ⟨n1, h1⟩ := i1
    obtain ⟨n2, h2⟩ := i2
    refine ⟨n1 + n2 + 1, ?_⟩
    apply SrcEvalDN.casesLitZero <;> first | assumption | exact SrcEvalDN.mono ‹_› (by omega)
  case casesLitSucc =>
    rename_i i1 i2
    obtain ⟨n1, h1⟩ := i1
    obtain ⟨n2, h2⟩ := i2
    refine ⟨n1 + n2 + 1, ?_⟩
    apply SrcEvalDN.casesLitSucc <;> first | assumption | exact SrcEvalDN.mono ‹_› (by omega)
  case casesProof =>
    rename_i i1 i2
    obtain ⟨n1, h1⟩ := i1
    obtain ⟨n2, h2⟩ := i2
    refine ⟨n1 + n2 + 1, ?_⟩
    apply SrcEvalDN.casesProof <;> first | assumption | exact SrcEvalDN.mono ‹_› (by omega)
  case quotMk =>
    rename_i i1
    obtain ⟨n1, h1⟩ := i1
    refine ⟨n1 + 1, ?_⟩
    apply SrcEvalDN.quotMk <;> assumption
  case quotLift =>
    rename_i i1 i2 i3
    obtain ⟨n1, h1⟩ := i1
    obtain ⟨n2, h2⟩ := i2
    obtain ⟨n3, h3⟩ := i3
    refine ⟨n1 + n2 + n3 + 1, ?_⟩
    apply SrcEvalDN.quotLift <;> first | assumption | exact SrcEvalDN.mono ‹_› (by omega)
  case recIota =>
    rename_i i1 i2 i3 i4
    obtain ⟨n1, h1⟩ := famBound2 (g := fun a => a) i1
    obtain ⟨n2, h2⟩ := i2
    obtain ⟨n3, h3⟩ := famBound2 i3
    obtain ⟨n4, h4⟩ := i4
    refine ⟨n1 + n2 + n3 + n4 + 1, ?_⟩
    apply SrcEvalDN.recIota <;> first
      | assumption
      | exact SrcEvalDN.mono ‹_› (by omega)
      | exact fun i a v ha hv => SrcEvalDN.mono (h1 i a v ha hv) (by omega)
      | exact fun i a v ha hv => SrcEvalDN.mono (h3 i a v ha hv) (by omega)
  case recIotaMut =>
    rename_i i1 i2 i3 i4
    obtain ⟨n1, h1⟩ := famBound2 (g := fun a => a) i1
    obtain ⟨n2, h2⟩ := i2
    obtain ⟨n3, h3⟩ := famBound3 i3
    obtain ⟨n4, h4⟩ := i4
    refine ⟨n1 + n2 + n3 + n4 + 1, ?_⟩
    apply SrcEvalDN.recIotaMut <;> first
      | assumption
      | exact SrcEvalDN.mono ‹_› (by omega)
      | exact fun i a v ha hv => SrcEvalDN.mono (h1 i a v ha hv) (by omega)
      | exact fun i b f v hb hf hv => SrcEvalDN.mono (h3 i b f v hb hf hv) (by omega)
  case recIotaNested =>
    rename_i i1 i2 i3 i4
    obtain ⟨n1, h1⟩ := famBound2 (g := fun a => a) i1
    obtain ⟨n2, h2⟩ := i2
    obtain ⟨n3, h3⟩ := famBound3 i3
    obtain ⟨n4, h4⟩ := i4
    refine ⟨n1 + n2 + n3 + n4 + 1, ?_⟩
    apply SrcEvalDN.recIotaNested <;> first
      | assumption
      | exact SrcEvalDN.mono ‹_› (by omega)
      | exact fun i a v ha hv => SrcEvalDN.mono (h1 i a v ha hv) (by omega)
      | exact fun i b f v hb hf hv => SrcEvalDN.mono (h3 i b f v hb hf hv) (by omega)
  case proj =>
    rename_i i1
    obtain ⟨n1, h1⟩ := i1
    refine ⟨n1 + 1, ?_⟩
    apply SrcEvalDN.proj <;> assumption
  case projProp =>
    rename_i i1
    obtain ⟨n1, h1⟩ := i1
    refine ⟨n1 + 1, ?_⟩
    apply SrcEvalDN.projProp <;> assumption
  case lit => exact ⟨_, SrcEvalDN.lit (fuel := 0)⟩
  case appCong =>
    rename_i i1 i2
    obtain ⟨n1, h1⟩ := i1
    obtain ⟨n2, h2⟩ := i2
    refine ⟨n1 + n2 + 1, ?_⟩
    apply SrcEvalDN.appCong <;> first | assumption | exact SrcEvalDN.mono ‹_› (by omega)
  case mdata =>
    rename_i i1
    obtain ⟨n1, h1⟩ := i1
    refine ⟨n1 + 1, ?_⟩
    exact SrcEvalDN.mdata h1
  case atom => exact ⟨_, SrcEvalDN.atom (fuel := 0) ‹_›⟩
  case head hr _ ih =>
    obtain ⟨n1, h1⟩ := famBoundMem ih
    exact ⟨n1 + 1, .head hr fun p hp => h1 p hp⟩

end EraseProof.Partial
