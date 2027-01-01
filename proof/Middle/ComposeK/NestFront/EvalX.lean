import Middle.ComposeK.NestFront.Rel
import Middle.ComposeK.NestFront.CorrCheck

/-!
# One evaluation of the source for both fronts

The kernel front evaluates the source with the operations of Lean's kernel on literals (`SrcEvalMA`), the front `.compiler` in unary arithmetic
(`SrcEval`). `SrcEvalX u` has the rules of both: those for the operations and for the constructors of `Nat` as literals hold only at `u = false`.
`srcEvalX_false` and `srcEvalX_true`: it is `SrcEvalMA` at `false` and `SrcEval` at `true`. So the simulation between a program with nested types and
its translation (`Sim.lean`, `SimCases.lean`) is proved once.
-/

open Lean Erasure EraseProof EraseProof.Machine AsmNat
open Pipeline.Spec

namespace Middle.NestFront

set_option autoImplicit true in
/-- **The evaluation of the source for both fronts.** The rules are those of `SrcEvalMA`, where they are explained. -/
inductive SrcEvalX (u : Bool) (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) : Lean.Expr → Lean.Expr → Prop
  | beta : ¬ ShortSpine σ (.app f a) → SrcEvalX u σ C f (.lam n A b bi) → SrcEvalX u σ C a a' →
      SrcEvalX u σ C (b.instantiate1' a') v → SrcEvalX u σ C (.app f a) v
  | zeta : SrcEvalX u σ C val val' → SrcEvalX u σ C (b.instantiate1' val') v → SrcEvalX u σ C (.letE n T val b nd) v
  | delta : kop u c = none → σ.unfold? c = some (ci, body) →
      SrcEvalX u σ C (Pure.instLevels ci.levelParams us body) v → SrcEvalX u σ C (.const c us) v
  | deltaRec {as vs : List Lean.Expr} : kop u c = none → findDecl σ.decls c = some ci → ci.isDefinition = true →
      σ.casesOn? c = none → σ.isAtom c = false → σ.axiomatized ci = false →
      σ.recPre? ci = some pre → 0 < lamArity pre → as.length = lamArity pre → as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalX u σ C a v) →
      C (mkAppN (.const c us) vs.toArray) (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) →
      SrcEvalX u σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
      SrcEvalX u σ C (mkAppN (.const c us) as.toArray) v
  | constAtom : σ.isAtom c = true → SrcEvalX u σ C (.const c us) (.const c us)
  | eta {as : List Lean.Expr} : σ.etaSpine? c us as = some e' → SrcEvalX u σ C (mkAppN (.const c us) as.toArray) e'
  | ctor {as vs : List Lean.Expr} : findDecl σ.decls c = some (.ctorInfo cv) → (u = false → cv.induct ≠ ``Nat) →
      as.length = cv.numParams + cv.numFields → as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalX u σ C a v) →
      SrcEvalX u σ C (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) vs.toArray)
  | casesIota {as : List Lean.Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalX u σ C m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalX u σ C (mkAppN alt fs.toArray) v →
      SrcEvalX u σ C (mkAppN (.const c us) as.toArray) v
  | casesLitZero {as : List Lean.Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalX u σ C m (.lit (.natVal 0)) → as[casesMajor iv + 1]? = some alt → SrcEvalX u σ C alt v →
      SrcEvalX u σ C (mkAppN (.const c us) as.toArray) v
  | casesLitSucc {as : List Lean.Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalX u σ C m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalX u σ C (.app alt (.lit (.natVal k))) v → SrcEvalX u σ C (mkAppN (.const c us) as.toArray) v
  | casesProof {as ps : List Lean.Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalX u σ C m mv → AtomSpine σ mv →
      casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
      σ.spineType? mv = some st → ps.length = cv.numParams →
      piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st →
      as[casesMajor iv + 1]? = some alt → SrcEvalX u σ C alt v →
      SrcEvalX u σ C (mkAppN (.const c us) as.toArray) v
  | quotMk : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → SrcEvalX u σ C a a' →
      SrcEvalX u σ C (mkAppN (.const c us) ([α, r, a] : List Lean.Expr).toArray) (mkAppN (.const c us) ([α, r, a'] : List Lean.Expr).toArray)
  | quotLift : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      SrcEvalX u σ C f (.lam x A b bi) → SrcEvalX u σ C q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray) →
      findDecl σ.decls c' = some (.quotInfo qv') → qv'.kind = .ctor →
      SrcEvalX u σ C (b.instantiate1' a) v →
      SrcEvalX u σ C (mkAppN (.const c us) ([α, r, β, f, h, q] : List Lean.Expr).toArray) v
  | recIota {ps ms mins mvs fs rfs ihvs : List Lean.Expr} : findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalX u σ C m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
        mi.ihs.map (fun h => (h.field, h.binders)) ≠
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
        SrcAtom m) →
      SrcEvalX u σ C maj mj → CtorValue σ T (natLitCtor mj) k fs → minors[k]? = some mi →
      mvs[k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalX u σ C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalX u σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalX u σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  | recIotaMut {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {ivs : List InductiveVal} {j : Nat} :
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
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalX u σ C m mv) →
      SrcEvalX u σ C maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalX u σ C (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalX u σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalX u σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  | recIotaNested {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {rvs : List RecursorVal}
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
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalX u σ C m mv) →
      SrcEvalX u σ C maj mj → rv.rules[k]? = some rl → RuleValue σ rl mj fs →
      minors[((rvs.take j).map (·.rules.length)).sum + k]? = some mi →
      mvs[((rvs.take j).map (·.rules.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalX u σ C (mkAppN (.const (blockRecName rv.all h.member) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalX u σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalX u σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  | recProof {ps ms is iws qs : List Lean.Expr} : u = false → findDecl σ.decls c = some (.recInfo rv) →
      rv.k = true → rv.all = [T] → T ≠ ``Nat → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) →
      rv.numIndices ≠ 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, mi.ihs = []) →
      ps.length = rv.numParams → ms.length = rv.numMotives → rv.numMinors = 1 →
      is.length = rv.numIndices → is.length = iws.length →
      (∀ (i : Nat) a w, is[i]? = some a → iws[i]? = some w → SrcEvalX u σ C a w) →
      SrcEvalX u σ C maj mj → AtomSpine σ mj →
      casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] →
      findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
      σ.spineType? mj = some st → qs.length = cv.numParams →
      piInst qs (Pure.instLevels cv.levelParams vs cv.type) = some st → litEqB st = true →
      SrcEvalX u σ C m v →
      SrcEvalX u σ C (mkAppN (.const c us) (ps ++ ms ++ [m] ++ is ++ [maj]).toArray) v
  | proj : SrcEvalX u σ C e m → CtorValue σ S m 0 fs → fs[i]? = some a → SrcEvalX u σ C (.proj S i e) a
  | projProp : σ.propInd S = true → SrcEvalX u σ C e m → (AtomSpine σ m ∨ PropProj σ m) →
      SrcEvalX u σ C (.proj S i e) (.proj S i m)
  | lit : SrcEvalX u σ C (.lit (.natVal k)) (.lit (.natVal k))
  | appCong : ¬ ShortSpine σ (.app f a) → (u = false → ¬ KernelFull (.app f' a')) → SrcEvalX u σ C f f' → ¬ BlocksCong σ f' →
      SrcEvalX u σ C a a' → SrcEvalX u σ C (.app f a) (.app f' a')
  | mdata : SrcEvalX u σ C e v → SrcEvalX u σ C (.mdata d e) v
  | atom : SrcAtom e → SrcEvalX u σ C e e
  | kernelConst : kop u c = some op → SrcEvalX u σ C (.const c us) (.const c us)
  | kernelOp {as : List Lean.Expr} {xs : List Nat} : kop u c = some op → as.length = op.ar → as.length = xs.length →
      (∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x → SrcEvalX u σ C a (.lit (.natVal x))) →
      resExprA σ c us xs (op.f xs) = some v → SrcEvalX u σ C (mkAppN (.const c us) as.toArray) v
  | natZero : u = false → SrcEvalX u σ C (.const ``Nat.zero us) (.lit (.natVal 0))
  | natSucc : u = false → SrcEvalX u σ C a (.lit (.natVal k)) →
      SrcEvalX u σ C (.app (.const ``Nat.succ us) a) (.lit (.natVal (k + 1)))
  | kernelOpApp {ys : List Nat} : ¬ ShortSpine σ (.app f a) → kop u c = some op → ys.length + 1 = op.ar →
      SrcEvalX u σ C f (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray) →
      SrcEvalX u σ C a (.lit (.natVal x)) →
      resExprA σ c us (ys ++ [x]) (op.f (ys ++ [x])) = some v → SrcEvalX u σ C (.app f a) v

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {e v : Lean.Expr}

/-! ## It is `SrcEvalMA` -/

theorem SrcEvalX.ofMA (h : SrcEvalMA σ C e v) : SrcEvalX false σ C e v := by
  induction h with
  | beta h1 _ _ _ i1 i2 i3 => exact .beta h1 i1 i2 i3
  | zeta _ _ i1 i2 => exact .zeta i1 i2
  | delta h1 h2 _ i => exact .delta h1 h2 i
  | deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ h12 _ i1 i2 => exact .deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 i1 h12 i2
  | constAtom h => exact .constAtom h
  | eta h => exact .eta h
  | ctor h1 h2 h3 h4 _ i => exact .ctor h1 (fun _ => h2) h3 h4 i
  | casesIota h1 h2 h3 _ h5 h6 _ i1 i2 => exact .casesIota h1 h2 h3 i1 h5 h6 i2
  | casesLitZero h1 h2 h3 h4 _ h6 _ i1 i2 => exact .casesLitZero h1 h2 h3 h4 i1 h6 i2
  | casesLitSucc h1 h2 h3 h4 _ h6 _ i1 i2 => exact .casesLitSucc h1 h2 h3 h4 i1 h6 i2
  | casesProof h1 h2 h3 _ h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ i1 i2 =>
    exact .casesProof h1 h2 h3 i1 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 i2
  | quotMk h1 h2 _ i => exact .quotMk h1 h2 i
  | quotLift h1 h2 _ _ h5 h6 _ i1 i2 i3 => exact .quotLift h1 h2 i1 i2 h5 h6 i3
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ h13 _ h15 h16 h17 h18 h19 _ _ i1 i2 i3 i4 =>
    exact .recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 i1 h13 i2 h15 h16 h17 h18 h19 i3 i4
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ _ h19 h20 h21 h22 h23 _ _ i1 i2 i3 i4 =>
    exact .recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 i1 i2 h19 h20 h21 h22 h23 i3 i4
  | recIotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ _ h19 h20 h21 h22 h23 h24 _ _ i1 i2 i3 i4 =>
    exact .recIotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 i1 i2 h19 h20 h21 h22 h23 h24 i3 i4
  | recProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ _ h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 _ i1 i2 i3 =>
    exact .recProof rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 i1 i2 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 i3
  | proj _ h2 h3 i => exact .proj i h2 h3
  | projProp h1 _ h3 i => exact .projProp h1 i h3
  | lit => exact .lit
  | appCong h1 h2 _ h4 _ i1 i2 => exact .appCong h1 (fun _ => h2) i1 h4 i2
  | mdata _ i => exact .mdata i
  | atom h => exact .atom h
  | kernelConst h => exact .kernelConst h
  | kernelOp h1 h2 h3 _ h5 i => exact .kernelOp h1 h2 h3 i h5
  | natZero => exact .natZero rfl
  | natSucc _ i => exact .natSucc rfl i
  | kernelOpApp h1 h2 h3 _ _ h6 i1 i2 => exact .kernelOpApp h1 h2 h3 i1 i2 h6

theorem SrcEvalX.toMA (h : SrcEvalX false σ C e v) : SrcEvalMA σ C e v := by
  induction h with
  | beta h1 _ _ _ i1 i2 i3 => exact .beta h1 i1 i2 i3
  | zeta _ _ i1 i2 => exact .zeta i1 i2
  | delta h1 h2 _ i => exact .delta h1 h2 i
  | deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ h12 _ i1 i2 => exact .deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 i1 h12 i2
  | constAtom h => exact .constAtom h
  | eta h => exact .eta h
  | ctor h1 h2 h3 h4 _ i => exact .ctor h1 (h2 rfl) h3 h4 i
  | casesIota h1 h2 h3 _ h5 h6 _ i1 i2 => exact .casesIota h1 h2 h3 i1 h5 h6 i2
  | casesLitZero h1 h2 h3 h4 _ h6 _ i1 i2 => exact .casesLitZero h1 h2 h3 h4 i1 h6 i2
  | casesLitSucc h1 h2 h3 h4 _ h6 _ i1 i2 => exact .casesLitSucc h1 h2 h3 h4 i1 h6 i2
  | casesProof h1 h2 h3 _ h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ i1 i2 =>
    exact .casesProof h1 h2 h3 i1 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 i2
  | quotMk h1 h2 _ i => exact .quotMk h1 h2 i
  | quotLift h1 h2 _ _ h5 h6 _ i1 i2 i3 => exact .quotLift h1 h2 i1 i2 h5 h6 i3
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ h13 _ h15 h16 h17 h18 h19 _ _ i1 i2 i3 i4 =>
    exact .recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 i1 h13 i2 h15 h16 h17 h18 h19 i3 i4
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ _ h19 h20 h21 h22 h23 _ _ i1 i2 i3 i4 =>
    exact .recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 i1 i2 h19 h20 h21 h22 h23 i3 i4
  | recIotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ _ h19 h20 h21 h22 h23 h24 _ _ i1 i2 i3 i4 =>
    exact .recIotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 i1 i2 h19 h20 h21 h22 h23 h24 i3 i4
  | recProof _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ _ h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 _ i1 i2 i3 =>
    exact .recProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 i1 i2 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 i3
  | proj _ h2 h3 i => exact .proj i h2 h3
  | projProp h1 _ h3 i => exact .projProp h1 i h3
  | lit => exact .lit
  | appCong h1 h2 _ h4 _ i1 i2 => exact .appCong h1 (h2 rfl) i1 h4 i2
  | mdata _ i => exact .mdata i
  | atom h => exact .atom h
  | kernelConst h => exact .kernelConst h
  | kernelOp h1 h2 h3 _ h5 i => exact .kernelOp h1 h2 h3 i h5
  | natZero => exact .natZero
  | natSucc _ _ i => exact .natSucc i
  | kernelOpApp h1 h2 h3 _ _ h6 i1 i2 => exact .kernelOpApp h1 h2 h3 i1 i2 h6

/-- **At `false` it is the evaluation of the kernel front.** -/
theorem srcEvalX_false : SrcEvalX false σ C e v ↔ SrcEvalMA σ C e v := ⟨SrcEvalX.toMA, SrcEvalX.ofMA⟩

/-! ## It is `SrcEval` -/

theorem SrcEvalX.ofSrc (h : SrcEval σ C e v) : SrcEvalX true σ C e v := by
  induction h with
  | beta h1 _ _ _ i1 i2 i3 => exact .beta h1 i1 i2 i3
  | zeta _ _ i1 i2 => exact .zeta i1 i2
  | delta h2 _ i => exact .delta rfl h2 i
  | deltaRec h2 h3 h4 h5 h6 h7 h8 h9 h10 _ h12 _ i1 i2 => exact .deltaRec rfl h2 h3 h4 h5 h6 h7 h8 h9 h10 i1 h12 i2
  | constAtom h => exact .constAtom h
  | eta h => exact .eta h
  | ctor h1 h3 h4 _ i => exact .ctor h1 (fun h => by cases h) h3 h4 i
  | casesIota h1 h2 h3 _ h5 h6 _ i1 i2 => exact .casesIota h1 h2 h3 i1 h5 h6 i2
  | casesLitZero h1 h2 h3 h4 _ h6 _ i1 i2 => exact .casesLitZero h1 h2 h3 h4 i1 h6 i2
  | casesLitSucc h1 h2 h3 h4 _ h6 _ i1 i2 => exact .casesLitSucc h1 h2 h3 h4 i1 h6 i2
  | casesProof h1 h2 h3 _ h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ i1 i2 =>
    exact .casesProof h1 h2 h3 i1 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 i2
  | quotMk h1 h2 _ i => exact .quotMk h1 h2 i
  | quotLift h1 h2 _ _ h5 h6 _ i1 i2 i3 => exact .quotLift h1 h2 i1 i2 h5 h6 i3
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ h13 _ h15 h16 h17 h18 h19 _ _ i1 i2 i3 i4 =>
    exact .recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 i1 h13 i2 h15 h16 h17 h18 h19 i3 i4
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ _ h19 h20 h21 h22 h23 _ _ i1 i2 i3 i4 =>
    exact .recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 i1 i2 h19 h20 h21 h22 h23 i3 i4
  | recIotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ _ h19 h20 h21 h22 h23 h24 _ _ i1 i2 i3 i4 =>
    exact .recIotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 i1 i2 h19 h20 h21 h22 h23 h24 i3 i4
  | proj _ h2 h3 i => exact .proj i h2 h3
  | projProp h1 _ h3 i => exact .projProp h1 i h3
  | lit => exact .lit
  | appCong h1 _ h4 _ i1 i2 => exact .appCong h1 (fun h => by cases h) i1 h4 i2
  | mdata _ i => exact .mdata i
  | atom h => exact .atom h

theorem SrcEvalX.toSrc (h : SrcEvalX true σ C e v) : SrcEval σ C e v := by
  induction h with
  | beta h1 _ _ _ i1 i2 i3 => exact .beta h1 i1 i2 i3
  | zeta _ _ i1 i2 => exact .zeta i1 i2
  | delta _ h2 _ i => exact .delta h2 i
  | deltaRec _ h2 h3 h4 h5 h6 h7 h8 h9 h10 _ h12 _ i1 i2 => exact .deltaRec h2 h3 h4 h5 h6 h7 h8 h9 h10 i1 h12 i2
  | constAtom h => exact .constAtom h
  | eta h => exact .eta h
  | ctor h1 _ h3 h4 _ i => exact .ctor h1 h3 h4 i
  | casesIota h1 h2 h3 _ h5 h6 _ i1 i2 => exact .casesIota h1 h2 h3 i1 h5 h6 i2
  | casesLitZero h1 h2 h3 h4 _ h6 _ i1 i2 => exact .casesLitZero h1 h2 h3 h4 i1 h6 i2
  | casesLitSucc h1 h2 h3 h4 _ h6 _ i1 i2 => exact .casesLitSucc h1 h2 h3 h4 i1 h6 i2
  | casesProof h1 h2 h3 _ h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ i1 i2 =>
    exact .casesProof h1 h2 h3 i1 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 i2
  | quotMk h1 h2 _ i => exact .quotMk h1 h2 i
  | quotLift h1 h2 _ _ h5 h6 _ i1 i2 i3 => exact .quotLift h1 h2 i1 i2 h5 h6 i3
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ h13 _ h15 h16 h17 h18 h19 _ _ i1 i2 i3 i4 =>
    exact .recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 i1 h13 i2 h15 h16 h17 h18 h19 i3 i4
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ _ h19 h20 h21 h22 h23 _ _ i1 i2 i3 i4 =>
    exact .recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 i1 i2 h19 h20 h21 h22 h23 i3 i4
  | recIotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ _ h19 h20 h21 h22 h23 h24 _ _ i1 i2 i3 i4 =>
    exact .recIotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 i1 i2 h19 h20 h21 h22 h23 h24 i3 i4
  | recProof h => cases h
  | proj _ h2 h3 i => exact .proj i h2 h3
  | projProp h1 _ h3 i => exact .projProp h1 i h3
  | lit => exact .lit
  | appCong h1 _ _ h4 _ i1 i2 => exact .appCong h1 i1 h4 i2
  | mdata _ i => exact .mdata i
  | atom h => exact .atom h
  | kernelConst h => cases h
  | kernelOp h => cases h
  | natZero h => cases h
  | natSucc h => cases h
  | kernelOpApp _ h => cases h

/-- **At `true` it is the evaluation in unary arithmetic.** -/
theorem srcEvalX_true : SrcEvalX true σ C e v ↔ SrcEval σ C e v := ⟨SrcEvalX.toSrc, SrcEvalX.ofSrc⟩

end Middle.NestFront
