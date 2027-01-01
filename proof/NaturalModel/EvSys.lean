import EraseProof.Test.LBEval

/-!
# Evaluation systems of λ□

The realizability models of `RealDisp.lean` and `Struct3` use an evaluation of λ□ through its laws
only. `EvSys fl lenv` is an evaluation relation with these laws, so that one development serves

* `EvSys.lb`: MetaRocq's weak call-by-value evaluation `LBEval fl lenv` (the default instance);
* the evaluation with the run-time numbers (`LBEvalS`, in `Tower/EvStrict.lean`), in which some
  constants without a body are computed on encoded numbers.

`EvStep ax axK axStep betaOK E` is one layer of evaluation: the rules of `LBEval` with the relation
`E` at the premises, the rules of the constants that the system computes (`axConst`, `axApp`), and a
condition `betaOK na b` on the `λ`s that are applied. A system is a deterministic relation `Ev`
that is the same as one layer over itself (`step`) and whose results evaluate to themselves
(`idem`).
-/

namespace EraseProof

/-- One layer of evaluation over the relation `E`. -/
inductive EvStep (fl : WcbvFlags) (lenv : GlobalDeclarations) (ax : LBTerm → Prop)
    (axK : Kername → Prop) (axStep : LBTerm → LBTerm → LBTerm → Prop)
    (betaOK : BinderName → LBTerm → Prop) (E : LBTerm → LBTerm → Prop) : LBTerm → LBTerm → Prop
  | box : E a .box → E t t' → EvStep fl lenv ax axK axStep betaOK E (.app a t) .box
  | beta : E f (.lambda na b) → E a a' → E (csubst a' 0 b) res → betaOK na b →
      EvStep fl lenv ax axK axStep betaOK E (.app f a) res
  | zeta : E b0 b0' → E (csubst b0' 0 b1) res →
      EvStep fl lenv ax axK axStep betaOK E (.letIn na b0 b1) res
  | iota : fl.with_constructor_as_block = false →
      E discr (mkApps (.construct ind c []) args) →
      ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl) →
      brs[c]? = some br → args.length = pars + cdecl.nargs →
      (args.drop pars).length = br.1.length →
      E (iotaRed pars args br) res →
      EvStep fl lenv ax axK axStep betaOK E (.case (ind, pars) discr brs) res
  | iotaBlock : fl.with_constructor_as_block = true →
      E discr (.construct ind c args) →
      ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl) →
      brs[c]? = some br → args.length = pars + cdecl.nargs →
      (args.drop pars).length = br.1.length →
      E (iotaRed pars args br) res →
      EvStep fl lenv ax axK axStep betaOK E (.case (ind, pars) discr brs) res
  | iotaSing : fl.with_prop_case = true → E discr .box →
      indIsPropAndPars lenv ind = some (true, pars) → brs = [(n, f)] →
      E (substl (List.replicate n.length .box) f) res →
      EvStep fl lenv ax axK axStep betaOK E (.case (ind, pars) discr brs) res
  | fix : fl.with_guarded_fix = true →
      E f (mkApps (.fix mfix idx) argsv) → E a av →
      cunfoldFix mfix idx = some (argsv.length, fn) →
      E (.app (mkApps fn argsv) av) res → EvStep fl lenv ax axK axStep betaOK E (.app f a) res
  | fixValue : fl.with_guarded_fix = true →
      E f (mkApps (.fix mfix idx) argsv) → E a av →
      cunfoldFix mfix idx = some (narg, fn) → argsv.length < narg →
      EvStep fl lenv ax axK axStep betaOK E (.app f a) (.app (mkApps (.fix mfix idx) argsv) av)
  | fix' : fl.with_guarded_fix = false → E f (.fix mfix idx) →
      cunfoldFix mfix idx = some (narg, fn) → E a av →
      E (.app fn av) res → EvStep fl lenv ax axK axStep betaOK E (.app f a) res
  | delta : lookupConst lenv c = some decl → decl.cst_body = some body →
      E body res → EvStep fl lenv ax axK axStep betaOK E (.const c) res
  | proj : fl.with_constructor_as_block = false →
      E discr (mkApps (.construct p.indType 0 []) args) →
      ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl) →
      args.length = p.paramCount + cdecl.nargs → args[p.paramCount + p.fieldIdx]? = some a →
      E a res → EvStep fl lenv ax axK axStep betaOK E (.proj p discr) res
  | projBlock : fl.with_constructor_as_block = true →
      E discr (.construct p.indType 0 args) →
      ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl) →
      args.length = p.paramCount + cdecl.nargs → args[p.paramCount + p.fieldIdx]? = some a →
      E a res → EvStep fl lenv ax axK axStep betaOK E (.proj p discr) res
  | projProp : fl.with_prop_case = true → E discr .box →
      indIsPropAndPars lenv p.indType = some (true, p.paramCount) →
      EvStep fl lenv ax axK axStep betaOK E (.proj p discr) .box
  | construct : fl.with_constructor_as_block = false →
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) →
      E f (mkApps (.construct ind c []) args) →
      args.length < mdecl.npars + cdecl.nargs → E a a' →
      EvStep fl lenv ax axK axStep betaOK E (.app f a) (.app (mkApps (.construct ind c []) args) a')
  | constructBlock : fl.with_constructor_as_block = true →
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) →
      args.length = mdecl.npars + cdecl.nargs → List.Forall₂ E args args' →
      EvStep fl lenv ax axK axStep betaOK E (.construct ind c args) (.construct ind c args')
  | appCong : E f f' →
      (isLambdaT f' || (if fl.with_guarded_fix then isFixApp f' else isFixT f') || isBoxT f' ||
        isConstructApp f' || isPrimApp f') = false →
      E a a' → ¬ ax f' → EvStep fl lenv ax axK axStep betaOK E (.app f a) (.app f' a')
  | prim : EvStep fl lenv ax axK axStep betaOK E (.prim p) (.prim p)
  | atom : lbAtom fl lenv t = true → EvStep fl lenv ax axK axStep betaOK E t t
  /-- A computed constant is a value. -/
  | axConst : axK c → EvStep fl lenv ax axK axStep betaOK E (.const c) (.const c)
  /-- The application of a partially applied computed constant. -/
  | axApp : E f f' → ax f' → E a a' → axStep f' a' r →
      EvStep fl lenv ax axK axStep betaOK E (.app f a) r

/-- **An evaluation of λ□** with the laws that the realizability models use. -/
class EvSys (fl : WcbvFlags) (lenv : GlobalDeclarations) where
  /-- Evaluation. -/
  Ev : LBTerm → LBTerm → Prop
  /-- The partial applications of computed constants. -/
  ax : LBTerm → Prop
  /-- The computed constants that are values. -/
  axK : Kername → Prop
  /-- One more argument for a partial application. -/
  axStep : LBTerm → LBTerm → LBTerm → Prop
  /-- The `λ`s that can be applied. -/
  betaOK : BinderName → LBTerm → Prop
  /-- Every `λ` with an anonymous binder can be applied. -/
  betaOK_anon : ∀ b, betaOK .anon b
  /-- Every `λ` whose body is not an application of its variable can be applied. -/
  betaOK_head : ∀ na b, headOf b ≠ .bvar 0 → betaOK na b
  /-- The head of a partial application is a constant without a body. -/
  ax_head : ∀ {t}, ax t → ∃ c, headOf t = .const c ∧ lookupConst lenv c = some ⟨none⟩
  /-- A computed constant has no body. -/
  axK_none : ∀ {c}, axK c → lookupConst lenv c = some ⟨none⟩
  /-- Evaluation is one layer over itself. -/
  step : ∀ {t v}, Ev t v ↔ EvStep fl lenv ax axK axStep betaOK Ev t v
  /-- A result evaluates to itself. -/
  idem : ∀ {t v}, Ev t v → Ev v v
  /-- A term has at most one value. -/
  det : ∀ {t v v'}, Ev t v → Ev t v' → v = v'

/-- **Weak call-by-value evaluation** `LBEval fl lenv`, the default system. -/
@[reducible] instance EvSys.lb (fl : WcbvFlags) (lenv : GlobalDeclarations) : EvSys fl lenv where
  Ev := LBEval fl lenv
  ax _ := False
  axK _ := False
  axStep _ _ _ := False
  betaOK _ _ := True
  betaOK_anon _ := trivial
  betaOK_head _ _ _ := trivial
  ax_head h := h.elim
  axK_none h := h.elim
  step := by
    intro t v
    constructor
    · intro h
      cases h with
      | box a b => exact .box a b
      | beta a b c => exact .beta a b c trivial
      | zeta a b => exact .zeta a b
      | iota a b c d e f g => exact .iota a b c d e f g
      | iotaBlock a b c d e f g => exact .iotaBlock a b c d e f g
      | iotaSing a b c d e => exact .iotaSing a b c d e
      | fix a b c d e => exact .fix a b c d e
      | fixValue a b c d e => exact .fixValue a b c d e
      | fix' a b c d e => exact .fix' a b c d e
      | delta a b c => exact .delta a b c
      | proj a b c d e f => exact .proj a b c d e f
      | projBlock a b c d e f => exact .projBlock a b c d e f
      | projProp a b c => exact .projProp a b c
      | construct a b c d e => exact .construct a b c d e
      | constructBlock a b c d => exact .constructBlock a b c d
      | appCong a b c => exact .appCong a b c id
      | prim => exact .prim
      | atom a => exact .atom a
    · intro h
      cases h with
      | box a b => exact .box a b
      | beta a b c _ => exact .beta a b c
      | zeta a b => exact .zeta a b
      | iota a b c d e f g => exact .iota a b c d e f g
      | iotaBlock a b c d e f g => exact .iotaBlock a b c d e f g
      | iotaSing a b c d e => exact .iotaSing a b c d e
      | fix a b c d e => exact .fix a b c d e
      | fixValue a b c d e => exact .fixValue a b c d e
      | fix' a b c d e => exact .fix' a b c d e
      | delta a b c => exact .delta a b c
      | proj a b c d e f => exact .proj a b c d e f
      | projBlock a b c d e f => exact .projBlock a b c d e f
      | projProp a b c => exact .projProp a b c
      | construct a b c d e => exact .construct a b c d e
      | constructBlock a b c d => exact .constructBlock a b c d
      | appCong a b c _ => exact .appCong a b c
      | prim => exact .prim
      | atom a => exact .atom a
      | axConst h => exact h.elim
      | axApp _ h _ _ => exact h.elim
  idem := LBEval.idem
  det := Test.LBEval.deterministic

namespace EvSys

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} (S : EvSys fl lenv)

/-- A partial application of a computed constant is none of the values that an application
inspects. -/
theorem ax_ne {t : LBTerm} (h : S.ax t) :
    (∀ na b, t ≠ .lambda na b) ∧ t ≠ .box ∧ (∀ m i as, t ≠ mkApps (.fix m i) as) ∧
      (∀ i c as, t ≠ mkApps (.construct i c []) as) := by
  obtain ⟨c, hc, -⟩ := S.ax_head h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro na b rfl; simp [headOf] at hc
  · rintro rfl; simp [headOf] at hc
  · rintro m i as rfl; simp [headOf_mkApps, headOf] at hc
  · rintro i c as rfl; simp [headOf_mkApps, headOf] at hc

/-- **An application evaluates through the values of its parts.** -/
theorem appSplit {f a r : LBTerm} :
    S.Ev (.app f a) r ↔ ∃ wf wa, S.Ev f wf ∧ S.Ev a wa ∧ S.Ev (.app wf wa) r := by
  constructor
  · intro h
    cases S.step.1 h with
    | box hf ha => exact ⟨_, _, hf, ha, S.step.2 (.box (S.idem hf) (S.idem ha))⟩
    | beta hf ha hr ho => exact ⟨_, _, hf, ha, S.step.2 (.beta (S.idem hf) (S.idem ha) hr ho)⟩
    | fix hg hf ha hu hr =>
      exact ⟨_, _, hf, ha, S.step.2 (.fix hg (S.idem hf) (S.idem ha) hu hr)⟩
    | fixValue hg hf ha hu hlt =>
      exact ⟨_, _, hf, ha, S.step.2 (.fixValue hg (S.idem hf) (S.idem ha) hu hlt)⟩
    | fix' hg hf hu ha hr =>
      exact ⟨_, _, hf, ha, S.step.2 (.fix' hg (S.idem hf) hu (S.idem ha) hr)⟩
    | construct hb hl hf hlt ha =>
      exact ⟨_, _, hf, ha, S.step.2 (.construct hb hl (S.idem hf) hlt (S.idem ha))⟩
    | appCong hf hc ha hn =>
      exact ⟨_, _, hf, ha, S.step.2 (.appCong (S.idem hf) hc (S.idem ha) hn)⟩
    | atom ha => simp [lbAtom] at ha
    | axApp hf hx ha hr => exact ⟨_, _, hf, ha, S.step.2 (.axApp (S.idem hf) hx (S.idem ha) hr)⟩
  · rintro ⟨wf, wa, hf, ha, h⟩
    have ef : ∀ {x}, S.Ev wf x → x = wf := fun h => S.det h (S.idem hf)
    have ea : ∀ {x}, S.Ev wa x → x = wa := fun h => S.det h (S.idem ha)
    refine S.step.2 ?_
    cases S.step.1 h with
    | box hf' ha' => exact .box (ef hf' ▸ hf) ha
    | beta hf' ha' hr ho => exact .beta (ef hf' ▸ hf) (ea ha' ▸ ha) hr ho
    | fix hg hf' ha' hu hr => exact .fix hg (ef hf' ▸ hf) (ea ha' ▸ ha) hu hr
    | fixValue hg hf' ha' hu hlt => exact .fixValue hg (ef hf' ▸ hf) (ea ha' ▸ ha) hu hlt
    | fix' hg hf' hu ha' hr => exact .fix' hg (ef hf' ▸ hf) hu (ea ha' ▸ ha) hr
    | construct hb hl hf' hlt ha' => exact .construct hb hl (ef hf' ▸ hf) hlt (ea ha' ▸ ha)
    | appCong hf' hc ha' hn => exact .appCong (ef hf' ▸ hf) hc (ea ha' ▸ ha) hn
    | atom ha => simp [lbAtom] at ha
    | axApp hf' hx ha' hr => exact .axApp (ef hf' ▸ hf) hx (ea ha' ▸ ha) hr

end EvSys

end EraseProof
