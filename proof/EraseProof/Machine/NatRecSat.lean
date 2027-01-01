import EraseProof.Machine.K1NoLimbs

/-!
# The erasure relation `ErasesMR`, with a saturation premise for `Nat.rec`

`ErasesM.natRec` (`Pipeline/Spec/Machine.lean`) relates a short `Nat.rec` spine, i.e. one with
missing arguments, to the λ□ constant `Nat.rec` applied to its erased arguments. The source
evaluates the short spine by `SrcEvalM.eta` to a λ, λ□ the application to a partial fixpoint, so
the `eta` case of the simulation is false there. `ErasesMR`, `ErasesAltMR` are the
relations `ErasesM`, `ErasesAltM` with the saturation premise
`rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ as.length` in the rule
`natRec`, as `recLet` and `recFix` have through their length premises (the eraser η-expands a
short spine before `visitRec`, `withAppEtaToMinArity`). Every other rule is that of `ErasesM`.
The comments call `ErasesMR` the corrected relation.

`ErasesMR.toM`: `ErasesMR` is contained in `ErasesM`. `simMR_eta`, `simMR_etaNatRec`: the `eta`
case of the simulation for `ErasesMR`, at every head and at the recursor of `Nat`.

Counterpart: MetaRocq's `erases` (`MR E/Extract.v:88`; MetaRocq erases a recursor application by the
`tFix` of its block; no saturation premise is needed there, the recursor being a fixpoint).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open LcnfProof.PassB.N
open Metalean (Defeq TypeEq IsType CtxWF)

namespace EraseProof.Machine

/-- The premise of `ErasesMR.natRec` on the motive is kept by a map that keeps `□` (lifting,
substitution, level instantiation of the λ□ side). -/
theorem natRecMotive_map {as' : List LBTerm} {g : LBTerm → LBTerm} (hg : g .box = .box) {k : Nat}
    (h : ∀ m, as'[k]? = some m → m = .box) : ∀ m, (as'.map g)[k]? = some m → m = .box := by
  intro m hm
  rw [List.getElem?_map] at hm
  cases h' : as'[k]? with
  | none => rw [h'] at hm; cases hm
  | some m0 =>
    rw [h'] at hm
    cases hm
    rw [h m0 h', hg]

/-- The premise of `ErasesMR.natRec` on the motive is kept by appending arguments. -/
theorem natRecMotive_append {as' bs : List LBTerm} {k : Nat} (hk : k < as'.length)
    (h : ∀ m, as'[k]? = some m → m = .box) : ∀ m, (as' ++ bs)[k]? = some m → m = .box := by
  intro m hm
  rw [List.getElem?_append_left hk] at hm
  exact h m hm

/-- The premise of `ErasesMR.natRec` on the motive, from a spine with more arguments. -/
theorem natRecMotive_of_append {as' bs : List LBTerm} {k : Nat}
    (h : ∀ m, (as' ++ bs)[k]? = some m → m = .box) : ∀ m, as'[k]? = some m → m = .box := by
  intro m hm
  have hk : k < as'.length := (List.getElem?_eq_some_iff.mp hm).1
  exact h m (by rw [List.getElem?_append_left hk]; exact hm)


mutual
/-- The erasure relation. `σ` gives the atoms (erased only to `□`), the constructors and the
recognized `casesOn` constants. Constructor and `casesOn` spines are erased as a whole (λ□
`construct` applied to parameters, fields and extra arguments; λ□ `case` on the major with one
alternative per constructor, applied to the extra arguments); spines with fewer arguments than
the arity erase as their η-expansion; a `casesOn` on a one-constructor inductive with
erasable fields may erase as its reduced form (`casesReduced`, as the eraser emits it when the
discriminant's sort may be zero). `Quot.mk α r a` erases as its element and `Quot.lift α r β f h q`
as `f` applied to `q`. A recursor spine erases as the fixpoint of its block over its
let-bound minors, as the eraser emits it, or with closed minors substituted (`recLet`,
`recFix`). A constant erased through its compiled pre-definition erases as a λ□ constant (`const`) or
as its fixpoint (`constFix`), and a recursive call inside the fixpoint body as the fix variable
(`fixVar`). Constructors of `Prop` inductives and eliminations of
inductives that are not subsingletons have no rule but `box`, as in MetaRocq. Reference: MetaRocq's
`erases` (`MR E/Extract.v:88`). -/
inductive ErasesMR {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) : {n : Nat} → Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n → Lean.Expr →
    LBTerm → Prop
  /-- MetaRocq's `erases_tRel` (`MR E/Extract.v:89`; the line numbers below are in this file). -/
  | bvar : ErasesMR E B lps σ Γ Δ (.bvar i) (.bvar i)
  /-- MetaRocq's `erases_tVar` (`:90`), the traversal's free variables. -/
  | fvar : ErasesMR E B lps σ Γ Δ (.fvar x) (.fvar x)
  /-- MetaRocq's `erases_tLambda` (`:93`); the binder's translation is a type (lean4lean's `TrExprS.lam`
  requires `IsType` likewise). -/
  | lam : TrM E B lps Γ Δ A A' → E[Γ] ⊢ A' typ → ErasesMR E B lps σ (Γ.snoc A') (Δ.pushLam none) b b' →
      ErasesMR E B lps σ Γ Δ (.lam x A b bi) (.lambda (binderNameOf x) b')
  /-- MetaRocq's `erases_tLetIn` (`:96`); the value's translation is typed (lean4lean's
  `TrExprS.letE` requires lean4lean's `HasType` likewise). -/
  | letE : TrM E B lps Γ Δ v v₀ → (∃ T, E[Γ] ⊢ v₀ : T) → ErasesMR E B lps σ Γ Δ v v' →
      ErasesMR E B lps σ Γ ((none, .vlet v₀) :: Δ) b b' →
      ErasesMR E B lps σ Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b')
  /-- MetaRocq's `erases_tApp` (`:101`), heads other than constructors and `casesOn`. -/
  | app : ¬ SpecialSpine σ f → ErasesMR E B lps σ Γ Δ f f' → ErasesMR E B lps σ Γ Δ a a' →
      ErasesMR E B lps σ Γ Δ (.app f a) (.app f' a')
  /-- MetaRocq's `erases_tConst` (`:104`), for constants that are neither atoms nor special nor recursors. -/
  | const : σ.isAtom c = false → specialArity σ c = none →
      (∀ rv, findDecl σ.decls c ≠ some (.recInfo rv)) →
      ErasesMR E B lps σ Γ Δ (.const c us) (.const (toKername c))
  /-- Inside the fixpoint body of a constant erased through its compiled pre-definition, a
  recursive call: the constant erases to the fix variable `x` (`visitConst`,
  `LeanToLambdaBox/Erasure.lean:940`), a fix-variable local of `Δ` (`MLDecl.vfix`) that stands
  for the constant's translation at the call's levels; `mkDef` abstracts it. -/
  | fixVar {t : Metalean.Expr ζ lps.length n} :
      σ.isAtom c = false → TrM E B lps Γ Δ (.const c us) t → Δ.findFix x = some t →
      ErasesMR E B lps σ Γ Δ (.const c us) (.fvar x)
  /-- A definition, not a recognized `casesOn`, erased through its compiled pre-definition `pre`,
  as its λ□ fixpoint (the form the unfolding of a fixpoint substitutes for the recursive calls): one
  definition for each member of the block `ms` of `c` (`FixBlock`; one member for a definition that is
  alone in its block), named after it, recursive-argument index 0, whose body abstracts the fix
  variables of the block from an erasure of the member's pre-definition at the constant's levels `us`,
  in which the fix variable of a member stands for the member's translation (`fixCtx`); the fixpoint is
  closed, without free variables. Reference: MetaRocq's `erases_tFix` (`MR E/Extract.v:122`). -/
  | constFix {ms : List (FixMember ζ lps.length)} {i : Nat} {m : FixMember ζ lps.length} :
      findDecl σ.decls c = some ci → ci.isDefinition = true → σ.casesOn? c = none →
      σ.isAtom c = false → σ.axiomatized ci = false → σ.recPre? ci = some pre →
      FixBlock E B lps σ ci.levelParams us ms → ms[i]? = some m → m.name = c →
      (∀ m' ∈ ms, ErasesMR E B lps σ .nil (fixCtx ms) (Pure.instLevels ci.levelParams us m'.pre) m'.b) →
      closedn 0 (.fix (fixDefs ms) i) = true → (∀ y, hasFVar y (.fix (fixDefs ms) i) = false) →
      ErasesMR E B lps σ Γ Δ (.const c us) (.fix (fixDefs ms) i)
  /-- MetaRocq's `erases_tConstruct` (`:106`, for a constructor whose inductive is not in `Prop`)
  under applications; the parameters stay arguments. -/
  | ctor {as : List Lean.Expr} {as' : List LBTerm} :
      findDecl σ.decls c = some (.ctorInfo cv) → cv.induct ≠ ``Nat → ¬ PropInductive E B cv.induct →
      IndIdOf σ cv.induct = some iid →
      cv.numParams + cv.numFields ≤ as.length → as.length = as'.length →
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → ErasesMR E B lps σ Γ Δ a a') →
      ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) (mkApps (.construct iid cv.cidx List.nil) as')
  /-- MetaRocq's `erases_tCase` (`:111`, `Subsingleton`): `casesOn` with at least its arity, not reduced at
  erasure time (`CasesReduced`); parameters, motive and indices are dropped; alternatives under their
  fields' binders. -/
  | cases {pre alts extra : List Lean.Expr} {brs : List (List BinderName × LBTerm)} {extra' : List LBTerm} :
      σ.casesOn? c = some iv → iv.name ≠ ``Nat → ¬ CasesReduced iv us → Subsingleton E B iv.name →
      IndIdOf σ iv.name = some iid →
      pre.length = casesMajor iv → alts.length = iv.ctors.length →
      ErasesMR E B lps σ Γ Δ maj maj' →
      brs.length = alts.length → (∀ (i : Nat) cn, iv.ctors[i]? = some cn → (ctorFields σ cn).isSome) →
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → ErasesAltMR E B lps σ Γ Δ k alt br) →
      extra.length = extra'.length →
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' → ErasesMR E B lps σ Γ Δ a a') →
      ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ alts ++ extra).toArray)
        (mkApps (.case (iid, iv.numParams) maj' brs) extra')
  /-- The reduced form of a `casesOn` on a one-constructor inductive whose fields are erasable
  (`FieldsErasable`): the erased alternative applied to `□` for each field and to the extra
  arguments; the discriminant is not erased (`visitCases`, `LeanToLambdaBox/Erasure.lean:870`;
  MetaRocq's `eval_iota_sing`, `MR E/EWcbvEval.v:162`, at erasure time). The eraser emits it exactly when
  `CasesReduced` (the discriminant's sort may be zero); the rule does not read the `casesOn`'s
  levels, so it is stable under universe instantiation (`ErasesMR.instLevels`). Constructors with
  index fields are not modelled (excluded from the fragment by `Erasure.collectDeps`). -/
  | casesReduced {pre extra : List Lean.Expr} {extra' : List LBTerm} :
      σ.casesOn? c = some iv → FieldsErasable E B iv.name →
      iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) →
      (indexFields cv.numParams cv.type).all (·.isNone) = true →
      pre.length = casesMajor iv → ErasesMR E B lps σ Γ Δ alt alt' →
      extra.length = extra'.length →
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' → ErasesMR E B lps σ Γ Δ a a') →
      ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ extra).toArray)
        (mkApps alt' (List.replicate cv.numFields .box ++ extra'))
  /-- A spine with an arity (`specialArity`) and missing arguments erases as its η-expansion
  (`EvalEnv.etaSpine?`; `withAppEtaToMinArity`). -/
  | eta {as : List Lean.Expr} : σ.etaSpine? c us as = some e' → ErasesMR E B lps σ Γ Δ e' t →
      ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) t
  /-- MetaRocq's `erases_tProj` (`:118`, `Subsingleton`), on a structure whose block is in `Prop` or whose
  declared sort is never zero: a block whose level may be both `0` and not `0` (sort `Sort u`) is
  not propositional in λ□, while its projection out of a proof erased to `□` would need λ□'s
  `projProp` (the `casesOn` counterpart is `¬ CasesReduced`). -/
  | proj : Subsingleton E B S → IndIdOf σ S = some iid → findDecl σ.decls S = some (.inductInfo iv) →
      (PropInductive E B S ∨ ∃ n u, arityShape iv.type = some (n, u) ∧ u.isNeverZero = true) →
      ErasesMR E B lps σ Γ Δ e e' →
      ErasesMR E B lps σ Γ Δ (.proj S i e) (.proj ⟨iid, iv.numParams, i⟩ e')
  /-- A `Nat` literal at most `machineMaxLiteral` under `nat := .machine` (`visitLiteral`,
  `LeanToLambdaBox/Erasure.lean:1039`): the `primInt` of the literal. -/
  | litSmall : k ≤ Erasure.machineMaxLiteral → ErasesMR E B lps σ Γ Δ (.lit (.natVal k)) (primN k)
  /-- A `Nat` literal above `machineMaxLiteral`: the erasure of its limb split
  (`Erasure.natLimbSplit`, `Nat.add (Nat.shiftLeft hi 62) lo`), which λ□ evaluates through the
  realised axioms (`visitLiteral`, `LeanToLambdaBox/Erasure.lean:1042`). -/
  | litBig : Erasure.machineMaxLiteral < k → ErasesMR E B lps σ Γ Δ (Erasure.natLimbSplit k) t →
      ErasesMR E B lps σ Γ Δ (.lit (.natVal k)) t
  /-- A `Nat` literal erases to its λ□ value `enc k` (a `primInt` up to `smallMax`, a λ over the
  limbs above): the erasure of a literal value. It coincides with `litSmall` up to `smallMax`;
  above, the eraser emits the limb split (`litBig`), whose λ□ value is `enc k`. -/
  | litVal : ErasesMR E B lps σ Γ Δ (.lit (.natVal k)) (enc k)
  /-- `Nat.zero` erases as the literal `0` (`visitConstructor`,
  `LeanToLambdaBox/Erasure.lean:1205`). -/
  | natZero : ErasesMR E B lps σ Γ Δ (.const ``Nat.zero us) (primN 0)
  /-- `Nat.succ a` erases as `Nat.add a 1` (`visitConstructor`,
  `LeanToLambdaBox/Erasure.lean:1209`). -/
  | natSucc : ErasesMR E B lps σ Γ Δ a a' →
      ErasesMR E B lps σ Γ Δ (.app (.const ``Nat.succ us) a) (app2K ``Nat.add a' (primN 1))
  /-- `Nat.casesOn motive d z s` (with extra arguments) erases as
  `let n := d in case Bool (Nat.beq n 0) [s (Nat.sub n 1), z]`, the alternatives under the `let`
  (`visitCasesOn`, `LeanToLambdaBox/Erasure.lean:1338`). -/
  | casesNat {extra : List Lean.Expr} {extra' : List LBTerm} :
      σ.casesOn? c = some iv → iv.name = ``Nat → ErasesMR E B lps σ Γ Δ d d' →
      ErasesMR E B lps σ Γ Δ z z' → ErasesMR E B lps σ Γ Δ s s' → extra.length = extra'.length →
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' →
        ErasesMR E B lps σ Γ Δ a a') →
      ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) ([mot, d, z, s] ++ extra).toArray)
        (mkApps (casesNatT nn d' (lbLift 1 0 z') (lbLift 1 0 s')) extra')
  /-- `Nat.rec` stays a λ□ constant (`recStaysConstant`, `ensureNatRecMachine`,
  `LeanToLambdaBox/Erasure.lean:682`), applied to the erased arguments; the motive erases to `□`
  (λ□ evaluates the arguments of the constant, and `SrcEvalM.recIota` gives
  no evaluation of the motive, `not_evalS_natRec_of_motive`; the eraser erases the motive, a type
  former, to `□` by `isErasable`). -/
  | natRec {as : List Lean.Expr} {as' : List LBTerm} :
      findDecl σ.decls c = some (.recInfo rv) → rv.all = [``Nat] →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ as.length →
      as.length = as'.length →
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → ErasesMR E B lps σ Γ Δ a a') →
      (∀ m, as'[rv.numParams]? = some m → m = .box) →
      ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) as.toArray)
        (mkApps (.const (toKername ``Nat.rec)) as')
  /-- `Quot.mk α r a` with at least its three arguments: the erasure of the element applied to the
  extra arguments; a quotient is represented by its elements, as in Lean's code generator
  (`visitConstApp`, `LeanToLambdaBox/Erasure.lean:949`). -/
  | quotMk {extra : List Lean.Expr} {extra' : List LBTerm} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → ErasesMR E B lps σ Γ Δ a a' →
      extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') →
      ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) ([α, r, a] ++ extra).toArray) (mkApps a' extra')
  /-- `Quot.lift α r β f h q` with at least its six arguments: the erasure of `f` applied to that of
  `q` and to the extra arguments (`visitConstApp`, `LeanToLambdaBox/Erasure.lean:953`). -/
  | quotLift {extra : List Lean.Expr} {extra' : List LBTerm} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift → ErasesMR E B lps σ Γ Δ f f' →
      ErasesMR E B lps σ Γ Δ q q' → extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') →
      ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) ([α, r, β, f, h, q] ++ extra).toArray)
        (mkApps f' (q' :: extra'))
  /-- A recursor applied to its parameters, motives, minor premises, indices and major premise and
  to extra arguments, as `visitRec` erases it (`LeanToLambdaBox/Erasure.lean:971`): the erased
  minors let-bound in order (`recLets`) around the block's fixpoint (`RecFixOf`) applied to the erased
  indices and major premise, the whole applied to the erased extra arguments; the parameters and
  motives are dropped. -/
  | recLet {ps ms mins is extra : List Lean.Expr} {mins' is' extra' : List LBTerm} :
      findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat] → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      is.length = rv.numIndices → mins.length = mins'.length →
      (∀ (i : Nat) x x', mins[i]? = some x → mins'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') →
      is.length = is'.length →
      (∀ (i : Nat) x x', is[i]? = some x → is'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') →
      ErasesMR E B lps σ Γ Δ maj maj' → extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') →
      ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
        (mkApps (recLets 0 (mins'.zip minors)
          (mkApps F ((is' ++ [maj']).map (lbLift rv.numMinors 0)))) extra')
  /-- A recursor application whose minor premises are erased to closed λ□ values, which the λ□
  evaluation of `recLet`'s bindings substitutes into the fixpoint: the fixpoint with the erased
  minors substituted, applied to the erased indices, major premise and extra arguments. It is the
  form of the induction hypotheses in the λ□ unfolding of the fixpoint. -/
  | recFix {ps ms mins is extra : List Lean.Expr} {ws is' extra' : List LBTerm} :
      findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat] → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      is.length = rv.numIndices → mins.length = ws.length →
      (∀ (i : Nat) x x', mins[i]? = some x → ws[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') →
      (∀ w ∈ ws, closedn 0 w = true ∧ (∀ x, hasFVar x w = false) ∧ LBFixed w) →
      is.length = is'.length →
      (∀ (i : Nat) x x', is[i]? = some x → is'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') →
      ErasesMR E B lps σ Γ Δ maj maj' → extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') →
      ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
        (mkApps (substl ws.reverse F) (is' ++ [maj'] ++ extra'))
  /-- Metadata is transparent. -/
  | mdata : ErasesMR E B lps σ Γ Δ e e' → ErasesMR E B lps σ Γ Δ (.mdata d e) e'
  /-- MetaRocq's `erases_box` (`:140`). -/
  | box : ErasableS E B lps Γ Δ e → ErasesMR E B lps σ Γ Δ e .box

/-- A `casesOn` alternative erased under its `k` field binders: leading λs are peeled, missing
ones η-introduced (`lambdaOrIntroToArity`, `LeanToLambdaBox/Erasure.lean:592`). A λ may also be
η-introduced (`intro` has no shape premise): its branch is then a λ□ β-redex of the peeled one, and
the relation is closed under substituting a λ for an alternative that is a variable. Reference: the
branches of MetaRocq's `erases_tCase` (`MR E/Extract.v:111`). -/
inductive ErasesAltMR {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) : {n : Nat} → Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n → Nat →
    Lean.Expr → List BinderName × LBTerm → Prop
  | done : ErasesMR E B lps σ Γ Δ e t → ErasesAltMR E B lps σ Γ Δ 0 e (List.nil, t)
  | lam : TrM E B lps Γ Δ A A' → E[Γ] ⊢ A' typ →
      ErasesAltMR E B lps σ (Γ.snoc A') (Δ.pushLam none) k b (ns, t) →
      ErasesAltMR E B lps σ Γ Δ (k + 1) (.lam x A b bi) (binderNameOf x :: ns, t)
  | intro : TrM E B lps Γ Δ e e' →
      E[Γ] ⊢ e' : .forallE A' B'' →
      ErasesAltMR E B lps σ (Γ.snoc A') (Δ.pushLam none) k (.app (e.liftLooseBVars' 0 1) (.bvar 0))
        (ns, t) →
      ErasesAltMR E B lps σ Γ Δ (k + 1) e (nmb :: ns, t)
end

/-- The rule `constFix` for a definition that is alone in its block. -/
theorem ErasesMR.constFix1 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {c : Name} {us : List Level} {ci : ConstantInfo}
    {pre : Lean.Expr} {x : FVarId} {b : LBTerm} {t : Metalean.Expr ζ lps.length 0}
    (hci : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true) (hco : σ.casesOn? c = none)
    (hat : σ.isAtom c = false) (hax : σ.axiomatized ci = false) (hp : σ.recPre? ci = some pre)
    (hca : ConstAt c (ci.levelParams.map .param) pre)
    (htr : ∃ p : Metalean.Expr ζ ci.levelParams.length 0, TrM E B ci.levelParams .nil List.nil pre p)
    (ht : TrM E B lps .nil List.nil (.const c us) t)
    (hb : ErasesMR E B lps σ .nil ([(some x, .vfix t)] : MLCtx ζ lps.length 0) (Pure.instLevels ci.levelParams us pre) b)
    (hcl : closedn 1 (toBvar x 0 b) = true) (hfv : ∀ y, hasFVar y (toBvar x 0 b) = false) :
    ErasesMR E B lps σ Γ Δ (.const c us) (.fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0) :=
  .constFix (ms := [⟨c, x, pre, t, b⟩]) (i := 0) hci hdef hco hat hax hp (.single hci hp hca htr ht) rfl rfl
    (fun m hm => by cases List.mem_singleton.1 hm; exact hb) (fixDefs_single_closed hcl hfv).1 (fixDefs_single_closed hcl hfv).2

/-- The fixpoint of `ErasesDeclM` for a definition that is alone in its block. -/
theorem erasesDeclM_fix1 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {ci : ConstantInfo}
    {cb : ConstantBody} {pre : Lean.Expr} {x : FVarId} {b : LBTerm} {t : Metalean.Expr ζ ci.levelParams.length 0}
    (hci : findDecl σ.decls ci.name = some ci) (hp : σ.recPre? ci = some pre)
    (hbd : cb.cst_body = some (.fix [⟨fixDefName ci.name, toBvar x 0 b, 0⟩] 0))
    (hca : ConstAt ci.name (ci.levelParams.map .param) pre)
    (htr : ∃ p : Metalean.Expr ζ ci.levelParams.length 0, TrM E B ci.levelParams .nil List.nil pre p)
    (ht : TrM E B ci.levelParams .nil List.nil (.const ci.name (ci.levelParams.map .param)) t)
    (hb : ErasesM E B ci.levelParams σ .nil ([(some x, .vfix t)] : MLCtx ζ ci.levelParams.length 0) pre b)
    (hcl : closedn 1 (toBvar x 0 b) = true) (hfv : ∀ y, hasFVar y (toBvar x 0 b) = false) :
    ∃ (pre : Lean.Expr) (ms : List (FixMember ζ ci.levelParams.length)) (i : Nat)
      (m : FixMember ζ ci.levelParams.length), σ.recPre? ci = some pre ∧
      cb.cst_body = some (.fix (fixDefs ms) i) ∧
      FixBlock E B ci.levelParams σ ci.levelParams (ci.levelParams.map .param) ms ∧
      ms[i]? = some m ∧ m.name = ci.name ∧
      (∀ m' ∈ ms, ErasesM E B ci.levelParams σ .nil (fixCtx ms) m'.pre m'.b) ∧
      closedn 0 (.fix (fixDefs ms) i) = true ∧ ∀ y, hasFVar y (.fix (fixDefs ms) i) = false :=
  ⟨pre, [⟨ci.name, x, pre, t, b⟩], 0, _, hp, hbd, .single hci hp hca htr ht, rfl, rfl,
    fun m hm => by cases List.mem_singleton.1 hm; exact hb, (fixDefs_single_closed hcl hfv).1, (fixDefs_single_closed hcl hfv).2⟩

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-! ## The corrected relation is contained in `ErasesM` -/

theorem ErasesMR.toM_and :
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
      {t : LBTerm}, ErasesMR E B lps σ Γ Δ e t → ErasesM E B lps σ Γ Δ e t) ∧
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {k : Nat}
      {e : Lean.Expr} {r : List BinderName × LBTerm},
      ErasesAltMR E B lps σ Γ Δ k e r → ErasesAltM E B lps σ Γ Δ k e r) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ErasesMR.rec (motive_1 := fun Γ Δ e t _ => ErasesM E B lps σ Γ Δ e t)
      (motive_2 := fun Γ Δ k e r _ => ErasesAltM E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals intros
    · apply ErasesM.bvar <;> assumption
    · apply ErasesM.fvar <;> assumption
    · apply ErasesM.lam <;> assumption
    · apply ErasesM.letE <;> assumption
    · apply ErasesM.app <;> assumption
    · apply ErasesM.const <;> assumption
    · apply ErasesM.fixVar <;> assumption
    · apply ErasesM.constFix <;> assumption
    · apply ErasesM.ctor <;> assumption
    · apply ErasesM.cases <;> assumption
    · apply ErasesM.casesReduced <;> assumption
    · apply ErasesM.eta <;> assumption
    · apply ErasesM.proj <;> assumption
    · apply ErasesM.litSmall <;> assumption
    · apply ErasesM.litBig <;> assumption
    · apply ErasesM.litVal <;> assumption
    · apply ErasesM.natZero <;> assumption
    · apply ErasesM.natSucc <;> assumption
    · apply ErasesM.casesNat <;> assumption
    · apply ErasesM.natRec <;> assumption
    · apply ErasesM.quotMk <;> assumption
    · apply ErasesM.quotLift <;> assumption
    · apply ErasesM.recLet <;> assumption
    · apply ErasesM.recFix <;> assumption
    · apply ErasesM.mdata <;> assumption
    · apply ErasesM.box <;> assumption
    · apply ErasesAltM.done <;> assumption
    · apply ErasesAltM.lam <;> assumption
    · apply ErasesAltM.intro <;> assumption
  · refine ErasesAltMR.rec (motive_1 := fun Γ Δ e t _ => ErasesM E B lps σ Γ Δ e t)
      (motive_2 := fun Γ Δ k e r _ => ErasesAltM E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals intros
    · apply ErasesM.bvar <;> assumption
    · apply ErasesM.fvar <;> assumption
    · apply ErasesM.lam <;> assumption
    · apply ErasesM.letE <;> assumption
    · apply ErasesM.app <;> assumption
    · apply ErasesM.const <;> assumption
    · apply ErasesM.fixVar <;> assumption
    · apply ErasesM.constFix <;> assumption
    · apply ErasesM.ctor <;> assumption
    · apply ErasesM.cases <;> assumption
    · apply ErasesM.casesReduced <;> assumption
    · apply ErasesM.eta <;> assumption
    · apply ErasesM.proj <;> assumption
    · apply ErasesM.litSmall <;> assumption
    · apply ErasesM.litBig <;> assumption
    · apply ErasesM.litVal <;> assumption
    · apply ErasesM.natZero <;> assumption
    · apply ErasesM.natSucc <;> assumption
    · apply ErasesM.casesNat <;> assumption
    · apply ErasesM.natRec <;> assumption
    · apply ErasesM.quotMk <;> assumption
    · apply ErasesM.quotLift <;> assumption
    · apply ErasesM.recLet <;> assumption
    · apply ErasesM.recFix <;> assumption
    · apply ErasesM.mdata <;> assumption
    · apply ErasesM.box <;> assumption
    · apply ErasesAltM.done <;> assumption
    · apply ErasesAltM.lam <;> assumption
    · apply ErasesAltM.intro <;> assumption

/-- **The corrected relation is contained in `ErasesM`**: every derivation of `ErasesMR` is one
of `ErasesM` (the corrected rule `natRec` has one premise more). -/
theorem ErasesMR.toM {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t : LBTerm} (h : ErasesMR E B lps σ Γ Δ e t) : ErasesM E B lps σ Γ Δ e t :=
  ErasesMR.toM_and.1 h

theorem ErasesAltMR.toM {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {k : Nat} {e : Lean.Expr} {r : List BinderName × LBTerm}
    (h : ErasesAltMR E B lps σ Γ Δ k e r) : ErasesAltM E B lps σ Γ Δ k e r :=
  ErasesMR.toM_and.2 h

/-- **An erasure of a short spine under the corrected rule** is `□` or an erasure of its
η-expansion, whatever the head, the recursor of `Nat` included: the rule `ErasesMR.natRec` asks the
saturation that a short spine lacks. -/
theorem ErasesMR.eta_inv (H : MachineEnv E B lps σ lenv) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr} {tb : LBTerm}
    (hΔ : ∀ y, Δ.findFix y = none) (heta : σ.etaSpine? c us as = some e')
    (h : ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) as.toArray)) ∨
      ErasesMR E B lps σ Γ Δ e' tb := by
  obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt heta
  have inj : ∀ {c' : Name} {us' : List Level} {as' : List Lean.Expr},
      mkAppN (.const c us) as.toArray = mkAppN (.const c' us') as'.toArray →
        c = c' ∧ us = us' ∧ as = as' := fun hx => by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact foldl_app_const_inj hx
  generalize hx : mkAppN (Lean.Expr.const c us) as.toArray = x at h
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | eta heta' h' =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [heta] at heta'
    cases heta'
    exact .inr h'
  | ctor hc' _ _ _ hle =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    unfold specialArity at har
    rw [hc'] at har
    cases har
    omega
  | cases hco _ _ _ _ hpre halts =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [SimCases.specialArity_casesOn hco] at har
    cases har
    simp only [List.length_append, List.length_singleton, hpre, halts, casesArity] at hlt
    omega
  | casesReduced hco _ hcs _ _ hpre =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [SimCases.specialArity_casesOn hco] at har
    cases har
    simp only [List.length_append, hpre, casesArity, hcs, List.length_cons,
      List.length_nil] at hlt
    omega
  | casesNat hco hnat =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    have hiv := H.natCases _ _ hco hnat
    rw [SimCases.specialArity_casesOn hco] at har
    cases har
    simp only [List.length_append, List.length_cons, List.length_nil, casesArity, casesMajor,
      hiv.params, hiv.indices, hiv.ctors] at hlt
    omega
  | natRec hcr _ hsat =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    simp only [specialArity, hcr, Option.some.injEq] at har
    subst har
    omega
  | quotMk hcq hk _ _ | quotLift hcq hk _ _ _ =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    simp [specialArity, hcq, hk, quotEvalArity] at har
    subst har
    simp at hlt
    omega
  | recLet hcr _ _ hps hms hmins his | recFix hcr _ _ hps hms hmins his =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    simp only [specialArity, hcr, Option.some.injEq] at har
    subst har
    simp only [List.length_append, List.length_singleton, hps, hms, hmins, his] at hlt
    omega
  | app hns =>
    obtain ⟨bs, -, rfl⟩ := SrcDefeq.spine_app hx
    refine absurd ⟨c, us, SrcDefeq.getAppFn_mkAppN_const _ _ _, ?_⟩ hns
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hq⟩ |
      ⟨rv, hrv, -⟩
    · exact .inl ⟨cv, hcv⟩
    · exact .inr (.inl (by rw [hiv]; rfl))
    · exact .inr (.inr (.inl ⟨qv, hqv, by rw [hq]; rfl⟩))
    · exact .inr (.inr (.inr ⟨rv, hrv⟩))
  | natSucc =>
    obtain ⟨bs, hbs, hf⟩ := SrcDefeq.spine_app hx
    obtain ⟨rfl, rfl, rfl⟩ := SrcDefeq.spine_const hf.symm
    simp at hbs
    subst hbs
    obtain ⟨-, ⟨cv, hcv, -, -, hp, hf1⟩⟩ := H.natDecl
    simp only [specialArity, hcv, Option.some.injEq] at har
    simp at hlt
    omega
  | natZero =>
    obtain ⟨rfl, rfl, rfl⟩ := SrcDefeq.spine_const hx
    obtain ⟨⟨cv, hcv, -, -, hp, hf0⟩, -⟩ := H.natDecl
    simp only [specialArity, hcv, Option.some.injEq] at har
    simp at hlt
    omega
  | const _ hsa =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [har] at hsa
    cases hsa
  | fixVar _ _ hF => rw [hΔ] at hF; cases hF
  | constFix hci hdef hco =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, -⟩ |
      ⟨rv, hrv, -⟩
    · rw [hci] at hcv; cases hcv; cases hdef
    · rw [hco] at hiv; cases hiv
    · rw [hci] at hqv; cases hqv; cases hdef
    · rw [hci] at hrv; cases hrv; cases hdef
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata =>
    exact absurd hx.symm (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)


/-! ## The `eta` case at `Nat.rec` under the corrected rule -/

/-- The simulation motive with the corrected relation on both sides (`SimM` with `ErasesMR`). -/
def SimMR {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) (e v : Lean.Expr) : Prop :=
  ∀ {t : Metalean.Expr ζ lps.length 0} {tb : LBTerm}, TrM E B lps .nil List.nil e t →
    (∃ T, E[.nil] ⊢ t : T) → ErasesMR E B lps σ .nil List.nil e tb →
    ErasesDepsM E B σ lenv tb →
    ∃ vb, ErasesMR E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv tb vb ∧
      ∀ x, v = .lit (.natVal x) → vb = enc x

/-- **The `eta` case under the corrected rule** (`SrcEvalM.eta`), at every head, the recursor of
`Nat` included (there the case is false under `ErasesM.natRec`). Counterpart: none (MetaRocq
evaluates no short spines). -/
theorem simMR_eta (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ) {c : Name}
    {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr}
    (heta : σ.etaSpine? c us as = some e') :
    SimMR E B lps σ lenv (mkAppN (.const c us) as.toArray) e' := by
  intro t tb _ _ her _
  obtain ⟨x, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam heta
  rcases ErasesMR.eta_inv H (findFix_nil (ζ := ζ) (lps := lps)) heta her with ⟨rfl, hbx⟩ | h
  · have hv := ErasableS.evalM sr (.eta heta) hbx
    exact ⟨.box, .box hv, .atom rfl, fun _ hx => by cases hx⟩
  · exact ⟨tb, h, .atom (lam_erasesM_atom h.toM), fun _ hx => by cases hx⟩

/-- **The `eta` case at the recursor of `Nat`**, for `ErasesMR`. -/
theorem simMR_etaNatRec (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ) {c : Name}
    {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr} {rv : RecursorVal}
    (heta : σ.etaSpine? c us as = some e') (_hc : findDecl σ.decls c = some (.recInfo rv))
    (_hall : rv.all = [``Nat]) :
    SimMR E B lps σ lenv (mkAppN (.const c us) as.toArray) e' :=
  simMR_eta H sr heta

end EraseProof.Machine
