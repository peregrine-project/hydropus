import EraseProof.Partial.Eta7
import EraseProof.Partial.Proj7

/-!
# The assembly of the fundamental lemma over `SrcEvalDC`

`fundamentalC7`: every erasure `Erases E B lps σ Γ Δ e tb` whose λ□ term is closed below the
context's locals, in a well-formed context, satisfies the motive `FundC7` (`LogRelC7.lean`), by
induction on the erasure with the motive `FundC7S` and, for `casesOn` alternatives, a motive
`Alt`. The proved cases are used for `bvar`, `fvar`, `lam`, `letE`, `app` (β and `appCong`),
`const`, `fixVar`, `ctor` (`Ctor7.lean`), `eta` (`Eta7.lean`), `quotMk` (`QuotMk7.lean`),
`quotLift` at a quotient type that is not erased (`QuotLift7.lean`, `QuotLiftX7.lean`), `proj` at
a structure in `Prop` (`Proj7.lean`), `litZero`, `litSucc`, `mdata` and `box`. The cases not proved
yet are named hypotheses of one structure, `FundC7Open`: the spine rules `constFix`, `cases`,
`casesReduced`, `proj` at a structure that is not in `Prop`, `quotLift` at an erased quotient type
(`quotLiftProp`), `recLet`, `recFix`, the
application runs that are neither β nor `appCong` (`appOther`), the application whose head
becomes special under the static substitution (`appSpecial`), the alternatives' motive (`altDone`,
`altLam`, `altIntro`), the global environment's simulation (`hglob`; the outer induction on the
global environment), the head rule's own case (`hheadS`, `HeadSimC7`: a property of the rule), and
facts of the environment (closedness, `Nat`'s and the constructors' λ□ entries; decidable on a
closure). The motive and the structure carry a step bound `K`; `hglob` is asked below the bound
and is discharged by the outer induction `fundC7Open_of_envErases7` from the erasures of the
unfolded constants in the λ□ environment (`simRelC7_closed_env`). The declared types are closed by `hTcl_of_progEnv7`. `fundC7Open_witness`: the
structure is satisfiable (no declarations, no rule instances). `simRelC7_closed`: the closed
form, for a closed erasure.

The `constFix` case cannot use its premise's motive: the premise is an erasure in a context with a
fix variable, where `EnvTypedD6` (bound locals only) does not hold, so `FundC7` is vacuous there.

Counterparts: CertiRocq's `preord_exp_compat` lemmas assembled in the fundamental theorem
(`theories/L6/logical_relations.v`); MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
variable (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations)

/-- **The motive of the assembly**: an erasure whose λ□ term is closed below the context's locals,
in a well-formed context, satisfies `FundC7`. -/
def FundC7S (K : Nat) {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (e : Lean.Expr) (tb : LBTerm) : Prop :=
  closedn Δ.length tb = true → E[Γ] ⊢ ok → FundC7 E B lps Rule σ C L K Γ Δ e tb

/-- **The head rule's own case** at every erasure: a run of the value instance by an instance of
`Rule` is matched by a λ□ run of the λ□ instance, related at the static instance's type (a property
of the rule, the erasure relation and the λ□ environment `L`; CertiRocq's correctness of the
external functions it links). -/
def HeadSimC7 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {tb : LBTerm}, Erases E B lps σ Γ Δ e tb →
    ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm),
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (instL γs e) t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ (v : Lean.Expr) (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
    Rule (instL γ e) v prems → (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) →
    (prems.map cs1).sum + 1 ≤ k →
    ∃ vb, LBEval defaultFlags L (substl γb tb) vb ∧
      ValRelC7 E B lps Rule σ C L (k - ((prems.map cs1).sum + 1)) T₀ v vb

/-- **The open cases of the fundamental lemma**, as named hypotheses (one field per case not
proved yet, and the environment's facts the proved cases use). `Alt` is the motive of the
`casesOn` alternatives. -/
structure FundC7Open (K : Nat) (Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
    Nat → Lean.Expr → List BinderName × LBTerm → Prop) : Prop where
  /-- The values of runs are fixed points (this holds without rule instances). -/
  hval : ∀ x₀ x w, SrcEvalD Rule σ C x₀ x → SrcEvalD Rule σ C x w → w = x
  /-- The rule's conclusions are constant spines. -/
  hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us
  hL : LenvClosed L
  hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
    (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v)
  hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body
  hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre
  heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e'
  /-- The level of the inductive bound to `Nat` is not zero. -/
  hlev : ∀ ηNat : Metalean.Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) →
    (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
      Metalean.Level.zero
  /-- The λ□ environment holds `Nat`'s constructors. -/
  hNat : ∀ iid, IndIdOf σ ``Nat = some iid →
    lbAtom defaultFlags L (.construct iid 0 []) = true ∧
    ∃ (m : MutualInductiveBody) (i : OneInductiveBody) (cd : ConstructorBody),
      lookupCtor L iid 1 = some (m, i, cd) ∧ 0 < m.npars + cd.nargs
  /-- The global environment's simulation (the outer induction on the global environment). -/
  hglob : ∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr) (us : List Level),
    σ.unfold? c = some (ci, body) →
    (∃ t₀ : Metalean.Expr ζ lps.length 0, TrM E B lps .nil [] (.const c us) t₀) →
      ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
        ∀ k, k < K → SimRelC7 E B lps Rule σ C L k (Pure.instLevels ci.levelParams us body) bb
  /-- The head rule's own case (`HeadSimC7`). -/
  hheadS : HeadSimC7 E B lps Rule σ C L
  /-- The λ□ environment holds the constructors (with their arity). -/
  hCtorL : ∀ (c : Name) (cv : ConstructorVal) (iid : InductiveId),
    findDecl σ.decls c = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid →
    ∃ (mib : MutualInductiveBody) (ob : OneInductiveBody) (cb : ConstructorBody),
      lookupCtor L iid cv.cidx = some (mib, ob, cb) ∧
        cv.numParams + cv.numFields ≤ mib.npars + cb.nargs
  /-- The λ□ environment marks the blocks in `Prop` as propositional. -/
  hIndP : ∀ (S : Name) (iv : InductiveVal) (iid : InductiveId),
    findDecl σ.decls S = some (.inductInfo iv) → IndIdOf σ S = some iid →
    PropInductive E B S → indIsPropAndPars L iid = some (true, iv.numParams)
  /-- The application at a static instance whose typed image is not the application of the
  images of the function and the argument: the head became a constructor, recursor or `casesOn`
  spine below its arity under the static substitution, and the image is a saturated node or its
  η-expansion. At a head that stays not special the image is the application
  (`happSp_of_hns7`), and at a saturated quotient head too (`TrM.wf_app_quot`). -/
  appSpecial : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}, ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true → E[Γ] ⊢ ok →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      (¬ ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), t₀ = Metalean.Expr.app h' a₀' ∧
        TrM E B lps .nil [] (instL γs f) h' ∧ TrM E B lps .nil [] (instL γs a) a₀') →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb
  /-- The application runs that are neither β nor `appCong` (the spine rules and the head rule at
  an application). -/
  appOther : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}, ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true → E[Γ] ⊢ ok →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      (¬ ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
        c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) →
      (¬ ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
        SrcEvalDC Rule σ C c1 (instL γ f) f' ∧ ¬ BlocksCong σ f' ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a') →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb
  /-- The `constFix` rule. -/
  constFix : ∀ {c : Name} {ci : ConstantInfo} {pre : Lean.Expr} {us : List Level} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {x_1 : FVarId}
    {b : LBTerm} {t : Metalean.Expr ζ lps.length 0} (_ : findDecl σ.decls c = some ci)
    (_ : ci.isDefinition = true) (_ : σ.casesOn? c = none) (_ : σ.isAtom c = false)
    (_ : σ.axiomatized ci = false) (_ : σ.recPre? ci = some pre)
    (_ : ConstAt c (ci.levelParams.map Level.param) pre)
    (_ : ∃ p, TrM E B ci.levelParams .nil [] pre p)
    (_ : TrM E B lps .nil [] (.const c us) t)
    (_ : Erases E B lps σ .nil [(some x_1, .vfix t)] (Pure.instLevels ci.levelParams us pre) b)
    (_ : closedn 1 (toBvar x_1 0 b) = true) (_ : ∀ y, hasFVar y (toBvar x_1 0 b) = false),
    FundC7S E B lps Rule σ C L K .nil [(some x_1, .vfix t)]
        (Pure.instLevels ci.levelParams us pre) b →
      FundC7S E B lps Rule σ C L K Γ Δ (.const c us) (.fix [⟨fixDefName c, toBvar x_1 0 b, 0⟩] 0)
  /-- The `cases` rule. -/
  cases : ∀ {c : Name} {iv : InductiveVal} {us : List Level} {iid : InductiveId} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {maj : Lean.Expr}
    {maj' : LBTerm} {pre alts extra : List Lean.Expr} {brs : List (List BinderName × LBTerm)}
    {extra' : List LBTerm} (_ : σ.casesOn? c = some iv) (_ : ¬ CasesReduced iv us)
    (_ : EraseProof.Subsingleton E B iv.name) (_ : IndIdOf σ iv.name = some iid)
    (_ : pre.length = casesMajor iv) (_ : alts.length = iv.ctors.length)
    (_ : Erases E B lps σ Γ Δ maj maj') (_ : brs.length = alts.length)
    (_ : ∀ (i : Nat) (cn : Name), iv.ctors[i]? = some cn → (ctorFields σ cn).isSome = true)
    (_ : ∀ (i : Nat) (cn : Name) (alt : Lean.Expr) (br : List BinderName × LBTerm) (k : Nat),
      iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → ErasesAlt E B lps σ Γ Δ k alt br)
    (_ : extra.length = extra'.length)
    (_ : ∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      Erases E B lps σ Γ Δ a a'),
    FundC7S E B lps Rule σ C L K Γ Δ maj maj' →
    (∀ (i : Nat) (cn : Name) (alt : Lean.Expr) (br : List BinderName × LBTerm) (k : Nat),
      iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → Alt Γ Δ k alt br) →
    (∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      FundC7S E B lps Rule σ C L K Γ Δ a a') →
    FundC7S E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ alts ++ extra).toArray)
      (mkApps (.case (iid, iv.numParams) maj' brs) extra')
  /-- The `casesReduced` rule. -/
  casesReduced : ∀ {c : Name} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {alt : Lean.Expr}
    {alt' : LBTerm} {us : List Level} {maj : Lean.Expr} {pre extra : List Lean.Expr}
    {extra' : List LBTerm} (_ : σ.casesOn? c = some iv) (_ : FieldsErasable E B iv.name)
    (_ : iv.ctors = [cn]) (_ : findDecl σ.decls cn = some (.ctorInfo cv))
    (_ : (indexFields cv.numParams cv.type).all (·.isNone) = true)
    (_ : pre.length = casesMajor iv) (_ : Erases E B lps σ Γ Δ alt alt')
    (_ : extra.length = extra'.length)
    (_ : ∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      Erases E B lps σ Γ Δ a a'),
    FundC7S E B lps Rule σ C L K Γ Δ alt alt' →
    (∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      FundC7S E B lps Rule σ C L K Γ Δ a a') →
    FundC7S E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ extra).toArray)
      (mkApps alt' (List.replicate cv.numFields .box ++ extra'))
  /-- The `proj` rule at a structure that is not in `Prop`. -/
  proj : ∀ {S : Name} {iid : InductiveId} {iv : InductiveVal} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {e : Lean.Expr}
    {e' : LBTerm} {i : Nat} (_ : EraseProof.Subsingleton E B S) (_ : IndIdOf σ S = some iid)
    (_ : findDecl σ.decls S = some (.inductInfo iv))
    (_ : PropInductive E B S ∨ ∃ n u, arityShape iv.type = some (n, u) ∧ u.isNeverZero = true)
    (_ : Erases E B lps σ Γ Δ e e') (_ : ¬ PropInductive E B S),
    FundC7S E B lps Rule σ C L K Γ Δ e e' →
    FundC7S E B lps Rule σ C L K Γ Δ (.proj S i e) (.proj ⟨iid, iv.numParams, i⟩ e')
  /-- The `quotLift` rule at the arity, at a static instance whose quotient argument has an erased
  type (a quotient of a proposition). -/
  quotLiftProp : ∀ {c : Name} {qv : QuotVal} {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x}
    {Δ : MLCtx ζ lps.length x} {f : Lean.Expr} {f' : LBTerm} {q : Lean.Expr} {q' : LBTerm}
    {us : List Level} {α r β h : Lean.Expr}
    (_ : findDecl σ.decls c = some (.quotInfo qv)) (_ : qv.kind = .lift)
    (_ : Erases E B lps σ Γ Δ f f') (_ : Erases E B lps σ Γ Δ q q'),
    FundC7S E B lps Rule σ C L K Γ Δ f f' → FundC7S E B lps Rule σ C L K Γ Δ q q' →
    closedn Δ.length (mkApps f' [q']) = true → E[Γ] ⊢ ok →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (instL γs (mkAppN (.const c us) [α, r, β, f, h, q].toArray)) t₀ →
      E[.nil] ⊢ t₀ : T₀ →
      (∃ (q₀ : Metalean.Expr ζ lps.length 0) (θ : Metalean.Head ζ .quot)
        (u : Metalean.Level lps.length) (α₁ r₁ : Metalean.Expr ζ lps.length 0),
        TrM E B lps .nil [] (instL γs q) q₀ ∧ E[.nil] ⊢ q₀ : .quot θ u α₁ r₁ ∧
          ErasedTy E lps (.quot θ u α₁ r₁)) →
      ∀ v m, m ≤ k →
      SrcEvalDC Rule σ C m (instL γ (mkAppN (.const c us) [α, r, β, f, h, q].toArray)) v →
      ∃ vb, LBEval defaultFlags L (substl γb (mkApps f' [q'])) vb ∧
        ValRelC7 E B lps Rule σ C L (k - m) T₀ v vb
  /-- The `recLet` rule. -/
  recLet : ∀ {c : Name} {rv : RecursorVal} {us : List Level} {minors : List RecMinor}
    {F : LBTerm} {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {maj : Lean.Expr} {maj' : LBTerm} {ps ms mins is extra : List Lean.Expr}
    {mins' is' extra' : List LBTerm} (_ : findDecl σ.decls c = some (.recInfo rv))
    (_ : RecFixOf E B σ rv us minors F) (_ : ps.length = rv.numParams)
    (_ : ms.length = rv.numMotives) (_ : mins.length = rv.numMinors)
    (_ : is.length = rv.numIndices) (_ : mins.length = mins'.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), mins[i]? = some x_1 →
      mins'[i]? = some x' → Erases E B lps σ Γ Δ x_1 x')
    (_ : is.length = is'.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), is[i]? = some x_1 → is'[i]? = some x' →
      Erases E B lps σ Γ Δ x_1 x')
    (_ : Erases E B lps σ Γ Δ maj maj') (_ : extra.length = extra'.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), extra[i]? = some x_1 →
      extra'[i]? = some x' → Erases E B lps σ Γ Δ x_1 x'),
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), mins[i]? = some x_1 → mins'[i]? = some x' →
      FundC7S E B lps Rule σ C L K Γ Δ x_1 x') →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), is[i]? = some x_1 → is'[i]? = some x' →
      FundC7S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC7S E B lps Rule σ C L K Γ Δ maj maj' →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), extra[i]? = some x_1 → extra'[i]? = some x' →
      FundC7S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC7S E B lps Rule σ C L K Γ Δ
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
      (mkApps (recLets 0 (mins'.zip minors)
        (mkApps F ((is' ++ [maj']).map (lbLift rv.numMinors 0)))) extra')
  /-- The `recFix` rule. -/
  recFix : ∀ {c : Name} {rv : RecursorVal} {us : List Level} {minors : List RecMinor}
    {F : LBTerm} {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {maj : Lean.Expr} {maj' : LBTerm} {ps ms mins is extra : List Lean.Expr}
    {ws is' extra' : List LBTerm} (_ : findDecl σ.decls c = some (.recInfo rv))
    (_ : RecFixOf E B σ rv us minors F) (_ : ps.length = rv.numParams)
    (_ : ms.length = rv.numMotives) (_ : mins.length = rv.numMinors)
    (_ : is.length = rv.numIndices) (_ : mins.length = ws.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), mins[i]? = some x_1 → ws[i]? = some x' →
      Erases E B lps σ Γ Δ x_1 x')
    (_ : ∀ w ∈ ws, closedn 0 w = true ∧ (∀ x, hasFVar x w = false) ∧ LBFixed w)
    (_ : is.length = is'.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), is[i]? = some x_1 → is'[i]? = some x' →
      Erases E B lps σ Γ Δ x_1 x')
    (_ : Erases E B lps σ Γ Δ maj maj') (_ : extra.length = extra'.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), extra[i]? = some x_1 →
      extra'[i]? = some x' → Erases E B lps σ Γ Δ x_1 x'),
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), mins[i]? = some x_1 → ws[i]? = some x' →
      FundC7S E B lps Rule σ C L K Γ Δ x_1 x') →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), is[i]? = some x_1 → is'[i]? = some x' →
      FundC7S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC7S E B lps Rule σ C L K Γ Δ maj maj' →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), extra[i]? = some x_1 → extra'[i]? = some x' →
      FundC7S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC7S E B lps Rule σ C L K Γ Δ
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
      (mkApps (substl ws.reverse F) (is' ++ [maj'] ++ extra'))
  /-- The `done` rule of the alternatives. -/
  altDone : ∀ {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {e : Lean.Expr} {t : LBTerm} (_ : Erases E B lps σ Γ Δ e t),
    FundC7S E B lps Rule σ C L K Γ Δ e t → Alt Γ Δ 0 e ([], t)
  /-- The `lam` rule of the alternatives. -/
  altLam : ∀ {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {A : Lean.Expr} {A' : Metalean.Expr ζ lps.length x} {k : Nat} {b : Lean.Expr}
    {ns : List BinderName} {t : LBTerm} {x_1 : Name} {bi : BinderInfo}
    (_ : TrM E B lps Γ Δ A A') (_ : E[Γ] ⊢ A' typ)
    (_ : ErasesAlt E B lps σ (Γ.snoc A') (Δ.pushLam none) k b (ns, t)),
    Alt (Γ.snoc A') (Δ.pushLam none) k b (ns, t) →
    Alt Γ Δ (k + 1) (.lam x_1 A b bi) (binderNameOf x_1 :: ns, t)
  /-- The `intro` rule of the alternatives. -/
  altIntro : ∀ {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {e : Lean.Expr} {e' A' : Metalean.Expr ζ lps.length x}
    {B'' : Metalean.Expr ζ lps.length (x + 1)} {k : Nat} {ns : List BinderName} {t : LBTerm}
    {nm : BinderName} (_ : TrM E B lps Γ Δ e e') (_ : E[Γ] ⊢ e' : .forallE A' B'')
    (_ : ErasesAlt E B lps σ (Γ.snoc A') (Δ.pushLam none) k
      (.app (e.liftLooseBVars' 0 1) (.bvar 0)) (ns, t)),
    Alt (Γ.snoc A') (Δ.pushLam none) k (.app (e.liftLooseBVars' 0 1) (.bvar 0)) (ns, t) →
    Alt Γ Δ (k + 1) e (nm :: ns, t)

end

/-- **The typed image of an application at a head that is not special** is the application of
the images (`CasesWhred.trM_spine_inv`): there the case `appSpecial` of `FundC7Open` does not
arise. Counterpart: none; MetaRocq's and CertiRocq's
applications have no saturated nodes. -/
theorem happSp_of_hns7 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {f₀ a₀ : Lean.Expr} (hns : ¬ SpecialHead B f₀) {t₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.app f₀ a₀) t₀) :
    ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), t₀ = Metalean.Expr.app h' a₀' ∧
      TrM E B lps .nil [] f₀ h' ∧ TrM E B lps .nil [] a₀ a₀' := by
  have ht' : TrM E B lps .nil [] (mkAppN f₀ [a₀].toArray) t₀ := ht
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns [a₀] ht'
  cases has with
  | cons ha' hnil =>
    cases hnil
    exact ⟨_, _, rfl, hh, ha'⟩

/-- An entry of a prefix is an entry of the list (a list fact, no counterpart). -/
theorem prefix_getElem?7 {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) {i : Nat} {x : α}
    (hx : l₁[i]? = some x) : l₂[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
  exact hx

/-- **The declared types of a program environment are closed**: a declaration
of the sub-environment translates its type in the empty context (`ProgEnv.lookup`), so the type is
closed (a translation in the empty context has no loose bound variable), at every level
instantiation. Counterpart: MetaRocq's
`declared_constant_closed_type` (`MR PCUIC/PCUICClosedTyp.v`). -/
theorem hTcl_of_progEnv7 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) : ∀ (c : Name) (us : List Level) (ci : ConstantInfo),
      findDecl σ.decls c = some ci → ClosedE6 (Pure.instLevels ci.levelParams us ci.type) := by
  intro c us ci hc
  unfold findDecl at hc
  have hmem := List.mem_of_find?_eq_some hc
  have hn : ci.name = c := by simpa using List.find?_some hc
  have hP := hsub ci hmem
  rw [hn] at hP
  obtain ⟨_, _, T, t₀, hT, _, _⟩ := henv.lookup hE hP
  exact lbnd_closed ((lbnd_instLevels _).2 (by simpa using trM_lbnd hT))

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **The fundamental lemma over `SrcEvalDC`, assembled** (CertiRocq's fundamental theorem of
`preord_exp`; MetaRocq's `erases_correct`): by induction on the erasure, the proved cases and the open cases of
`FundC7Open`. -/
theorem fundamentalC7 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (h : FundC7Open E B lps Rule σ C L K Alt)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {tb : LBTerm} (he : Erases E B lps σ Γ Δ e tb) : FundC7S E B lps Rule σ C L K Γ Δ e tb := by
  refine Erases.rec (motive_1 := fun Γ Δ e tb _ => FundC7S E B lps Rule σ C L K Γ Δ e tb)
    (motive_2 := fun Γ Δ k e br _ => Alt Γ Δ k e br)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro he
  case bvar => intro _ _ _ _ _ _; exact fundC7_bvar hE h.hval
  case fvar => intro _ _ _ _ _ _; exact fundC7_fvar
  case lam =>
    intro _ _ _ _ _ _ _ _ _ hA hAty _ ih hcl hΓ
    exact fundC7_lamT henv hE h.hhc hA hAty
      (ih (by simpa [closedn, MLCtx.pushLam] using hcl) (.snoc hΓ hAty))
  case letE =>
    rintro _ _ _ _ _ _ _ _ _ _ _ hv ⟨Tv, hvT⟩ _ _ ihv ihb hcl hΓ
    simp only [closedn, Bool.and_eq_true] at hcl
    exact fundC7_letET henv hE h.hL h.hhc h.hrule h.hunf h.hpre h.heta hv hvT hcl.1
      (ihv hcl.1 hΓ) (ihb (by simpa using hcl.2) hΓ)
  case app =>
    intro _ _ _ _ _ _ _ hsp hf ha ihf iha hcl hΓ
    have hcl' := hcl
    simp only [closedn, Bool.and_eq_true] at hcl'
    exact fundC7_appG hE h.hL h.hrule h.hunf h.hpre h.heta (ihf hcl'.1 hΓ) (iha hcl'.2 hΓ)
      (h.appSpecial hsp hf ha (ihf hcl'.1 hΓ) (iha hcl'.2 hΓ) hcl hΓ) hcl'.2
      (h.appOther hsp hf ha (ihf hcl'.1 hΓ) (iha hcl'.2 hΓ) hcl hΓ)
  case const =>
    intro c _ _ _ us ha hsa hnr _ _
    exact fundC7_const henv hE hsub (fun ci body hu => h.hglob c ci body us hu)
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk =>
        h.hheadS (Erases.const ha hsa hnr) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk)
      ha hsa
  case fixVar => intro _ _ _ _ _ _ _ _ _ hfix _ _; exact fundC7_fixVar hfix
  case constFix => exact h.constFix
  case ctor =>
    intro c cv iid _ _ _ us as as' hc hnp hid hle hlen hes ih hcl hΓ
    have hcl' := AbsFV.closedn_mkApps.1 hcl
    exact fundC7_ctor henv hE hsub hc hnp hid hle hlen (h.hCtorL c cv iid hc hid)
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk =>
        h.hheadS (Erases.ctor hc hnp hid hle hlen hes) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr
          hp hk)
      (fun i a a' ha ha' => ih i a a' ha ha' (hcl'.2 a' (List.mem_of_getElem? ha')) hΓ)
  case cases => exact h.cases
  case casesReduced => exact h.casesReduced
  case eta =>
    intro c us e' _ _ _ t as heta her ih hcl hΓ
    exact fundC7_eta henv hE hsub heta (fun ci hci => hTcl_of_progEnv7 henv hE hsub c us ci hci)
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk =>
        h.hheadS (Erases.eta heta her) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk)
      (ih hcl hΓ)
  case proj =>
    intro S iid iv _ _ _ e e' i hss hid hfd hdisj he ih hcl hΓ
    by_cases hP : PropInductive E B S
    · exact fundC7_projP hE h.hhc hP (h.hIndP S iv iid hfd hid hP)
        (ih (by simpa [closedn] using hcl) hΓ)
    · exact h.proj hss hid hfd hdisj he hP ih hcl hΓ
  case litZero =>
    intro iid _ _ _ hiid _ hΓ
    obtain ⟨hL0, _, _, _, hL1, hpos⟩ := h.hNat iid hiid
    exact fundC7_litN hE h.hhc h.hlev hΓ hiid hL0 hL1 hpos (.litZero hiid)
  case litSucc =>
    intro iid _ _ _ _ _ hiid hk _ _ hΓ
    obtain ⟨hL0, _, _, _, hL1, hpos⟩ := h.hNat iid hiid
    exact fundC7_litN hE h.hhc h.hlev hΓ hiid hL0 hL1 hpos (.litSucc hiid hk)
  case quotMk =>
    intro c qv _ _ _ a a' us α r extra extra' hc hk ha hlex hext iha _ hcl hΓ
    have hcl' := AbsFV.closedn_mkApps.1 hcl
    exact fundC7_quotMk henv hE hsub h.hL h.hrule h.hunf h.hpre h.heta hc hk hlex hcl'.1
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk' =>
        h.hheadS (Erases.quotMk hc hk ha hlex hext) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr
          hp hk')
      (iha hcl'.1 hΓ)
  case quotLift =>
    intro c qv _ Γ Δ f f' q q' us α r β hh extra extra' hc hk hf hq hlex hext ihf ihq ihx hcl hΓ
    have hcl' := AbsFV.closedn_mkApps.1 hcl
    have ihf' := ihf hcl'.1 hΓ
    have ihq' := ihq (hcl'.2 q' (by simp)) hΓ
    have hcl0 : closedn Δ.length (mkApps f' [q']) = true :=
      AbsFV.closedn_mkApps.2 ⟨hcl'.1, fun a ha => hcl'.2 a (by simp at ha; simp [ha])⟩
    have h0 := fundC7_quotLift0 (us := us) (α := α) (r := r) (β := β) (h := hh) henv hE hsub hc hk
      (h.quotLiftProp hc hk hf hq ihf ihq hcl0 hΓ)
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk' =>
        h.hheadS (Erases.quotLift (extra := []) (extra' := []) hc hk hf hq rfl
          (fun _ _ _ hx => by simp at hx)) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk')
      ihf' ihq'
    exact fundC7_quotLiftX henv hE hsub h.hL h.hrule h.hunf h.hpre h.heta hc hk hlex
      (fun a' ha' => hcl'.2 a' (List.mem_cons_of_mem _ ha'))
      (fun es es' hp hp' hl k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp1 hk' =>
        h.hheadS (Erases.quotLift hc hk hf hq hl (fun i x x' hx hx' =>
          hext i x x' (prefix_getElem?7 hp hx) (prefix_getElem?7 hp' hx')))
          k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp1 hk')
      h0
      (fun i x x' hx hx' =>
        ihx i x x' hx hx' (hcl'.2 x' (List.mem_cons_of_mem _ (List.mem_of_getElem? hx'))) hΓ)
  case recLet => exact h.recLet
  case recFix => exact h.recFix
  case mdata => intro _ _ _ _ _ _ _ ih hcl hΓ; exact fundC7_mdata h.hhc (ih hcl hΓ)
  case box => intro _ _ _ _ her _ _; exact fundC7_boxT henv hE her
  case done => exact h.altDone
  case alam => exact h.altLam
  case intro => exact h.altIntro


/-- **The closed form** (instances in argument position): the erasure of a closed term, closed in
λ□ (a decidable check), simulates every costed run, at every step. -/
theorem simRelC7_closed (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (h : FundC7Open E B lps Rule σ C L K Alt) {e : Lean.Expr} {tb : LBTerm}
    (her : Erases E B lps σ .nil [] e tb) (hcl : closedn 0 tb = true) {k : Nat} (hk : k ≤ K) :
    SimRelC7 E B lps Rule σ C L k e tb := by
  intro t₀ T₀ ht hty v c hc hv
  have hT : EnvTypedD6 E B lps .nil ([] : MLCtx ζ lps.length 0) [] :=
    ⟨rfl, nofun, fun v => v.elim0, fun v => v.elim0, nofun⟩
  exact fundamentalC7 henv hE hsub h her hcl .nil k hk [] [] [] hT ⟨rfl, rfl, nofun⟩ t₀ T₀ ht hty
    v c hc hv

/-- **The outer induction of the assembly** (CertiRocq's fundamental theorem is proved for a
program whose global definitions are closed λ-bound functions; MetaRocq's `erases_correct` takes
`erases_global` and uses it at `eval_delta`): the global environment's simulation `hglob` below a
step bound `K` follows, by induction on the bound, from the erasures of the unfolded constants'
values in the λ□ environment (`hglobE`: for every constant with a δ rule a λ□ declaration whose
closed body is an erasure of the value at the declaration's level parameters, as the erasure relation on
declarations has it; `Erases.instLevels` carries it to the level instances at which the constant translates,
`ProgEnv.unfold_delta`), by the closed form at the previous
bound; a `delta` run of cost `m + 1 ≤ k` uses the simulation of the value at step `k - 1`
(the constant case). `hrest`: the open cases other than `hglob`, at every bound. -/
theorem fundC7Open_of_envErases7 (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (hrest : ∀ K, (∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr) (us : List Level),
        σ.unfold? c = some (ci, body) →
        (∃ t₀ : Metalean.Expr ζ lps.length 0, TrM E B lps .nil [] (.const c us) t₀) →
        ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
          ∀ k, k < K →
            SimRelC7 E B lps Rule σ C L k (Pure.instLevels ci.levelParams us body) bb) →
      FundC7Open E B lps Rule σ C L K Alt)
    (hglobE : ∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr),
      σ.unfold? c = some (ci, body) →
      ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
        closedn 0 bb = true ∧ Erases E B ci.levelParams σ .nil [] body bb) :
    ∀ K, FundC7Open E B lps Rule σ C L K Alt := by
  intro K
  induction K with
  | zero =>
    refine hrest 0 fun c ci body us hu _ => ?_
    obtain ⟨decl, bb, h1, h2, -, -⟩ := hglobE c ci body hu
    exact ⟨decl, bb, h1, h2, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ K ih =>
    refine hrest (K + 1) fun c ci body us hu ⟨t, hc⟩ => ?_
    obtain ⟨decl, bb, h1, h2, hcl, her⟩ := hglobE c ci body hu
    obtain ⟨v, η, ls, rfl, rfl, -, hls, htr, -⟩ := henv.unfold_delta hsub hu hc
    have her' : Erases E B lps σ .nil [] (Pure.instLevels v.levelParams us v.value) bb :=
      Erases.instLevels henv hE hsub hls htr her
    exact ⟨decl, bb, h1, h2, fun k hk =>
      simRelC7_closed henv hE hsub ih her' hcl (Nat.lt_succ_iff.mp hk)⟩

/-- **The erasures of the unfolded constants from the erased declarations** (MetaRocq's `erases_global`,
`MR E/Extract.v`): when the λ□ environment holds, for every declaration of the evaluation
environment, a declaration that erases it (in the erasure relation on declarations, which the dependency relation carries for
the constants of an erased term) and its bodies are closed (`LenvClosed`), the hypothesis `hglobE` of
the outer induction holds. A constant with a δ rule is a definition that is not remapped and
not erased through a pre-definition, so its λ□ body is an erasure of its value. -/
theorem hglobE_of_erasesDecl7 (hL : LenvClosed L)
    (hdecl : ∀ (c : Name) (ci : ConstantInfo), findDecl σ.decls c = some ci →
      ∃ cb, lookupConst L (toKername c) = some cb ∧ ErasesDecl E B σ ci cb) :
    ∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr), σ.unfold? c = some (ci, body) →
      ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
        closedn 0 bb = true ∧ Erases E B ci.levelParams σ .nil [] body bb := by
  intro c ci body hu
  have hfd : findDecl σ.decls c = some ci ∧ ∃ v, ci = .defnInfo v ∧ body = v.value ∧
      σ.axiomatized ci = false ∧ σ.recPre? ci = none := by
    unfold EvalEnv.unfold? at hu
    split at hu
    · rename_i v hv
      split at hu
      · cases hu
      · rename_i hc
        cases hu
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hc
        exact ⟨hv, v, rfl, rfl, hc.1.1, hc.2⟩
    · cases hu
  obtain ⟨hfd, v, rfl, rfl, hax, hpre⟩ := hfd
  obtain ⟨cb, hl, hd⟩ := hdecl c _ hfd
  unfold ErasesDecl at hd
  rw [show (ConstantInfo.defnInfo v).value? true = some v.value from rfl] at hd
  rcases hd with ⟨h1, -⟩ | ⟨-, -, b', hb', her⟩ | ⟨-, pre, x, b, t, h1, -⟩
  · rw [hax] at h1; cases h1
  · exact ⟨cb, b', hl, hb', (hL _ _ _ hl hb').1, her⟩
  · rw [hpre] at h1; cases h1

/-- **The facts `hCtorL` and `hIndP` of `FundC7Open` from the erased inductive blocks**: when
the λ□ environment erases every inductive of the evaluation environment that has a λ□ identifier
(`ErasesInd`, which the dependency relation carries at constructors, cases and projections;
MetaRocq's `erases_mutual_inductive_body`), it holds the constructors with their arities
(`SimInd.lookupCtor_of`) and marks the blocks in `Prop` as propositional
(`SimInd.indIsPropAndPars_of`). -/
theorem hCtorL_hIndP_of_erasesInd7 (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hind : ∀ (T : Name) (iid : InductiveId), IndIdOf σ T = some iid → ErasesInd E B σ L T) :
    (∀ (c : Name) (cv : ConstructorVal) (iid : InductiveId),
      findDecl σ.decls c = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid →
      ∃ (mib : MutualInductiveBody) (ob : OneInductiveBody) (cb : ConstructorBody),
        lookupCtor L iid cv.cidx = some (mib, ob, cb) ∧
          cv.numParams + cv.numFields ≤ mib.npars + cb.nargs) ∧
    ∀ (S : Name) (iv : InductiveVal) (iid : InductiveId),
      findDecl σ.decls S = some (.inductInfo iv) → IndIdOf σ S = some iid →
      PropInductive E B S → indIsPropAndPars L iid = some (true, iv.numParams) := by
  refine ⟨fun c cv iid hc hid => ?_, fun S iv iid hfd hid hP => ?_⟩
  · obtain ⟨mib, ob, cb, hl, h1, h2, -⟩ :=
      SimInd.lookupCtor_of henv hsub hc hid (hind _ _ hid)
    exact ⟨mib, ob, cb, hl, by omega⟩
  · obtain ⟨b, hb, hiff⟩ := SimInd.indIsPropAndPars_of hid (hind S iid hid) hfd
    obtain rfl : b = true := hiff.2 hP
    exact hb

/-- **The fact `hNat` of `FundC7Open` from the constructors' λ□ entries** (`hCtorL`) when the
evaluation environment declares `Nat.zero` and `Nat.succ` as the constructors `0` and `1` of `Nat`,
the second with a field (as Lean's `Nat` does; a fact of the declarations, decidable on a
closure). Counterpart: none (MetaRocq erases primitive integers, not unary literals). -/
theorem hNat_of_ctors7
    (hCtorL : ∀ (c : Name) (cv : ConstructorVal) (iid : InductiveId),
      findDecl σ.decls c = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid →
      ∃ (mib : MutualInductiveBody) (ob : OneInductiveBody) (cb : ConstructorBody),
        lookupCtor L iid cv.cidx = some (mib, ob, cb) ∧
          cv.numParams + cv.numFields ≤ mib.npars + cb.nargs)
    {cv0 cv1 : ConstructorVal}
    (h0 : findDecl σ.decls ``Nat.zero = some (.ctorInfo cv0)) (hi0 : cv0.induct = ``Nat)
    (hx0 : cv0.cidx = 0)
    (h1 : findDecl σ.decls ``Nat.succ = some (.ctorInfo cv1)) (hi1 : cv1.induct = ``Nat)
    (hx1 : cv1.cidx = 1) (hf1 : 0 < cv1.numParams + cv1.numFields) :
    ∀ iid, IndIdOf σ ``Nat = some iid →
      lbAtom defaultFlags L (.construct iid 0 []) = true ∧
      ∃ (m : MutualInductiveBody) (i : OneInductiveBody) (cd : ConstructorBody),
        lookupCtor L iid 1 = some (m, i, cd) ∧ 0 < m.npars + cd.nargs := by
  intro iid hiid
  obtain ⟨m0, i0, c0, hl0, -⟩ := hCtorL _ cv0 iid h0 (by rw [hi0]; exact hiid)
  obtain ⟨m1, i1, c1, hl1, hle⟩ := hCtorL _ cv1 iid h1 (by rw [hi1]; exact hiid)
  rw [hx0] at hl0
  rw [hx1] at hl1
  exact ⟨by simp [lbAtom, defaultFlags, hl0], m1, i1, c1, hl1, by omega⟩

/-- **The closed form over the global environment's erasures**: the erasure of a closed term,
closed in λ□, simulates every costed run at every step, relative to the open cases other than
`hglob` (`hrest`) and to the erasures of the unfolded constants (`hglobE`). Counterpart: MetaRocq's
`erases_correct` under `erases_global` (`MR E/ErasureCorrectness.v`). -/
theorem simRelC7_closed_env (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (hrest : ∀ K, (∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr) (us : List Level),
        σ.unfold? c = some (ci, body) →
        (∃ t₀ : Metalean.Expr ζ lps.length 0, TrM E B lps .nil [] (.const c us) t₀) →
        ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
          ∀ k, k < K →
            SimRelC7 E B lps Rule σ C L k (Pure.instLevels ci.levelParams us body) bb) →
      FundC7Open E B lps Rule σ C L K Alt)
    (hglobE : ∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr),
      σ.unfold? c = some (ci, body) →
      ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
        closedn 0 bb = true ∧ Erases E B ci.levelParams σ .nil [] body bb)
    {e : Lean.Expr} {tb : LBTerm} (her : Erases E B lps σ .nil [] e tb)
    (hcl : closedn 0 tb = true) (k : Nat) : SimRelC7 E B lps Rule σ C L k e tb :=
  simRelC7_closed henv hE hsub (fundC7Open_of_envErases7 henv hE hsub hrest hglobE k) her hcl
    (Nat.le_refl k)

end

/-! ## A witness: no declarations, no rule instances -/

/-- The evaluation environment without declarations. -/
def emptyEvalEnv7 : EvalEnv where
  decls := []
  axiomatized := fun _ => false
  recPre? := fun _ => none

theorem emptyEvalEnv7_casesOn (c : Name) : emptyEvalEnv7.casesOn? c = none := by
  unfold EvalEnv.casesOn?
  cases casesInfo? emptyEvalEnv7.decls c <;> simp [findDecl, emptyEvalEnv7]

theorem emptyEvalEnv7_specialArity (c : Name) : specialArity emptyEvalEnv7 c = none := by
  unfold specialArity
  rw [emptyEvalEnv7_casesOn]
  simp [findDecl, emptyEvalEnv7]

/-- **The runs of an application without declarations and without rule instances** are β and
`appCong` runs. -/
theorem srcEvalDC_app_empty7 {C : Lean.Expr → Lean.Expr → Prop} {c : Nat} {f a v : Lean.Expr}
    (h : SrcEvalDC (fun _ _ _ => False) emptyEvalEnv7 C c (.app f a) v) :
    (∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      c = c1 + c2 + c3 + 1 ∧
      SrcEvalDC (fun _ _ _ => False) emptyEvalEnv7 C c1 f (.lam x A' b bi) ∧
      SrcEvalDC (fun _ _ _ => False) emptyEvalEnv7 C c2 a a' ∧
      SrcEvalDC (fun _ _ _ => False) emptyEvalEnv7 C c3 (b.instantiate1' a') v) ∨
    ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
      SrcEvalDC (fun _ _ _ => False) emptyEvalEnv7 C c1 f f' ∧ ¬ BlocksCong emptyEvalEnv7 f' ∧
      SrcEvalDC (fun _ _ _ => False) emptyEvalEnv7 C c2 a a' := by
  generalize hx : Lean.Expr.app f a = x at h
  cases h with
  | beta _ h1 h2 h3 => cases hx; exact .inl ⟨_, _, _, _, _, _, _, _, rfl, h1, h2, h3⟩
  | appCong _ h1 hnb h2 => cases hx; exact .inr ⟨_, _, _, _, rfl, rfl, h1, hnb, h2⟩
  | head hr => exact hr.elim
  | deltaRec hd => simp [findDecl, emptyEvalEnv7] at hd
  | eta he =>
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt he
    simp [emptyEvalEnv7_specialArity] at har
  | ctor hd => simp [findDecl, emptyEvalEnv7] at hd
  | casesIota hco | casesLitZero hco | casesLitSucc hco | casesProof hco =>
    simp [emptyEvalEnv7_casesOn] at hco
  | quotMk hd | quotLift hd => simp [findDecl, emptyEvalEnv7] at hd
  | recIota hd | recIotaMut hd | recIotaNested hd => simp [findDecl, emptyEvalEnv7] at hd
  | zeta | delta | constAtom | proj | projProp | lit | mdata => cases hx
  | atom ha => subst hx; simp [SrcAtom] at ha

/-- **The open cases hold without declarations and without rule instances**: every spine rule
reads a declaration, the head rule a rule instance, and the application's runs are β or
`appCong`. -/
theorem fundC7Open_witness {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (lps : List Name)
    (C : Lean.Expr → Lean.Expr → Prop) (K : Nat) :
    FundC7Open E (fun _ => none) lps (fun _ _ _ => False) emptyEvalEnv7 C [] K
      (fun _ _ _ _ _ => True) where
  hval := fun _ _ _ h₁ h₂ => runFixed_noRule h₁ h₂
  hhc := fun _ _ _ h => h.elim
  hL := fun _ _ _ h => by simp [lookupConst] at h
  hrule := fun _ _ _ h => h.elim
  hunf := fun _ _ _ h => by simp [EvalEnv.unfold?, findDecl, emptyEvalEnv7] at h
  hpre := fun _ _ _ _ h => by simp [emptyEvalEnv7] at h
  heta := fun _ _ _ _ h => by
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt h
    simp [emptyEvalEnv7_specialArity] at har
  hlev := fun _ h => by simp at h
  hNat := fun _ h => by simp [IndIdOf, findDecl, emptyEvalEnv7] at h
  hglob := fun _ _ _ _ h => by simp [EvalEnv.unfold?, findDecl, emptyEvalEnv7] at h
  hheadS := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim
  hCtorL := fun _ _ _ h => by simp [findDecl, emptyEvalEnv7] at h
  hIndP := fun _ _ _ h => by simp [findDecl, emptyEvalEnv7] at h
  appSpecial := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht _ hnd =>
    absurd (happSp_of_hns7 (fun ⟨_, _, _, _, hb, _⟩ => by simp at hb) ht) hnd
  appOther := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hnβ hncg => by
    rcases srcEvalDC_app_empty7 hv with h | h
    · exact absurd h hnβ
    · exact absurd h hncg
  constFix := fun h1 => by simp [findDecl, emptyEvalEnv7] at h1
  cases := fun h1 => by simp [emptyEvalEnv7_casesOn] at h1
  casesReduced := fun h1 => by simp [emptyEvalEnv7_casesOn] at h1
  proj := fun _ _ h1 => by simp [findDecl, emptyEvalEnv7] at h1
  quotLiftProp := fun h1 => by simp [findDecl, emptyEvalEnv7] at h1
  recLet := fun h1 => by simp [findDecl, emptyEvalEnv7] at h1
  recFix := fun h1 => by simp [findDecl, emptyEvalEnv7] at h1
  altDone := fun _ _ => trivial
  altLam := fun _ _ _ _ => trivial
  altIntro := fun _ _ _ _ => trivial

/-- **The hypotheses of the outer induction are satisfiable**: without declarations no constant
has a δ rule (`hglobE`), and the open cases hold at every bound (`fundC7Open_witness`, `hrest`). -/
theorem hglobE_witness7 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) :
    ∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr),
      emptyEvalEnv7.unfold? c = some (ci, body) →
      ∃ decl bb, lookupConst ([] : GlobalDeclarations) (toKername c) = some decl ∧
        decl.cst_body = some bb ∧ closedn 0 bb = true ∧
        Erases E (fun _ => none) ci.levelParams emptyEvalEnv7 .nil [] body bb :=
  fun _ _ _ h => by simp [EvalEnv.unfold?, findDecl, emptyEvalEnv7] at h

end EraseProof.Partial
