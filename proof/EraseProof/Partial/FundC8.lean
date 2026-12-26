import EraseProof.Partial.FundC7

/-!
# The fundamental lemma with the dependencies of the λ□ term

`fundamentalC8` is the assembly `fundamentalC7` with the motive `FundC8S`. Besides the closedness
of the λ□ term, this motive asks that the constants of the term are erased in the λ□ environment
`L` (the dependency relation, MetaRocq's `erases_deps`). The structure `FundC8Open` collects the
open cases. It asks the simulation of an unfolded constant only when the λ□ constant is a
dependency, and it has no field for the λ□ entries of constructors, blocks and `Nat`: these come
from the dependencies (`ctorL_of_deps8`, `indP_of_deps8`, `natL_of_deps8`). The outer induction
`fundC8Open_of_envErases8` takes the erasures of the unfolded constants that are dependencies;
`hglobE8_of_deps` gives them from `LenvClosed L` and `KernameInj`. `simRelC8_closed_env` is the
closed form.

Counterpart: MetaRocq's `erases_correct` with `erases_deps` (`MR E/ErasureCorrectness.v`,
`MR E/Extract.v:324`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

/-- The dependencies of the parts of a λ□ application spine (inversion of the erasure relation on the dependencies). -/
theorem erasesDeps_mkApps8 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {L : GlobalDeclarations} : ∀ {args : List LBTerm} {f : LBTerm},
    ErasesDeps E B σ L (mkApps f args) → ErasesDeps E B σ L f ∧ ∀ a ∈ args, ErasesDeps E B σ L a
  | [], _, h => ⟨h, fun _ h => by cases h⟩
  | a :: args, f, h => by
    obtain ⟨h1, h2⟩ := erasesDeps_mkApps8 (args := args) (f := .app f a) h
    cases h1 with
    | app hf ha =>
      exact ⟨hf, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha
        · exact h2 x hx⟩

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
variable (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations)

/-- **The motive of the assembly with dependencies**: an erasure whose λ□ term is closed below
the context's locals and has its constants erased in `L`, in a well-formed
context, satisfies `FundC7`. -/
def FundC8S (K : Nat) {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (e : Lean.Expr) (tb : LBTerm) : Prop :=
  closedn Δ.length tb = true → ErasesDeps E B σ L tb → E[Γ] ⊢ ok →
    FundC7 E B lps Rule σ C L K Γ Δ e tb

/-- **The open cases of the fundamental lemma with the λ□ term's dependencies** (`FundC7Open` over
the motive `FundC8S`; `hglob` asked at the constants of the erased term), as named hypotheses (one field per case not
proved yet, and the environment's facts the proved cases use). `Alt` is the motive of the
`casesOn` alternatives. -/
structure FundC8Open (K : Nat) (Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
    Nat → Lean.Expr → List BinderName × LBTerm → Prop) : Prop where
  /-- The values of runs are fixed points. -/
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
  /-- The global environment's simulation (the outer induction on the global environment). -/
  hglob : ∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr) (us : List Level),
    σ.unfold? c = some (ci, body) → ErasesDeps E B σ L (.const (toKername c)) →
    (∃ t₀ : Metalean.Expr ζ lps.length 0, TrM E B lps .nil [] (.const c us) t₀) →
      ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
        ∀ k, k < K → SimRelC7 E B lps Rule σ C L k (Pure.instLevels ci.levelParams us body) bb
  /-- The head rule's own case (`HeadSimC7`). -/
  hheadS : HeadSimC7 E B lps Rule σ C L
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
  /-- A recursive constant erased to a λ□ fixpoint. -/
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
    FundC8S E B lps Rule σ C L K .nil [(some x_1, .vfix t)]
        (Pure.instLevels ci.levelParams us pre) b →
      FundC8S E B lps Rule σ C L K Γ Δ (.const c us) (.fix [⟨fixDefName c, toBvar x_1 0 b, 0⟩] 0)
  /-- A `casesOn` spine erased to a λ□ `case`. -/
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
    FundC8S E B lps Rule σ C L K Γ Δ maj maj' →
    (∀ (i : Nat) (cn : Name) (alt : Lean.Expr) (br : List BinderName × LBTerm) (k : Nat),
      iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → Alt Γ Δ k alt br) →
    (∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      FundC8S E B lps Rule σ C L K Γ Δ a a') →
    FundC8S E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ alts ++ extra).toArray)
      (mkApps (.case (iid, iv.numParams) maj' brs) extra')
  /-- A `casesOn` spine erased to its only alternative applied to `□`s. -/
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
    FundC8S E B lps Rule σ C L K Γ Δ alt alt' →
    (∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      FundC8S E B lps Rule σ C L K Γ Δ a a') →
    FundC8S E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ extra).toArray)
      (mkApps alt' (List.replicate cv.numFields .box ++ extra'))
  /-- A projection out of a structure that is not in `Prop`. -/
  proj : ∀ {S : Name} {iid : InductiveId} {iv : InductiveVal} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {e : Lean.Expr}
    {e' : LBTerm} {i : Nat} (_ : EraseProof.Subsingleton E B S) (_ : IndIdOf σ S = some iid)
    (_ : findDecl σ.decls S = some (.inductInfo iv))
    (_ : PropInductive E B S ∨ ∃ n u, arityShape iv.type = some (n, u) ∧ u.isNeverZero = true)
    (_ : Erases E B lps σ Γ Δ e e') (_ : ¬ PropInductive E B S),
    FundC8S E B lps Rule σ C L K Γ Δ e e' →
    FundC8S E B lps Rule σ C L K Γ Δ (.proj S i e) (.proj ⟨iid, iv.numParams, i⟩ e')
  /-- A `Quot.lift` spine at the arity, at a static instance whose quotient argument has an erased
  type (a quotient of a proposition). -/
  quotLiftProp : ∀ {c : Name} {qv : QuotVal} {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x}
    {Δ : MLCtx ζ lps.length x} {f : Lean.Expr} {f' : LBTerm} {q : Lean.Expr} {q' : LBTerm}
    {us : List Level} {α r β h : Lean.Expr}
    (_ : findDecl σ.decls c = some (.quotInfo qv)) (_ : qv.kind = .lift)
    (_ : Erases E B lps σ Γ Δ f f') (_ : Erases E B lps σ Γ Δ q q'),
    FundC8S E B lps Rule σ C L K Γ Δ f f' → FundC8S E B lps Rule σ C L K Γ Δ q q' →
    closedn Δ.length (mkApps f' [q']) = true → ErasesDeps E B σ L (mkApps f' [q']) →
    E[Γ] ⊢ ok → ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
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
  /-- A recursor spine erased to a fixpoint below `let`s that bind the erased minors. -/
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
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), is[i]? = some x_1 → is'[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC8S E B lps Rule σ C L K Γ Δ maj maj' →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), extra[i]? = some x_1 → extra'[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC8S E B lps Rule σ C L K Γ Δ
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
      (mkApps (recLets 0 (mins'.zip minors)
        (mkApps F ((is' ++ [maj']).map (lbLift rv.numMinors 0)))) extra')
  /-- A recursor spine erased to a fixpoint with the erased minors substituted. -/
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
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), is[i]? = some x_1 → is'[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC8S E B lps Rule σ C L K Γ Δ maj maj' →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), extra[i]? = some x_1 → extra'[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC8S E B lps Rule σ C L K Γ Δ
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
      (mkApps (substl ws.reverse F) (is' ++ [maj'] ++ extra'))
  /-- An alternative without fields left. -/
  altDone : ∀ {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {e : Lean.Expr} {t : LBTerm} (_ : Erases E B lps σ Γ Δ e t),
    FundC8S E B lps Rule σ C L K Γ Δ e t → Alt Γ Δ 0 e ([], t)
  /-- An alternative that is a λ over its next field. -/
  altLam : ∀ {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {A : Lean.Expr} {A' : Metalean.Expr ζ lps.length x} {k : Nat} {b : Lean.Expr}
    {ns : List BinderName} {t : LBTerm} {x_1 : Name} {bi : BinderInfo}
    (_ : TrM E B lps Γ Δ A A') (_ : E[Γ] ⊢ A' typ)
    (_ : ErasesAlt E B lps σ (Γ.snoc A') (Δ.pushLam none) k b (ns, t)),
    Alt (Γ.snoc A') (Δ.pushLam none) k b (ns, t) →
    Alt Γ Δ (k + 1) (.lam x_1 A b bi) (binderNameOf x_1 :: ns, t)
  /-- An alternative applied to a new local for its next field. -/
  altIntro : ∀ {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {e : Lean.Expr} {e' A' : Metalean.Expr ζ lps.length x}
    {B'' : Metalean.Expr ζ lps.length (x + 1)} {k : Nat} {ns : List BinderName} {t : LBTerm}
    {nm : BinderName} (_ : TrM E B lps Γ Δ e e') (_ : E[Γ] ⊢ e' : .forallE A' B'')
    (_ : ErasesAlt E B lps σ (Γ.snoc A') (Δ.pushLam none) k
      (.app (e.liftLooseBVars' 0 1) (.bvar 0)) (ns, t)),
    Alt (Γ.snoc A') (Δ.pushLam none) k (.app (e.liftLooseBVars' 0 1) (.bvar 0)) (ns, t) →
    Alt Γ Δ (k + 1) e (nm :: ns, t)


end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **A constructor's λ□ entry from the dependencies**, at the
constructor of the erased term: the erased dependencies of a λ□ constructor carry the erased block
(`ErasesInd`), whose constructor entry has the constructor's arity (`SimInd.lookupCtor_of`);
the block is the constructor's when λ□ block names are injective (`BlockNamesInj`). -/
theorem ctorL_of_deps8 (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) {c : Name} {cv : ConstructorVal} {iid : InductiveId}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hid : IndIdOf σ cv.induct = some iid)
    (hd : ErasesDeps E B σ L (.construct iid cv.cidx [])) :
    ∃ (mib : MutualInductiveBody) (ob : OneInductiveBody) (cb : ConstructorBody),
      lookupCtor L iid cv.cidx = some (mib, ob, cb) ∧
        cv.numParams + cv.numFields ≤ mib.npars + cb.nargs := by
  cases hd with
  | construct hT hind _ =>
    obtain rfl := SimInd.indIdOf_inj hbinj hT hid
    obtain ⟨mib, ob, cb, hl, h1, h2, -⟩ := SimInd.lookupCtor_of henv hsub hc hid hind
    exact ⟨mib, ob, cb, hl, by omega⟩

/-- **A block's propositional mark from the dependencies**, at
the projection of the erased term: the erased dependencies of a λ□ projection carry the erased
block. -/
theorem indP_of_deps8 (hbinj : BlockNamesInj σ.decls) {S : Name} {iv : InductiveVal}
    {iid : InductiveId} {np i : Nat} {d : LBTerm} (hid : IndIdOf σ S = some iid)
    (hfd : findDecl σ.decls S = some (.inductInfo iv)) (hP : PropInductive E B S)
    (hd : ErasesDeps E B σ L (.proj ⟨iid, np, i⟩ d)) :
    indIsPropAndPars L iid = some (true, iv.numParams) := by
  cases hd with
  | proj hT hind _ =>
    obtain rfl := SimInd.indIdOf_inj hbinj hT hid
    obtain ⟨b, hb, hiff⟩ := SimInd.indIsPropAndPars_of hid hind hfd
    obtain rfl : b = true := hiff.2 hP
    exact hb

/-- **The check on `Nat`'s constructors**: if the closure declares `Nat.zero` and `Nat.succ`, they
are constructors of `Nat` with indices `0` and `1` and `Nat.succ` has an argument; otherwise the
closure has no inductive `Nat`. Counterpart: none. -/
def natCtorsB (decls : List ConstantInfo) : Bool :=
  match findDecl decls ``Nat.zero, findDecl decls ``Nat.succ with
  | some (.ctorInfo c0), some (.ctorInfo c1) =>
    c0.induct == ``Nat && c0.cidx == 0 && c1.induct == ``Nat && c1.cidx == 1 &&
      decide (0 < c1.numParams + c1.numFields)
  | _, _ => match findDecl decls ``Nat with
    | some (.inductInfo _) => false
    | _ => true

/-- **Soundness of `natCtorsB`**: when the evaluation environment has an inductive `Nat`, its
constructors `Nat.zero` and `Nat.succ` are declared with indices `0` and `1`. -/
theorem natCtors_of_B {σ : EvalEnv} (h : natCtorsB σ.decls = true) {iid : InductiveId}
    (hiid : IndIdOf σ ``Nat = some iid) :
    ∃ cv0 cv1, findDecl σ.decls ``Nat.zero = some (.ctorInfo cv0) ∧ cv0.induct = ``Nat ∧
      cv0.cidx = 0 ∧ findDecl σ.decls ``Nat.succ = some (.ctorInfo cv1) ∧
      cv1.induct = ``Nat ∧ cv1.cidx = 1 ∧ 0 < cv1.numParams + cv1.numFields := by
  unfold natCtorsB at h
  split at h
  · rename_i c0 c1 h0 h1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨c0, c1, h0, h.1.1.1.1, h.1.1.1.2, h1, h.1.1.2, h.1.2, h.2⟩
  · unfold IndIdOf at hiid
    split at hiid
    · rename_i iv hiv
      rw [hiv] at h
      cases h
    · cases hiid

/-- **`Nat`'s λ□ constructors from the dependencies**, at a
literal of the erased term: the literal's erasure is a λ□ constructor of `Nat`, whose
dependencies carry the erased block, which holds the constructors that `natCtorsB` finds. -/
theorem natL_of_deps8 (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (hNB : natCtorsB σ.decls = true) {iid : InductiveId}
    (hiid : IndIdOf σ ``Nat = some iid) {k : Nat} {args : List LBTerm}
    (hd : ErasesDeps E B σ L (.construct iid k args)) :
    lbAtom defaultFlags L (.construct iid 0 []) = true ∧
    ∃ (m : MutualInductiveBody) (i : OneInductiveBody) (cd : ConstructorBody),
      lookupCtor L iid 1 = some (m, i, cd) ∧ 0 < m.npars + cd.nargs := by
  cases hd with
  | construct hT hind _ =>
    obtain rfl := SimInd.indIdOf_inj hbinj hT hiid
    obtain ⟨cv0, cv1, h0, hi0, hx0, h1, hi1, hx1, hf1⟩ := natCtors_of_B hNB hiid
    obtain ⟨m0, i0, c0, hl0, -, -, -⟩ :=
      SimInd.lookupCtor_of henv hsub h0 (by rw [hi0]; exact hiid) (by rw [hi0]; exact hind)
    obtain ⟨m1, i1, c1, hl1, hnp1, hna1, -⟩ :=
      SimInd.lookupCtor_of henv hsub h1 (by rw [hi1]; exact hiid) (by rw [hi1]; exact hind)
    rw [hx0] at hl0
    rw [hx1] at hl1
    exact ⟨by simp [lbAtom, defaultFlags, hl0], m1, i1, c1, hl1, by omega⟩

/-- **The fundamental lemma over `SrcEvalDC` with the λ□ term's dependencies, assembled**
(CertiRocq's fundamental theorem of `preord_exp`; MetaRocq's `erases_correct` with `erases_deps`):
by induction on the erasure, with the motive `FundC8S`, the proved cases (those of `fundamentalC7`) and the open
cases of `FundC8Open`. -/
theorem fundamentalC8 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (hNB : natCtorsB σ.decls = true)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (h : FundC8Open E B lps Rule σ C L K Alt)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {tb : LBTerm} (he : Erases E B lps σ Γ Δ e tb) : FundC8S E B lps Rule σ C L K Γ Δ e tb := by
  refine Erases.rec (motive_1 := fun Γ Δ e tb _ => FundC8S E B lps Rule σ C L K Γ Δ e tb)
    (motive_2 := fun Γ Δ k e br _ => Alt Γ Δ k e br)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro he
  case bvar => intro _ _ _ _ _ _ _; exact fundC7_bvar hE h.hval
  case fvar => intro _ _ _ _ _ _ _; exact fundC7_fvar
  case lam =>
    intro _ _ _ _ _ _ _ _ _ hA hAty _ ih hcl hd hΓ
    cases hd with
    | lambda hb =>
    exact fundC7_lamT henv hE h.hhc hA hAty
      (ih (by simpa [closedn, MLCtx.pushLam] using hcl) hb (.snoc hΓ hAty))
  case letE =>
    rintro _ _ _ _ _ _ _ _ _ _ _ hv ⟨Tv, hvT⟩ _ _ ihv ihb hcl hd hΓ
    simp only [closedn, Bool.and_eq_true] at hcl
    cases hd with
    | letIn hdv hdb =>
    exact fundC7_letET henv hE h.hL h.hhc h.hrule h.hunf h.hpre h.heta hv hvT hcl.1
      (ihv hcl.1 hdv hΓ) (ihb (by simpa using hcl.2) hdb hΓ)
  case app =>
    intro _ _ _ _ _ _ _ hsp hf ha ihf iha hcl hd hΓ
    cases hd with
    | app hdf hda =>
    have hcl' := hcl
    simp only [closedn, Bool.and_eq_true] at hcl'
    exact fundC7_appG hE h.hL h.hrule h.hunf h.hpre h.heta (ihf hcl'.1 hdf hΓ) (iha hcl'.2 hda hΓ)
      (h.appSpecial hsp hf ha (ihf hcl'.1 hdf hΓ) (iha hcl'.2 hda hΓ) hcl hΓ) hcl'.2
      (h.appOther hsp hf ha (ihf hcl'.1 hdf hΓ) (iha hcl'.2 hda hΓ) hcl hΓ)
  case const =>
    intro c _ _ _ us ha hsa hnr _ hd _
    exact fundC7_const henv hE hsub (fun ci body hu => h.hglob c ci body us hu hd)
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk =>
        h.hheadS (Erases.const ha hsa hnr) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk)
      ha hsa
  case fixVar => intro _ _ _ _ _ _ _ _ _ hfix _ _ _; exact fundC7_fixVar hfix
  case constFix => exact h.constFix
  case ctor =>
    intro c cv iid _ _ _ us as as' hc hnp hid hle hlen hes ih hcl hd hΓ
    have hcl' := AbsFV.closedn_mkApps.1 hcl
    have hd' := (erasesDeps_mkApps8 hd).2
    exact fundC7_ctor henv hE hsub hc hnp hid hle hlen
      (ctorL_of_deps8 henv hsub hbinj hc hid (erasesDeps_mkApps8 hd).1)
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk =>
        h.hheadS (Erases.ctor hc hnp hid hle hlen hes) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr
          hp hk)
      (fun i a a' ha ha' => ih i a a' ha ha' (hcl'.2 a' (List.mem_of_getElem? ha'))
        (hd' a' (List.mem_of_getElem? ha')) hΓ)
  case cases => exact h.cases
  case casesReduced => exact h.casesReduced
  case eta =>
    intro c us e' _ _ _ t as heta her ih hcl hd hΓ
    exact fundC7_eta henv hE hsub heta (fun ci hci => hTcl_of_progEnv7 henv hE hsub c us ci hci)
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk =>
        h.hheadS (Erases.eta heta her) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk)
      (ih hcl hd hΓ)
  case proj =>
    intro S iid iv _ _ _ e e' i hss hid hfd hdisj he ih hcl hd hΓ
    by_cases hP : PropInductive E B S
    · have hIP := indP_of_deps8 hbinj hid hfd hP hd
      cases hd with
      | proj _ _ hde =>
      exact fundC7_projP hE h.hhc hP hIP
        (ih (by simpa [closedn] using hcl) hde hΓ)
    · exact h.proj hss hid hfd hdisj he hP ih hcl hd hΓ
  case litZero =>
    intro iid _ _ _ hiid _ hd hΓ
    obtain ⟨hL0, _, _, _, hL1, hpos⟩ := natL_of_deps8 henv hsub hbinj hNB hiid hd
    exact fundC7_litN hE h.hhc h.hlev hΓ hiid hL0 hL1 hpos (.litZero hiid)
  case litSucc =>
    intro iid _ _ _ _ _ hiid hk _ _ hd hΓ
    cases hd with
    | app hdc _ =>
    obtain ⟨hL0, _, _, _, hL1, hpos⟩ := natL_of_deps8 henv hsub hbinj hNB hiid hdc
    exact fundC7_litN hE h.hhc h.hlev hΓ hiid hL0 hL1 hpos (.litSucc hiid hk)
  case quotMk =>
    intro c qv _ _ _ a a' us α r extra extra' hc hk ha hlex hext iha _ hcl hd hΓ
    have hcl' := AbsFV.closedn_mkApps.1 hcl
    have hd' := erasesDeps_mkApps8 hd
    exact fundC7_quotMk henv hE hsub h.hL h.hrule h.hunf h.hpre h.heta hc hk hlex hcl'.1
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk' =>
        h.hheadS (Erases.quotMk hc hk ha hlex hext) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr
          hp hk')
      (iha hcl'.1 hd'.1 hΓ)
  case quotLift =>
    intro c qv _ Γ Δ f f' q q' us α r β hh extra extra' hc hk hf hq hlex hext ihf ihq ihx hcl hd hΓ
    have hcl' := AbsFV.closedn_mkApps.1 hcl
    have hd' := erasesDeps_mkApps8 hd
    have ihf' := ihf hcl'.1 hd'.1 hΓ
    have ihq' := ihq (hcl'.2 q' (by simp)) (hd'.2 q' (by simp)) hΓ
    have hcl0 : closedn Δ.length (mkApps f' [q']) = true :=
      AbsFV.closedn_mkApps.2 ⟨hcl'.1, fun a ha => hcl'.2 a (by simp at ha; simp [ha])⟩
    have h0 := fundC7_quotLift0 (us := us) (α := α) (r := r) (β := β) (h := hh) henv hE hsub hc hk
      (h.quotLiftProp hc hk hf hq ihf ihq hcl0 (.app hd'.1 (hd'.2 q' (by simp))) hΓ)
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
        ihx i x x' hx hx' (hcl'.2 x' (List.mem_cons_of_mem _ (List.mem_of_getElem? hx')))
          (hd'.2 x' (List.mem_cons_of_mem _ (List.mem_of_getElem? hx'))) hΓ)
  case recLet => exact h.recLet
  case recFix => exact h.recFix
  case mdata => intro _ _ _ _ _ _ _ ih hcl hd hΓ; exact fundC7_mdata h.hhc (ih hcl hd hΓ)
  case box => intro _ _ _ _ her _ _ _; exact fundC7_boxT henv hE her
  case done => exact h.altDone
  case alam => exact h.altLam
  case intro => exact h.altIntro


/-- **The closed form** (instances in argument position): the erasure of a closed term, closed in
λ□ (a decidable check), simulates every costed run, at every step. -/
theorem simRelC8_closed (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (hNB : natCtorsB σ.decls = true)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (h : FundC8Open E B lps Rule σ C L K Alt) {e : Lean.Expr} {tb : LBTerm}
    (her : Erases E B lps σ .nil [] e tb) (hcl : closedn 0 tb = true)
    (hd : ErasesDeps E B σ L tb) {k : Nat} (hk : k ≤ K) :
    SimRelC7 E B lps Rule σ C L k e tb := by
  intro t₀ T₀ ht hty v c hc hv
  have hT : EnvTypedD6 E B lps .nil ([] : MLCtx ζ lps.length 0) [] :=
    ⟨rfl, nofun, fun v => v.elim0, fun v => v.elim0, nofun⟩
  exact fundamentalC8 henv hE hsub hbinj hNB h her hcl hd .nil k hk [] [] [] hT ⟨rfl, rfl, nofun⟩
    t₀ T₀ ht hty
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
theorem fundC8Open_of_envErases8 (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hbinj : BlockNamesInj σ.decls)
    (hNB : natCtorsB σ.decls = true)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (hrest : ∀ K, (∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr) (us : List Level),
        σ.unfold? c = some (ci, body) → ErasesDeps E B σ L (.const (toKername c)) →
        (∃ t₀ : Metalean.Expr ζ lps.length 0, TrM E B lps .nil [] (.const c us) t₀) →
        ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
          ∀ k, k < K →
            SimRelC7 E B lps Rule σ C L k (Pure.instLevels ci.levelParams us body) bb) →
      FundC8Open E B lps Rule σ C L K Alt)
    (hglobE : ∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr),
      σ.unfold? c = some (ci, body) → ErasesDeps E B σ L (.const (toKername c)) →
      ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
        closedn 0 bb = true ∧ ErasesDeps E B σ L bb ∧
        Erases E B ci.levelParams σ .nil [] body bb) :
    ∀ K, FundC8Open E B lps Rule σ C L K Alt := by
  intro K
  induction K with
  | zero =>
    refine hrest 0 fun c ci body us hu hd _ => ?_
    obtain ⟨decl, bb, h1, h2, -, -, -⟩ := hglobE c ci body hu hd
    exact ⟨decl, bb, h1, h2, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ K ih =>
    refine hrest (K + 1) fun c ci body us hu hd ⟨t, hc⟩ => ?_
    obtain ⟨decl, bb, h1, h2, hcl, hdb, her⟩ := hglobE c ci body hu hd
    obtain ⟨v, η, ls, rfl, rfl, -, hls, htr, -⟩ := henv.unfold_delta hsub hu hc
    have her' : Erases E B lps σ .nil [] (Pure.instLevels v.levelParams us v.value) bb :=
      Erases.instLevels henv hE hsub hls htr her
    exact ⟨decl, bb, h1, h2, fun k hk =>
      simRelC8_closed henv hE hsub hbinj hNB ih her' hcl hdb (Nat.lt_succ_iff.mp hk)⟩

/-- **The erasures of the unfolded constants that are dependencies** (`hglobE` of
`fundC8Open_of_envErases8`) from the dependencies: the λ□ declaration of a dependency
erases the source declaration and its body has its own dependencies; the source
constant is the unfolded one when kernames are injective on the evaluation environment
(`KernameInj`). Counterpart: MetaRocq's
`erases_deps_tConst` (`MR E/Extract.v:324`). -/
theorem hglobE8_of_deps (hL : LenvClosed L) (hinj : KernameInj σ.decls) :
    ∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr), σ.unfold? c = some (ci, body) →
      ErasesDeps E B σ L (.const (toKername c)) →
      ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
        closedn 0 bb = true ∧ ErasesDeps E B σ L bb ∧
        Erases E B ci.levelParams σ .nil [] body bb := by
  intro c ci body hu hd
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
  generalize hkn : toKername c = kn at hd
  cases hd with
  | @const c' ci' cb hfd' hl hdecl hbody =>
    have hcc : c' = c := hinj c' c (by rw [hfd']; rfl) (by rw [hfd]; rfl) hkn.symm
    subst hcc
    rw [hfd] at hfd'
    cases hfd'
    unfold ErasesDecl at hdecl
    rw [show (ConstantInfo.defnInfo v).value? true = some v.value from rfl] at hdecl
    rcases hdecl with ⟨h1, -⟩ | ⟨-, -, b', hb', her⟩ | ⟨-, pre, x, b, t, h1, -⟩
    · rw [hax] at h1; cases h1
    · exact ⟨cb, b', hl, hb', (hL _ _ _ hl hb').1, hbody b' hb', her⟩
    · rw [hpre] at h1; cases h1

/-- **The closed form with the λ□ term's dependencies**: the erasure of a closed term, closed in λ□,
whose constants are erased in `L`, simulates every costed run at every step,
relative to the open cases other than `hglob` (`hrest`), when `L`'s bodies are closed and kernames
are injective. Counterpart: MetaRocq's `erases_correct` with `erases_deps`
(`MR E/ErasureCorrectness.v`). -/
theorem simRelC8_closed_env (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (hNB : natCtorsB σ.decls = true)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (hrest : ∀ K, (∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr) (us : List Level),
        σ.unfold? c = some (ci, body) → ErasesDeps E B σ L (.const (toKername c)) →
        (∃ t₀ : Metalean.Expr ζ lps.length 0, TrM E B lps .nil [] (.const c us) t₀) →
        ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
          ∀ k, k < K →
            SimRelC7 E B lps Rule σ C L k (Pure.instLevels ci.levelParams us body) bb) →
      FundC8Open E B lps Rule σ C L K Alt)
    (hL : LenvClosed L) (hinj : KernameInj σ.decls)
    {e : Lean.Expr} {tb : LBTerm} (her : Erases E B lps σ .nil [] e tb)
    (hcl : closedn 0 tb = true) (hd : ErasesDeps E B σ L tb) (k : Nat) :
    SimRelC7 E B lps Rule σ C L k e tb :=
  simRelC8_closed henv hE hsub hbinj hNB
    (fundC8Open_of_envErases8 henv hE hsub hbinj hNB hrest (hglobE8_of_deps hL hinj) k) her hcl hd
    (Nat.le_refl k)

end

/-- **The open cases hold without declarations and without rule instances**: every spine rule
reads a declaration, the head rule a rule instance, and the application's runs are β or
`appCong`. -/
theorem fundC8Open_witness {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (lps : List Name)
    (C : Lean.Expr → Lean.Expr → Prop) (K : Nat) :
    FundC8Open E (fun _ => none) lps (fun _ _ _ => False) emptyEvalEnv7 C [] K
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
  hglob := fun _ _ _ _ h => by simp [EvalEnv.unfold?, findDecl, emptyEvalEnv7] at h
  hheadS := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim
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

end EraseProof.Partial
