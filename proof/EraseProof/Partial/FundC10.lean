import EraseProof.Partial.ConstFix10
import EraseProof.Partial.AppBVar9
import EraseProof.Partial.AppSpecial10

/-!
# The fundamental lemma with the open cases as named hypotheses (`FundC10Open`)

`FundC10Open` is `FundC8Open` without the fields `constFix`, `appOther` and `appSpecial`:
`constFix` follows from the head rule's own case (`constFix_of10`); `appOther` from the head
rule's case, `RuleValHead9` and the case of a δ-recursive constant, which become the fields
`hRV` and `deltaRec`; `appSpecial` from `appOther` and `EtaSatConv10` (`appSpecial_of10`), a
conversion fact about the translation's η-terms that becomes the field `hη`.
`FundC10Open.toFundC8Open` rebuilds `FundC8Open`; `fundamentalC10` is `fundamentalC8` over it.
The open simulation cases named by `FundC10Open` are `deltaRec`,
`cases`, `casesReduced`, `proj` and `quotLiftProp`, `recLet`, `recFix`, and the motive `Alt` of the
alternatives.

Counterpart: MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v`) with `erases_deps`;
CertiRocq's fundamental theorem of `preord_exp`.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
variable (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations)

/-- **The open cases of the fundamental lemma**: `FundC8Open` with `constFix` proved,
`appOther` reduced to `RuleValHead9` and the case of a δ-recursive constant, and `appSpecial` to `EtaSatConv10`
(named hypotheses, one field per case not proved, and the environment's facts the proved cases
use). -/
structure FundC10Open (K : Nat)
    (Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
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
  /-- The typed image of an application whose head saturates under the static substitution is
  typed as the application of the images (`EtaSatConv10`; it gives the field `appSpecial`,
  `appSpecial_of10`). -/
  hη : EtaSatConv10 E B lps
  /-- The head rule's results have `ValHead9` when its premises' results have it. -/
  hRV : RuleValHead9 σ Rule
  /-- The runs by `deltaRec` of a δ-recursive constant applied at exactly its pre-definition's
  arity. -/
  deltaRec : AppDeltaRecExC9 E B lps Rule σ C L K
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
    FundC8S E B lps Rule σ C L K Γ Δ maj maj' →
    (∀ (i : Nat) (cn : Name) (alt : Lean.Expr) (br : List BinderName × LBTerm) (k : Nat),
      iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → Alt Γ Δ k alt br) →
    (∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      FundC8S E B lps Rule σ C L K Γ Δ a a') →
    FundC8S E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ alts ++ extra).toArray)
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
    FundC8S E B lps Rule σ C L K Γ Δ alt alt' →
    (∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      FundC8S E B lps Rule σ C L K Γ Δ a a') →
    FundC8S E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ extra).toArray)
      (mkApps alt' (List.replicate cv.numFields .box ++ extra'))
  /-- The `proj` rule at a structure that is not in `Prop`. -/
  proj : ∀ {S : Name} {iid : InductiveId} {iv : InductiveVal} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {e : Lean.Expr}
    {e' : LBTerm} {i : Nat} (_ : EraseProof.Subsingleton E B S) (_ : IndIdOf σ S = some iid)
    (_ : findDecl σ.decls S = some (.inductInfo iv))
    (_ : PropInductive E B S ∨ ∃ n u, arityShape iv.type = some (n, u) ∧ u.isNeverZero = true)
    (_ : Erases E B lps σ Γ Δ e e') (_ : ¬ PropInductive E B S),
    FundC8S E B lps Rule σ C L K Γ Δ e e' →
    FundC8S E B lps Rule σ C L K Γ Δ (.proj S i e) (.proj ⟨iid, iv.numParams, i⟩ e')
  /-- The `quotLift` rule at the arity, at a static instance whose quotient argument has an erased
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
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), is[i]? = some x_1 → is'[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC8S E B lps Rule σ C L K Γ Δ maj maj' →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), extra[i]? = some x_1 → extra'[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC8S E B lps Rule σ C L K Γ Δ
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
      (mkApps (substl ws.reverse F) (is' ++ [maj'] ++ extra'))
  /-- The `done` rule of the alternatives. -/
  altDone : ∀ {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {e : Lean.Expr} {t : LBTerm} (_ : Erases E B lps σ Γ Δ e t),
    FundC8S E B lps Rule σ C L K Γ Δ e t → Alt Γ Δ 0 e ([], t)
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

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}
  {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
    Nat → Lean.Expr → List BinderName × LBTerm → Prop}

/-- **`FundC8Open` from `FundC10Open`**: `appOther` from `hhead`, `hRV` and `deltaRec`,
`constFix` by `constFix_of10`, `appSpecial` by `appSpecial_of10`. -/
theorem FundC10Open.toFundC8Open (hE : EnvWF E) (h : FundC10Open E B lps Rule σ C L K Alt) :
    FundC8Open E B lps Rule σ C L K Alt where
  hval := h.hval
  hhc := h.hhc
  hL := h.hL
  hrule := h.hrule
  hunf := h.hunf
  hpre := h.hpre
  heta := h.heta
  hlev := h.hlev
  hglob := h.hglob
  hheadS := h.hheadS
  appSpecial := appSpecial_of10 hE h.hL h.hrule h.hunf h.hpre h.heta h.hη
    (appOtherC9_of9 h.hheadS h.hRV h.deltaRec)
  appOther := appOtherC9_of9 h.hheadS h.hRV h.deltaRec
  constFix := constFix_of10 h.hheadS
  cases := h.cases
  casesReduced := h.casesReduced
  proj := h.proj
  quotLiftProp := h.quotLiftProp
  recLet := h.recLet
  recFix := h.recFix
  altDone := h.altDone
  altLam := h.altLam
  altIntro := h.altIntro

/-- **The fundamental lemma with the cases that remain named** (`fundamentalC8` over
`FundC10Open`). Counterpart: MetaRocq's `erases_correct`; CertiRocq's fundamental theorem of
`preord_exp`. -/
theorem fundamentalC10 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (hNB : natCtorsB σ.decls = true)
    (h : FundC10Open E B lps Rule σ C L K Alt)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {tb : LBTerm} (he : Erases E B lps σ Γ Δ e tb) : FundC8S E B lps Rule σ C L K Γ Δ e tb :=
  fundamentalC8 henv hE hsub hbinj hNB (h.toFundC8Open hE) he

end

/-- **Witness**: `FundC10Open` holds without declarations and without rule instances (the fields
of `fundC8Open_witness`, `etaSatConv10_none`, and `RuleValHead9` and the δ-recursive case for the
empty rule). -/
theorem fundC10Open_witness {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (lps : List Name)
    (C : Lean.Expr → Lean.Expr → Prop) (K : Nat) :
    FundC10Open E (fun _ => none) lps (fun _ _ _ => False) emptyEvalEnv7 C [] K
      (fun _ _ _ _ _ => True) :=
  have h := fundC8Open_witness E lps C K
  { hval := h.hval, hhc := h.hhc, hL := h.hL, hrule := h.hrule, hunf := h.hunf, hpre := h.hpre,
    heta := h.heta, hlev := h.hlev, hglob := h.hglob, hheadS := h.hheadS,
    hη := etaSatConv10_none E lps, hRV := ruleValHead9_empty, deltaRec := appDeltaRecExC9_empty,
    cases := h.cases, casesReduced := h.casesReduced, proj := h.proj,
    quotLiftProp := h.quotLiftProp, recLet := h.recLet, recFix := h.recFix,
    altDone := fun _ _ => trivial, altLam := fun _ _ _ _ => trivial,
    altIntro := fun _ _ _ _ => trivial }

end EraseProof.Partial
