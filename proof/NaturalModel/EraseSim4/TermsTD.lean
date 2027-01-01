import NaturalModel.EraseSim4.TermsTS
import NaturalModel.EraseSim4.LiftRec
import NaturalModel.EraseSim4.TermsTSX
import NaturalModel.EraseSim4.EtaCtorM
import NaturalModel.EraseSim4.EtaRec

/-!
# The typed term lemma over contexts with `let`-bound locals

`ErasesTD`: `ErasesT` with the erasure rules for `let` (among them bound values whose erasure is a
λ, `□` or a variable) and contexts that may contain `let`-bound locals. `erases_orelTD`: the typed term lemma
over `SDT` (TypedLet), from the hypotheses `ErasesSim4HypD` (those of `ErasesSim4Hyp` with the
realizer obligation and the shape of reduced majors over `SDT`, and the commutation of the
constructor encoding with lifting).
The cases are those of `erases_orelT`, through lemmas such as `ortSM_proj` (TermsTS) at `SDT`, and
`ortD_letE`.
-/

namespace NaturalModel.EraseSim4

open Erasure (casesInfo? findConst ctorAlts altFields minorArity indexFields)
open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real NaturalModel.Asm
open Metalean (Defeq TypeEq IsType)

variable {ζ : Metalean.Sigs}

theorem ortD_box {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv} {Ep : ErParams ζ}
    (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {ℓ n : Nat}
    {Δ : MLCtx ζ ℓ n} {Γs : List TyC} {t : Metalean.Expr ζ ℓ n} (hc : Ep.Closed)
    (hrz : RzD fl lenv T Ep Δ Γs .er (erG Ep t)) : ORTD fl lenv T Ep Δ Γs .er .box t := by
  refine ⟨rfl, erG_closed hc t, fun k σl σr hσ i hi w hw => ?_⟩
  have hcw := LBEval.closed hcl hfl hw.toEval (inst_closed hσ.2.2.2.1 hσ.2.2.1 (erG_closed hc t))
  refine ⟨.box, by rw [substl_closed _ _ rfl]; exact .atom rfl, ?_⟩
  rw [vrt_eq]
  exact .er hcw hw.toEval.idem (hrz k σl σr hσ w i hw)

theorem mkApps_append₄ : ∀ (t : LBTerm) (l l' : List LBTerm), mkApps t (l ++ l') = mkApps (mkApps t l) l'
  | _, [], _ => rfl
  | t, a :: l, l' => mkApps_append₄ (.app t a) l l'

/-! ## Typed erasure derivations with `let` -/

/-- **Typed erasure derivations**: a fragment of the erasure relation, with skeletons. `Kty c us` is the skeleton
of the constant `c`; `RecOK c As I ps B` lists the admissible skeletons of a recursor spine of `c`
(minors `As`, major `ind I ps`, motive `B`). The contexts may contain `let`-bound locals (`letE`), with the skeletons `Γs`. -/
inductive ErasesTD (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv)
    (Kty : Name → List Level → TyC)
    (RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop)
    (ProjOK : Name → Nat → List TyC → TyC → Prop) (CtorOK : Name → List TyC → List TyC → Prop)
    (CasesOK : Name → List TyC → TyC → List (List TyC) → Prop) (RedOK : Name → Expr → TyC → Prop)
    (LetOK : Expr → LBTerm → Prop) (EtaOK : Name → Prop) (CstOK : Name → Prop) :
    {n : Nat} → Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n → List TyC → Expr → LBTerm →
      TyC → Prop
  | bvar {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {i : Nat} {A : TyC} : Γs[i]? = some A → ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.bvar i) (.bvar i) A
  | lam {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {x : Name} {A : Expr} {A' : Metalean.Expr ζ lps.length n} {b : Expr} {b' : LBTerm}
      {bi : BinderInfo} {D C : TyC} :
      TrM E B lps Γ Δ A A' → E[Γ] ⊢ A' typ →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK (Γ.snoc A') (Δ.pushLam none) (D :: Γs) b b' C →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.lam x A b bi) (.lambda (Erasure.binderNameOf x) b') (.pi D C)
  /-- The erasure rule for `let` with a bound value whose erasure is a λ, `□` or a variable (the
  forms of `LValL` without constructors); the local at the skeleton `D` of the bound value. -/
  | letE {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {x : Name} {Ty v b : Expr} {nd : Bool} {v₀ : Metalean.Expr ζ lps.length n} {v' b' : LBTerm}
      {D C : TyC} :
      TrM E B lps Γ Δ v v₀ → (∃ T, E[Γ] ⊢ v₀ : T) →
      ((∃ na bb, v' = .lambda na bb) ∨ v' = .box ∨ ∃ i, v' = .bvar i) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs v v' D →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ ((none, .vlet v₀) :: Δ) (D :: Γs) b b' C →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.letE x Ty v b nd)
        (.letIn (Erasure.binderNameOf x) v' b') C
  /-- The erasure rule for `let` with a bound value admitted by `LetOK` (it may compute); the left
  termination of its instances is the field `letTerm` of `ErasesSim4HypD`. -/
  | letEC {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {x : Name} {Ty v b : Expr} {nd : Bool} {v₀ : Metalean.Expr ζ lps.length n} {v' b' : LBTerm}
      {D C : TyC} :
      TrM E B lps Γ Δ v v₀ → (∃ T, E[Γ] ⊢ v₀ : T) → LetOK v v' →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs v v' D →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ ((none, .vlet v₀) :: Δ) (D :: Γs) b b' C →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.letE x Ty v b nd)
        (.letIn (Erasure.binderNameOf x) v' b') C
  | app {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {f a : Expr} {f' a' : LBTerm} {D C : TyC} :
      ¬ SpecialSpine σ f → ¬ SpecialHead B f → ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs f f' (.pi D C) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs a a' D →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.app f a) (.app f' a') C
  /-- A constant, admitted by `CstOK` (the constants for which the environment relation `cst`
  is assumed). -/
  | const {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} :
      σ.isAtom c = false → specialArity σ c = none →
      (∀ rv, findDecl σ.decls c ≠ some (.recInfo rv)) →
      (∃ (kind : Metalean.ConstKind) (nl : Nat) (η : Metalean.Head ζ (.const kind nl)),
        B c = some (.const η)) → CstOK c →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.const c us) (.const (toKername c)) (Kty c us)
  /-- The erasure rule for a recursive constant: a structurally recursive constant erased as the fixpoint of its compiled
  pre-definition, at the constant's skeleton. -/
  | constFix {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {ci : ConstantInfo} {pre : Expr} {x : FVarId} {b : LBTerm}
      {t₀ : Metalean.Expr ζ lps.length 0} :
      findDecl σ.decls c = some ci → ci.isDefinition = true → σ.casesOn? c = none →
      σ.isAtom c = false → σ.axiomatized ci = false → σ.recPre? ci = some pre →
      ConstAt c (ci.levelParams.map .param) pre →
      (∃ p : Metalean.Expr ζ ci.levelParams.length 0, TrM E B ci.levelParams .nil List.nil pre p) →
      TrM E B lps .nil List.nil (.const c us) t₀ →
      Erases E B lps σ .nil ((some x, MLDecl.vfix t₀) :: List.nil) (Erasure.Pure.instLevels ci.levelParams us pre) b →
      closedn 1 (toBvar x 0 b) = true → (∀ y, hasFVar y (toBvar x 0 b) = false) →
      (∃ (kind : Metalean.ConstKind) (nl : Nat) (η : Metalean.Head ζ (.const kind nl)),
        B c = some (.const η)) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.const c us)
        (.fix (⟨Erasure.fixDefName c, toBvar x 0 b, 0⟩ :: List.nil) 0) (Kty c us)
  | mdata {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {e : Expr} {e' : LBTerm} {d : MData} {A : TyC} :
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs e e' A → ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.mdata d e) e' A
  | box {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {e : Expr} : ErasableS E B lps Γ Δ e → ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs e .box .er
  /-- The erasure rule for a constructor spine: a saturated constructor spine without extra arguments, the parameters
  erased to `□`, the fields at the skeletons `fts` of the constructor. -/
  | ctor {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {as : List Expr} {as' : List LBTerm} {cv : ConstructorVal}
      {iid : InductiveId} {ps fts : List TyC} :
      findDecl σ.decls c = some (.ctorInfo cv) → ¬ PropInductive E B cv.induct →
      IndIdOf σ cv.induct = some iid → as.length = cv.numParams + cv.numFields →
      as.length = as'.length → (∀ i, i < cv.numParams → as'[i]? = some .box) →
      (∀ (i : Nat) a a', i < cv.numParams → as[i]? = some a → as'[i]? = some a' →
        Erases E B lps σ Γ Δ a a') →
      CtorOK c ps fts → fts.length = cv.numFields →
      (∀ (i : Nat) a a' (A : TyC), cv.numParams ≤ i → as[i]? = some a → as'[i]? = some a' →
        fts[i - cv.numParams]? = some A → ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs a a' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (mkAppN (.const c us) as.toArray)
        (mkApps (.construct iid cv.cidx List.nil) as') (.ind iid ps)
  /-- The erasure rule for η on a constructor admitted by `EtaOK`: an unsaturated constructor spine with all
  parameters (erased to `□`) erases as λs around the constructor applied to the lifted erasures of
  the arguments and the bound variables, at the skeleton of the remaining fields. -/
  | etaCtor {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {as : List Expr} {e' : Expr} {cv : ConstructorVal}
      {iid : InductiveId} {ps fts : List TyC} {as' : List LBTerm} :
      EtaOK c → σ.etaSpine? c us as = some e' →
      Erases E B lps σ Γ Δ e' (lams (cv.numParams + cv.numFields - as.length)
        (mkApps (.construct iid cv.cidx List.nil)
          (as'.map (lbLift (cv.numParams + cv.numFields - as.length) 0) ++
            boundVarsR (cv.numParams + cv.numFields - as.length)))) →
      findDecl σ.decls c = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid →
      as.length < cv.numParams + cv.numFields → cv.numParams ≤ as.length → as.length = as'.length →
      (∀ i, i < cv.numParams → as'[i]? = some .box) →
      CtorOK c ps fts → fts.length = cv.numFields →
      (∀ (i : Nat) a a' (A : TyC), cv.numParams ≤ i → as[i]? = some a → as'[i]? = some a' →
        fts[i - cv.numParams]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs a a' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) as.toArray)
        (lams (cv.numParams + cv.numFields - as.length)
          (mkApps (.construct iid cv.cidx List.nil)
            (as'.map (lbLift (cv.numParams + cv.numFields - as.length) 0) ++
              boundVarsR (cv.numParams + cv.numFields - as.length))))
        (piN (fts.drop (as.length - cv.numParams)) (.ind iid ps))
  /-- The erasure rule for η on a constructor admitted by `EtaOK` with fewer arguments than parameters: the
  arguments are erased away, the η-expansion is closed, at the skeleton of the missing parameters
  (`er`) and the fields. -/
  | etaCtorP {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {as : List Expr} {e' : Expr} {cv : ConstructorVal}
      {iid : InductiveId} {ps fts : List TyC} :
      EtaOK c → σ.etaSpine? c us as = some e' →
      Erases E B lps σ Γ Δ e' (lams (cv.numParams - as.length + cv.numFields)
        (mkApps (.construct iid cv.cidx List.nil)
          (List.replicate cv.numParams .box ++ boundVarsR cv.numFields))) →
      findDecl σ.decls c = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid →
      as.length < cv.numParams → CtorOK c ps fts → fts.length = cv.numFields →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) as.toArray)
        (lams (cv.numParams - as.length + cv.numFields)
          (mkApps (.construct iid cv.cidx List.nil)
            (List.replicate cv.numParams .box ++ boundVarsR cv.numFields)))
        (piN (List.replicate (cv.numParams - as.length) .er ++ fts) (.ind iid ps))
  /-- The erasure rule for η on `Quot.mk` with missing arguments: the η-expansion erases to the identity under
  the missing binders, at any carrier skeleton `A`. -/
  | etaQuotMk {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {as : List Expr} {e' : Expr} {qv : QuotVal} {A : TyC} :
      EtaOK c → σ.etaSpine? c us as = some e' →
      Erases E B lps σ Γ Δ e' (lams (3 - as.length) (.bvar 0)) →
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → as.length < 3 →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) as.toArray) (lams (3 - as.length) (.bvar 0))
        (piN (List.replicate (2 - as.length) .er ++ (A :: List.nil)) A)
  /-- The erasure rule for η on `Quot.lift` with the function missing: `λ … f h q. f q`. -/
  | etaQuotLift3 {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {Γs : List TyC} {c : Name} {us : List Level} {as : List Expr} {e' : Expr} {qv : QuotVal}
      {A Bq : TyC} :
      EtaOK c → σ.etaSpine? c us as = some e' →
      Erases E B lps σ Γ Δ e' (lams (6 - as.length) (.app (.bvar 2) (.bvar 0))) →
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift → as.length ≤ 3 →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) as.toArray) (lams (6 - as.length) (.app (.bvar 2) (.bvar 0)))
        (piN (List.replicate (3 - as.length) .er ++ (.pi A Bq :: .er :: A :: List.nil)) Bq)
  /-- The erasure rule for η on `Quot.lift` with the function given (4 or 5 arguments): `λ … q. f q`. -/
  | etaQuotLiftF {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {Γs : List TyC} {c : Name} {us : List Level} {as : List Expr} {e' : Expr} {qv : QuotVal}
      {A Bq : TyC} {f : Expr} {f' : LBTerm} :
      EtaOK c → σ.etaSpine? c us as = some e' →
      Erases E B lps σ Γ Δ e' (lams (6 - as.length) (.app (lbLift (6 - as.length) 0 f') (.bvar 0))) →
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift → 4 ≤ as.length → as.length < 6 →
      as[3]? = some f →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs f f' (.pi A Bq) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) as.toArray)
        (lams (6 - as.length) (.app (lbLift (6 - as.length) 0 f') (.bvar 0)))
        (piN ((TyC.er :: A :: List.nil).drop (as.length - 4)) Bq)
  /-- The erasure rule for `casesOn`, without extra arguments: the major at `ind iid ps`, each alternative at
  `piN fts Bm` with the erasure of the λ-telescope over its branch. -/
  | cases {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {iv : InductiveVal} {iid : InductiveId} {pre alts : List Expr}
      {maj : Expr} {maj' : LBTerm} {brs : List (List BinderName × LBTerm)} {ps : List TyC} {Bm : TyC}
      {ftss : List (List TyC)} :
      σ.casesOn? c = some iv → ¬ CasesReduced iv us → Subsingleton E B iv.name →
      IndIdOf σ iv.name = some iid → pre.length = casesMajor iv → alts.length = iv.ctors.length →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs maj maj' (.ind iid ps) →
      brs.length = alts.length → (∀ (i : Nat) cn, iv.ctors[i]? = some cn → (ctorFields σ cn).isSome) →
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → ErasesAlt E B lps σ Γ Δ k alt br) →
      CasesOK c ps Bm ftss →
      (∀ (i : Nat) br fts, brs[i]? = some br → ftss[i]? = some fts → br.1.length = fts.length) →
      (∀ (i : Nat) alt br fts, alts[i]? = some alt → brs[i]? = some br → ftss[i]? = some fts →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs alt (lamsN br.1 br.2) (piN fts Bm)) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (pre ++ [maj] ++ alts ++ List.nil).toArray)
        (mkApps (.case (iid, iv.numParams) maj' brs) List.nil) Bm
  /-- The erasure rule for `casesOn`, without extra arguments, with alternatives that the erasure
  of an alternative may have
  η-introduced: at the indices flagged `true` in `etas` the branch is `mkApps (↑a') #⃗` for a typed
  erasure `a'` of the alternative (e.g. an alternative that is a variable); at the others the
  alternative erases to `lamsN br.1 br.2` as in `cases`. Admitted by `EtaOK c` (the realizability
  overlay must then be total, field `etaRz`). -/
  | casesI {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {iv : InductiveVal} {iid : InductiveId} {pre alts : List Expr}
      {maj : Expr} {maj' : LBTerm} {brs : List (List BinderName × LBTerm)} {ps : List TyC} {Bm : TyC}
      {ftss : List (List TyC)} {etas : List Bool} {alts' : List LBTerm} :
      EtaOK c → σ.casesOn? c = some iv → ¬ CasesReduced iv us → Subsingleton E B iv.name →
      IndIdOf σ iv.name = some iid → pre.length = casesMajor iv → alts.length = iv.ctors.length →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs maj maj' (.ind iid ps) →
      brs.length = alts.length → (∀ (i : Nat) cn, iv.ctors[i]? = some cn → (ctorFields σ cn).isSome) →
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → ErasesAlt E B lps σ Γ Δ k alt br) →
      CasesOK c ps Bm ftss →
      (∀ (i : Nat) br fts, brs[i]? = some br → ftss[i]? = some fts → br.1.length = fts.length) →
      etas.length = alts.length → alts'.length = alts.length →
      (∀ (i : Nat) alt br fts, alts[i]? = some alt → brs[i]? = some br → ftss[i]? = some fts →
        etas[i]? = some false →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs alt (lamsN br.1 br.2) (piN fts Bm)) →
      (∀ (i : Nat) br a', brs[i]? = some br → etas[i]? = some true → alts'[i]? = some a' →
        br.2 = mkApps (lbLift br.1.length 0 a') (boundVarsR br.1.length)) →
      (∀ (i : Nat) alt a' fts, alts[i]? = some alt → alts'[i]? = some a' → ftss[i]? = some fts →
        etas[i]? = some true →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs alt a' (piN fts Bm)) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (pre ++ [maj] ++ alts ++ List.nil).toArray)
        (mkApps (.case (iid, iv.numParams) maj' brs) List.nil) Bm
  /-- The erasure rule for a reduced `casesOn`, without extra arguments: the alternative at `piN (er…) Bm`, the major
  admitted by `RedOK`. -/
  | casesReduced {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {Γs : List TyC} {c : Name} {us : List Level} {iv : InductiveVal} {cn : Name}
      {cv : ConstructorVal} {pre : List Expr} {maj alt : Expr} {alt' : LBTerm} {Bm : TyC} :
      σ.casesOn? c = some iv → FieldsErasable E B iv.name → iv.ctors = [cn] →
      findDecl σ.decls cn = some (.ctorInfo cv) →
      (indexFields cv.numParams cv.type).all (·.isNone) = true → pre.length = casesMajor iv →
      RedOK c maj Bm →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs alt alt'
        (piN (List.replicate cv.numFields .er) Bm) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ List.nil).toArray)
        (mkApps alt' (List.replicate cv.numFields .box ++ List.nil)) Bm
  /-- The erasure rule for `casesOn`, with extra arguments at the domains `Es` of the motive skeleton
  `Bm = piN Es Bres`. -/
  | casesX {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {iv : InductiveVal} {iid : InductiveId} {pre alts : List Expr}
      {maj : Expr} {maj' : LBTerm} {brs : List (List BinderName × LBTerm)} {ps : List TyC} {Bm : TyC}
      {ftss : List (List TyC)} {extra : List Expr} {extra' : List LBTerm} {Es : List TyC} {Bres : TyC} :
      σ.casesOn? c = some iv → ¬ CasesReduced iv us → Subsingleton E B iv.name →
      IndIdOf σ iv.name = some iid → pre.length = casesMajor iv → alts.length = iv.ctors.length →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs maj maj' (.ind iid ps) →
      brs.length = alts.length → (∀ (i : Nat) cn, iv.ctors[i]? = some cn → (ctorFields σ cn).isSome) →
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → ErasesAlt E B lps σ Γ Δ k alt br) →
      CasesOK c ps Bm ftss →
      (∀ (i : Nat) br fts, brs[i]? = some br → ftss[i]? = some fts → br.1.length = fts.length) →
      (∀ (i : Nat) alt br fts, alts[i]? = some alt → brs[i]? = some br → ftss[i]? = some fts →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs alt (lamsN br.1 br.2) (piN fts Bm)) →
      Bm = piN Es Bres → extra.length = extra'.length → Es.length = extra.length →
      (∀ (i : Nat) x x' (A : TyC), extra[i]? = some x → extra'[i]? = some x' → Es[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (pre ++ [maj] ++ alts ++ extra).toArray)
        (mkApps (.case (iid, iv.numParams) maj' brs) extra') Bres
  /-- The erasure rule for a reduced `casesOn`, with extra arguments at the domains `Es` of `Bm = piN Es Bres`. -/
  | casesReducedX {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {Γs : List TyC} {c : Name} {us : List Level} {iv : InductiveVal} {cn : Name}
      {cv : ConstructorVal} {pre : List Expr} {maj alt : Expr} {alt' : LBTerm} {Bm : TyC}
      {extra : List Expr} {extra' : List LBTerm} {Es : List TyC} {Bres : TyC} :
      σ.casesOn? c = some iv → FieldsErasable E B iv.name → iv.ctors = [cn] →
      findDecl σ.decls cn = some (.ctorInfo cv) →
      (indexFields cv.numParams cv.type).all (·.isNone) = true → pre.length = casesMajor iv →
      RedOK c maj Bm →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs alt alt'
        (piN (List.replicate cv.numFields .er) Bm) →
      Bm = piN Es Bres → extra.length = extra'.length → Es.length = extra.length →
      (∀ (i : Nat) x x' (A : TyC), extra[i]? = some x → extra'[i]? = some x' → Es[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ extra).toArray)
        (mkApps alt' (List.replicate cv.numFields .box ++ extra')) Bres
  /-- The erasure rule for `Quot.mk`, without extra arguments: a quotient at the skeleton of its carrier. -/
  | quotMk {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {qv : QuotVal} {us : List Level} {α r a : Expr} {a' : LBTerm} {A : TyC} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs a a' A →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) ((α :: r :: a :: List.nil) ++ List.nil).toArray) (mkApps a' List.nil) A
  /-- The erasure rule for `Quot.lift`, without extra arguments. -/
  | quotLift {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {qv : QuotVal} {us : List Level} {α r β f hh q : Expr} {f' q' : LBTerm} {A Bq : TyC} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs f f' (.pi A Bq) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs q q' A →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) ((α :: r :: β :: f :: hh :: q :: List.nil) ++ List.nil).toArray)
        (mkApps f' (q' :: List.nil)) Bq
  /-- The erasure rule for `Quot.mk`, with extra arguments (a quotient of a function type `piN Es Bres`). -/
  | quotMkX {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {qv : QuotVal} {us : List Level} {α r a : Expr} {a' : LBTerm}
      {extra : List Expr} {extra' : List LBTerm} {Es : List TyC} {Bres : TyC} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs a a' (piN Es Bres) →
      extra.length = extra'.length → Es.length = extra.length →
      (∀ (i : Nat) x x' (A : TyC), extra[i]? = some x → extra'[i]? = some x' → Es[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) ((α :: r :: a :: List.nil) ++ extra).toArray) (mkApps a' extra') Bres
  /-- The erasure rule for `Quot.lift`, with extra arguments (a lifted function with a function result). -/
  | quotLiftX {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {qv : QuotVal} {us : List Level} {α r β f hh q : Expr} {f' q' : LBTerm} {A : TyC}
      {extra : List Expr} {extra' : List LBTerm} {Es : List TyC} {Bres : TyC} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs f f' (.pi A (piN Es Bres)) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs q q' A →
      extra.length = extra'.length → Es.length = extra.length →
      (∀ (i : Nat) x x' (A : TyC), extra[i]? = some x → extra'[i]? = some x' → Es[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) ((α :: r :: β :: f :: hh :: q :: List.nil) ++ extra).toArray)
        (mkApps f' (q' :: extra')) Bres
  | litZero {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {iid : InductiveId} : IndIdOf σ ``Nat = some iid →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.lit (.natVal 0)) (.construct iid 0 List.nil)
        (.ind iid List.nil)
  | litSucc {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {iid : InductiveId} {k : Nat} {t : LBTerm} : IndIdOf σ ``Nat = some iid →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.lit (.natVal k)) t (.ind iid List.nil) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.lit (.natVal (k + 1)))
        (.app (.construct iid 1 List.nil) t) (.ind iid List.nil)
  /-- The erasure rule for a projection, at the skeleton `A` of the projected field of a structure at `ind iid ps`. -/
  | proj {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {S : Name} {i : Nat} {e : Expr} {e' : LBTerm} {iid : InductiveId} {iv : InductiveVal}
      {ps : List TyC} {A : TyC} :
      Subsingleton E B S → IndIdOf σ S = some iid → findDecl σ.decls S = some (.inductInfo iv) →
      (PropInductive E B S ∨ ∃ n u, Erasure.arityShape iv.type = some (n, u) ∧ u.isNeverZero = true) →
      ProjOK S i ps A → ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs e e' (.ind iid ps) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs (.proj S i e) (.proj ⟨iid, iv.numParams, i⟩ e') A
  /-- The erasure rule for a recursor as a fixpoint, without indices and extra arguments: the closed minor values `ws`
  substituted into the fixpoint. -/
  | recFix {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {rv : RecursorVal} {minors : List Erasure.RecMinor} {F : LBTerm}
      {ps ms mins : List Expr} {maj : Expr} {ws : List LBTerm} {maj' : LBTerm}
      {As : List TyC} {I : InductiveId} {pks : List TyC} {Bm : TyC} :
      findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      rv.numIndices = 0 → mins.length = ws.length →
      (∀ w ∈ ws, closedn 0 w = true ∧ (∀ x, hasFVar x w = false) ∧ LBFixed w) →
      As.length = ws.length → RecOK c As I pks Bm →
      (∀ (i : Nat) x x' (A : TyC), mins[i]? = some x → ws[i]? = some x' → As[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs maj maj' (.ind I pks) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).toArray)
        (mkApps (substl ws.reverse F) (List.nil ++ [maj'] ++ List.nil)) Bm
  /-- The erasure rule for a recursor as a fixpoint, without indices, with extra arguments at the domains `Es` of the motive
  skeleton `piN Es Bres`. -/
  | recFixX {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {rv : RecursorVal} {minors : List Erasure.RecMinor} {F : LBTerm}
      {ps ms mins extra : List Expr} {maj : Expr} {ws extra' : List LBTerm} {maj' : LBTerm}
      {As : List TyC} {I : InductiveId} {pks : List TyC} {Es : List TyC} {Bres : TyC} :
      findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      rv.numIndices = 0 → mins.length = ws.length →
      (∀ w ∈ ws, closedn 0 w = true ∧ (∀ x, hasFVar x w = false) ∧ LBFixed w) →
      As.length = ws.length → RecOK c As I pks (piN Es Bres) →
      (∀ (i : Nat) x x' (A : TyC), mins[i]? = some x → ws[i]? = some x' → As[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs maj maj' (.ind I pks) →
      extra.length = extra'.length → Es.length = extra.length →
      (∀ (i : Nat) x x' (A : TyC), extra[i]? = some x → extra'[i]? = some x' → Es[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ extra).toArray)
        (mkApps (substl ws.reverse F) (List.nil ++ [maj'] ++ extra')) Bres
  /-- The erasure rule for a recursor spine as `let`s, without indices and extra arguments, with the minors at the skeletons
  `As`, the major at `ind I pks`, the spine at the motive skeleton `Bm`. -/
  | recLet {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {rv : RecursorVal} {minors : List Erasure.RecMinor} {F : LBTerm}
      {ps ms mins : List Expr} {maj : Expr} {mins' : List LBTerm} {maj' : LBTerm}
      {As : List TyC} {I : InductiveId} {pks : List TyC} {Bm : TyC} :
      findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      rv.numIndices = 0 → mins.length = mins'.length → As.length = mins'.length →
      RecOK c As I pks Bm →
      (∀ (i : Nat) x x' (A : TyC), mins[i]? = some x → mins'[i]? = some x' → As[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs maj maj' (.ind I pks) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).toArray)
        (mkApps (recLets 0 (mins'.zip minors)
          (mkApps F ((List.nil ++ [maj']).map (lbLift rv.numMinors 0)))) List.nil) Bm
  /-- The erasure rule for a recursor spine as `let`s, without indices, with extra arguments at the domains `Es` of the motive
  skeleton `piN Es Bres`. -/
  | recLetX {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {rv : RecursorVal} {minors : List Erasure.RecMinor} {F : LBTerm}
      {ps ms mins extra : List Expr} {maj : Expr} {mins' extra' : List LBTerm} {maj' : LBTerm}
      {As : List TyC} {I : InductiveId} {pks : List TyC} {Es : List TyC} {Bres : TyC} :
      findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      rv.numIndices = 0 → mins.length = mins'.length → As.length = mins'.length →
      RecOK c As I pks (piN Es Bres) →
      (∀ (i : Nat) x x' (A : TyC), mins[i]? = some x → mins'[i]? = some x' → As[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs maj maj' (.ind I pks) →
      extra.length = extra'.length → Es.length = extra.length →
      (∀ (i : Nat) x x' (A : TyC), extra[i]? = some x → extra'[i]? = some x' → Es[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ extra).toArray)
        (mkApps (recLets 0 (mins'.zip minors)
          (mkApps F ((List.nil ++ [maj']).map (lbLift rv.numMinors 0)))) extra') Bres
  /-- The erasure rule for η on a recursor admitted by `EtaOK` with all arguments but the major (one sort,
  no indices, identity orders): one λ around the minors' `let`s and the fixpoint applied to the
  bound major, at the skeleton `.pi (.ind I pks) Bm`. -/
  | etaRec {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {rv : RecursorVal} {minors : List Erasure.RecMinor} {F : LBTerm}
      {ps ms mins : List Expr} {e' : Expr} {mins' : List LBTerm}
      {As : List TyC} {I : InductiveId} {pks : List TyC} {Bm : TyC} :
      EtaOK c → σ.etaSpine? c us (ps ++ ms ++ mins) = some e' →
      Erases E B lps σ Γ Δ e'
        (lams 1 (recLets 0 ((mins'.map (lbLift 1 0)).zip minors) (.app F (.bvar mins'.length)))) →
      findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      rv.numIndices = 0 → mins.length = mins'.length → As.length = mins'.length → 0 < mins'.length →
      RecOK c As I pks Bm →
      (∀ (i : Nat) x x' (A : TyC), mins[i]? = some x → mins'[i]? = some x' → As[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (ps ++ ms ++ mins).toArray)
        (lams 1 (recLets 0 ((mins'.map (lbLift 1 0)).zip minors) (.app F (.bvar mins'.length))))
        (.pi (.ind I pks) Bm)
  /-- The erasure rule for η on a recursor admitted by `EtaOK` with trailing minors and the major missing
  (one sort, no indices, identity orders, at least one minor): `r + 1` λs around the minors'
  `let`s, the missing minors bound to `#r … #1`, and the fixpoint applied to the bound major, at
  the skeleton `piN (As.drop mins'.length) (.pi (.ind I pks) Bm)`. -/
  | etaRecN {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {rv : RecursorVal} {minors : List Erasure.RecMinor} {F : LBTerm}
      {ps ms mins : List Expr} {e' : Expr} {mins' : List LBTerm}
      {As : List TyC} {I : InductiveId} {pks : List TyC} {Bm : TyC} :
      EtaOK c → σ.etaSpine? c us (ps ++ ms ++ mins) = some e' →
      Erases E B lps σ Γ Δ e'
        (lams ((minors.drop mins'.length).length + 1)
          (recLets 0 ((mins'.map (lbLift ((minors.drop mins'.length).length + 1) 0)).zip minors ++
            (bvarsD (minors.drop mins'.length).length).zip (minors.drop mins'.length))
            (.app F (.bvar As.length)))) →
      findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → rv.numIndices = 0 →
      mins.length = mins'.length → mins'.length ≤ rv.numMinors → 0 < rv.numMinors →
      As.length = rv.numMinors → RecOK c As I pks Bm →
      (∀ (i : Nat) x x' (A : TyC), mins[i]? = some x → mins'[i]? = some x' → As[i]? = some A →
        ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs x x' A) →
      ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (ps ++ ms ++ mins).toArray)
        (lams ((minors.drop mins'.length).length + 1)
          (recLets 0 ((mins'.map (lbLift ((minors.drop mins'.length).length + 1) 0)).zip minors ++
            (bvarsD (minors.drop mins'.length).length).zip (minors.drop mins'.length))
            (.app F (.bvar As.length))))
        (piN (As.drop mins'.length) (.pi (.ind I pks) Bm))

/-- A typed erasure derivation (with `let`) is an erasure derivation. -/
theorem ErasesTD.erases {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
    {Kty : Name → List Level → TyC} {RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop}
    {ProjOK : Name → Nat → List TyC → TyC → Prop} {CtorOK : Name → List TyC → List TyC → Prop}
    {CasesOK : Name → List TyC → TyC → List (List TyC) → Prop} {RedOK : Name → Expr → TyC → Prop}
    {LetOK : Expr → LBTerm → Prop} {EtaOK : Name → Prop} {CstOK : Name → Prop}
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
    {e : Expr} {tb : LBTerm} {A : TyC} (h : ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs e tb A) :
    Erases E B lps σ Γ Δ e tb := by
  induction h with
  | bvar _ => exact .bvar
  | lam hA hty _ ih => exact .lam hA hty ih
  | letE hv hty _ _ _ ihv ihb => exact .letE hv hty ihv ihb
  | letEC hv hty _ _ _ ihv ihb => exact .letE hv hty ihv ihb
  | app hns _ _ _ ihf iha => exact .app hns ihf iha
  | const h₁ h₂ h₃ _ _ => exact .const h₁ h₂ h₃
  | constFix h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ _ => exact .constFix1 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  | mdata _ ih => exact .mdata ih
  | box h => exact .box h
  | proj h₁ h₂ h₃ h₄ _ _ ih => exact .proj h₁ h₂ h₃ h₄ ih
  | etaCtor _ hsp hE _ _ _ _ _ _ _ _ _ => exact .eta hsp hE
  | etaCtorP _ hsp hE _ _ _ _ _ => exact .eta hsp hE
  | etaRec _ hsp hE _ _ _ _ _ _ _ _ _ _ _ => exact .eta hsp hE
  | etaRecN _ hsp hE _ _ _ _ _ _ _ _ _ _ _ => exact .eta hsp hE
  | etaQuotMk _ hsp hE _ _ _ => exact .eta hsp hE
  | etaQuotLift3 _ hsp hE _ _ _ => exact .eta hsp hE
  | etaQuotLiftF _ hsp hE _ _ _ _ _ _ _ => exact .eta hsp hE
  | cases h₁ h₂ h₃ h₄ h₅ h₆ _ h₈ h₉ h₁₀ _ _ _ ihM _ =>
    exact .cases (extra := List.nil) (extra' := List.nil) h₁ h₂ h₃ h₄ h₅ h₆ ihM h₈ h₉ h₁₀ rfl
      (fun i a a' ha _ => by simp at ha)
  | casesI _ h₁ h₂ h₃ h₄ h₅ h₆ _ h₈ h₉ h₁₀ _ _ _ _ _ _ _ ihM _ _ =>
    exact .cases (extra := List.nil) (extra' := List.nil) h₁ h₂ h₃ h₄ h₅ h₆ ihM h₈ h₉ h₁₀ rfl
      (fun i a a' ha _ => by simp at ha)
  | casesReduced h₁ h₂ h₃ h₄ h₅ h₆ _ _ ih =>
    exact .casesReduced (extra := List.nil) (extra' := List.nil) h₁ h₂ h₃ h₄ h₅ h₆ ih rfl
      (fun i a a' ha _ => by simp at ha)
  | casesX h₁ h₂ h₃ h₄ h₅ h₆ _ h₈ h₉ h₁₀ _ _ _ _ hlx hEs _ ihM _ ihx =>
    exact .cases h₁ h₂ h₃ h₄ h₅ h₆ ihM h₈ h₉ h₁₀ hlx (fun i a a' ha ha' => by
      have hi := (List.getElem?_eq_some_iff.mp ha).1
      rw [← hEs] at hi
      exact ihx i a a' _ ha ha' (List.getElem?_eq_getElem hi))
  | casesReducedX h₁ h₂ h₃ h₄ h₅ h₆ _ _ _ hlx hEs _ ih ihx =>
    exact .casesReduced h₁ h₂ h₃ h₄ h₅ h₆ ih hlx (fun i a a' ha ha' => by
      have hi := (List.getElem?_eq_some_iff.mp ha).1
      rw [← hEs] at hi
      exact ihx i a a' _ ha ha' (List.getElem?_eq_getElem hi))
  | quotMk h₁ h₂ _ ih =>
    exact .quotMk (extra := List.nil) (extra' := List.nil) h₁ h₂ ih rfl (fun i x x' hx _ => by simp at hx)
  | quotLift h₁ h₂ _ _ ihf ihq =>
    exact .quotLift (extra := List.nil) (extra' := List.nil) h₁ h₂ ihf ihq rfl
      (fun i x x' hx _ => by simp at hx)
  | quotMkX h₁ h₂ _ hlx hEs _ ih ihx =>
    exact .quotMk h₁ h₂ ih hlx (fun i a a' ha ha' => by
      have hi := (List.getElem?_eq_some_iff.mp ha).1
      rw [← hEs] at hi
      exact ihx i a a' _ ha ha' (List.getElem?_eq_getElem hi))
  | quotLiftX h₁ h₂ _ _ hlx hEs _ ihf ihq ihx =>
    exact .quotLift h₁ h₂ ihf ihq hlx (fun i a a' ha ha' => by
      have hi := (List.getElem?_eq_some_iff.mp ha).1
      rw [← hEs] at hi
      exact ihx i a a' _ ha ha' (List.getElem?_eq_getElem hi))
  | litZero h => exact .litZero h
  | litSucc h _ ih => exact .litSucc h ih
  | @ctor n Γ Δ Γs c us as as' cv iid ps fts h₁ h₂ h₃ h₄ h₅ _ hp _ hfts _ ih =>
    refine .ctor h₁ h₂ h₃ (by omega) h₅ fun i a a' ha ha' => ?_
    by_cases hi : i < cv.numParams
    · exact hp i a a' hi ha ha'
    · have hi' : i - cv.numParams < fts.length := by
        have := (List.getElem?_eq_some_iff.mp ha).1; omega
      exact ih i a a' _ (by omega) ha ha' (List.getElem?_eq_getElem hi')
  | recFix h₁ h₂ h₃ h₄ h₅ h₆ h₇ hw h₈ _ _ _ ihm ihM =>
    exact .recFix (is := List.nil) (is' := List.nil) (extra := List.nil) (extra' := List.nil)
      h₁ h₂ h₃ h₄ h₅ (by simp [h₆]) h₇
      (fun i x x' hx hx' => by
        have hi := (List.getElem?_eq_some_iff.mp hx').1
        rw [← h₈] at hi
        exact ihm i x x' _ hx hx' (List.getElem?_eq_getElem hi))
      hw rfl (fun i x x' hx _ => by simp at hx) ihM rfl (fun i x x' hx _ => by simp at hx)
  | recFixX h₁ h₂ h₃ h₄ h₅ h₆ h₇ hw h₈ _ _ _ hlx hEs _ ihm ihM ihx =>
    exact .recFix (is := List.nil) (is' := List.nil)
      h₁ h₂ h₃ h₄ h₅ (by simp [h₆]) h₇
      (fun i x x' hx hx' => by
        have hi := (List.getElem?_eq_some_iff.mp hx').1
        rw [← h₈] at hi
        exact ihm i x x' _ hx hx' (List.getElem?_eq_getElem hi))
      hw rfl (fun i x x' hx _ => by simp at hx) ihM hlx
      (fun i x x' hx hx' => by
        have hi := (List.getElem?_eq_some_iff.mp hx).1
        rw [← hEs] at hi
        exact ihx i x x' _ hx hx' (List.getElem?_eq_getElem hi))
  | recLet h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ _ _ _ ihm ihM =>
    exact .recLet (is := List.nil) (is' := List.nil) (extra := List.nil) (extra' := List.nil)
      h₁ h₂ h₃ h₄ h₅ (by simp [h₆]) h₇
      (fun i x x' hx hx' => by
        have hi := (List.getElem?_eq_some_iff.mp hx').1
        rw [← h₈] at hi
        exact ihm i x x' _ hx hx' (List.getElem?_eq_getElem hi))
      rfl (fun i x x' hx _ => by simp at hx) ihM rfl (fun i x x' hx _ => by simp at hx)
  | recLetX h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ _ _ _ hlx hEs _ ihm ihM ihx =>
    exact .recLet (is := List.nil) (is' := List.nil)
      h₁ h₂ h₃ h₄ h₅ (by simp [h₆]) h₇
      (fun i x x' hx hx' => by
        have hi := (List.getElem?_eq_some_iff.mp hx').1
        rw [← h₈] at hi
        exact ihm i x x' _ hx hx' (List.getElem?_eq_getElem hi))
      rfl (fun i x x' hx _ => by simp at hx) ihM hlx
      (fun i x x' hx hx' => by
        have hi := (List.getElem?_eq_some_iff.mp hx).1
        rw [← hEs] at hi
        exact ihx i x x' _ hx hx' (List.getElem?_eq_getElem hi))

/-! ## The typed term lemma -/

section Main
variable (fl : WcbvFlags) (lenv : GlobalDeclarations) (T : TEnv) (E : Metalean.Env ζ) (B : Binds ζ)
  (lps : List Name) (σ : EvalEnv) (Kty : Name → List Level → TyC)
  (RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop)
  (ProjOK : Name → Nat → List TyC → TyC → Prop) (CtorOK : Name → List TyC → List TyC → Prop)
  (CasesOK : Name → List TyC → TyC → List (List TyC) → Prop) (RedOK : Name → Expr → TyC → Prop)
  (LetOK : Expr → LBTerm → Prop) (EtaOK : Name → Prop) (CstOK : Name → Prop)
  (Ep₀ : ErParams ζ)
  (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm)

/-- The hypotheses of the typed term lemma. -/
structure ErasesSim4HypD : Prop where
  /-- The right side realizes: the erasure of a translation of a typed node evaluates only to
  realizers of its skeleton (the fundamental theorem of the assembly model over `TEnv.ofAsm`). -/
  rz : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
    {e : Expr} {tb : LBTerm} {A : TyC}, ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs e tb A →
    ∀ (Δ' : MLCtx ζ lps.length n), LetCtx Δ' → Δ'.length = Δ.length →
    ∀ (Γ' : Metalean.Ctx ζ lps.length 0 n) t, TrM E B lps Γ' Δ' e t →
      RzD fl lenv T (recEnc Ep₀ Fr) Δ' Γs A (erG (recEnc Ep₀ Fr) t)
  /-- **`letTerm`**: the left instances of a bound value admitted by `LetOK` terminate at every
  `SDT`-related substitution (this is not implied by the relation under a λ). -/
  letTerm : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Γs : List TyC} {v : Expr} {v' : LBTerm} {D : TyC}, LetOK v v' →
    ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs v v' D →
    ∀ (Δ' : MLCtx ζ lps.length n), LetCtx Δ' → Δ'.length = Δ.length → closedn Δ'.length v' = true →
    ∀ k σl σr, SDT fl lenv T (recEnc Ep₀ Fr) Δ' Γs k σl σr → ∃ va, LBEval fl lenv (substl σl v') va
  /-- **`etaRz`**: the realizability overlay is total when η-expanded constructor spines occur
  (`crt_ctorEta`; it holds at `TEnv.total`). -/
  etaRz : ∀ c, EtaOK c → ∀ (A : TyC) (w : LBTerm), T.rz A w
  /-- The constructor encoding commutes with lifting (the encoding
  `mkApps (construct …) (□… ++ ws)` has this property; `epLift_recEnc` derives `EpLift` of
  `recEnc Ep₀ Fr` from it). -/
  ctorLift : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s c k : Nat)
    (ws : List LBTerm), lbLift 1 k (Ep₀.ctor η s c ws) = Ep₀.ctor η s c (ws.map (lbLift 1 k))
  /-- The typed environment relation at the constants that `CstOK` admits (`GoodK2` in the
  typed relation). The `const` rule of the typed derivation carries `CstOK`, so `CstOK` can be
  the set of constants that the emitted environment declares with a body. -/
  cst : ∀ (c : Name) (us : List Level) {kind : Metalean.ConstKind} {nl : Nat}
    (η : Metalean.Head ζ (.const kind nl)), B c = some (.const η) → CstOK c →
      ∀ j, CRT fl lenv T j (Kty c us) (.const (toKername c)) ((recEnc Ep₀ Fr).cst η)
  /-- **`PreDefRel`**: the compiled pre-definition of a structurally recursive constant (its
  fixpoint, left) is related at the constant's skeleton to `er` of the constant (right, the
  erasure of the kernel value through `brecOn`). Nothing among the pipeline's hypotheses gives
  it. -/
  PreDefRel : ∀ {c : Name} {us : List Level} {ci : ConstantInfo} {pre : Expr} {x : FVarId}
    {b : LBTerm} {t₀ : Metalean.Expr ζ lps.length 0}, findDecl σ.decls c = some ci →
    σ.recPre? ci = some pre →
    Erases E B lps σ .nil ((some x, MLDecl.vfix t₀) :: List.nil) (Erasure.Pure.instLevels ci.levelParams us pre) b →
    closedn 1 (toBvar x 0 b) = true →
    ∀ {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl)),
      B c = some (.const η) → ∀ j, CRT fl lenv T j (Kty c us)
        (.fix (⟨Erasure.fixDefName c, toBvar x 0 b, 0⟩ :: List.nil) 0) ((recEnc Ep₀ Fr).cst η)
  /-- The `casesOn` constants at their admissible skeletons: the facts of
  `erase_sim_casesTop` (one sort, identity field orders, all fields kept, the branch shape of
  `recFix`), the erasure of `casesOn`'s value (`hEp` for its head), and the field skeletons. -/
  cases : ∀ {c : Name} {iv : InductiveVal} {iid : InductiveId} {ps : List TyC} {Bm : TyC}
    {ftss : List (List TyC)}, σ.casesOn? c = some iv → IndIdOf σ iv.name = some iid →
    CasesOK c ps Bm ftss →
    ∃ (decls : List ConstantInfo) (ci : Lean.CasesInfo) (d : DefinitionVal) (Tn : Name)
      (I : InductiveVal) (R : RecursorVal) (η : Metalean.Head ζ (.const .def d.levelParams.length))
      (ι : Metalean.IndSig) (ηi : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (orders : List (List (List Nat))) (nm na : BinderName) (brsF : List (List BinderName × LBTerm)),
      casesInfo? decls c = some ci ∧ findConst decls c = some (.defnInfo d) ∧ B c = some (.const η) ∧
      TrM E B d.levelParams .nil List.nil d.value (E.get η).defValue ∧
      (recEnc Ep₀ Fr).cst η = erG (recEnc Ep₀ Fr) (E.get η).defValue ∧
      findConst decls Tn = some (.inductInfo I) ∧ findConst decls (mkRecName Tn) = some (.recInfo R) ∧
      c = .str Tn "casesOn" ∧ B R.name = some (.recr ηi s orders) ∧
      (∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
        (orders[t.val]?.bind (·[c'.val]?)) = some o →
        Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true) ∧
      ι.nsorts = 1 ∧ ι.nindices s = I.numIndices ∧ I.numParams = ι.nparams ∧ R.numMotives = 1 ∧
      R.numMinors = Fin.sum ι.nctors ∧ R.numParams = I.numParams ∧ R.numIndices = I.numIndices ∧
      R.all.idxOf Tn = 0 ∧ I.ctors.length = Fin.sum ι.nctors ∧
      Fr ηi s.val = caseFix nm na iid iv.numParams brsF ∧
      closedn I.ctors.length (caseFix nm na iid iv.numParams brsF) = true ∧
      (∀ alts, ctorAlts decls I.ctors = some alts → ∀ i,
        altFields alts i ≤ minorArity R.type (I.numParams + 1 + i)) ∧
      (∀ alts, ctorAlts decls I.ctors = some alts → ∀ (c' : Nat) (nsF : List BinderName)
        (bF : LBTerm), brsF[c']? = some (nsF, bF) → c' < I.ctors.length ∧ ∃ rest,
        bF = mkApps (.bvar (nsF.length + 2 + (I.ctors.length - 1 - c'))) (fieldVars nsF.length ++ rest) ∧
        (∀ t ∈ rest, BrArg nsF.length t) ∧
        minorArity R.type (I.numParams + 1 + c') = nsF.length + rest.length ∧
        altFields alts c' = nsF.length) ∧
      casesMajor iv = I.numParams + 1 + I.numIndices ∧ iv.ctors.length = I.ctors.length ∧
      brsF.length = I.ctors.length ∧
      ∀ (c' : Nat) (nsF : List BinderName) (bF : LBTerm), brsF[c']? = some (nsF, bF) →
        ∃ fts, ftss[c']? = some fts ∧ T.sig iid ps c' = some fts ∧ fts.length = nsF.length
  /-- The reduced `casesOn` constants: the facts of `cases` for one constructor, and the shape of
  the right values of the admitted majors (spines of the constructor whose fields realize the
  skeleton `.er`: a property of the assembly model's realizers of the structure). -/
  casesRed : ∀ {c : Name} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal} {maj : Expr} {Bm : TyC},
    σ.casesOn? c = some iv → iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) →
    RedOK c maj Bm →
    ∃ (decls : List ConstantInfo) (ci : Lean.CasesInfo) (d : DefinitionVal) (Tn : Name)
      (I : InductiveVal) (R : RecursorVal) (η : Metalean.Head ζ (.const .def d.levelParams.length))
      (ι : Metalean.IndSig) (ηi : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (orders : List (List (List Nat))) (nm na : BinderName) (ind : InductiveId) (pars : Nat)
      (nsF : List BinderName) (rest : List LBTerm),
      casesInfo? decls c = some ci ∧ findConst decls c = some (.defnInfo d) ∧ B c = some (.const η) ∧
      TrM E B d.levelParams .nil List.nil d.value (E.get η).defValue ∧
      (recEnc Ep₀ Fr).cst η = erG (recEnc Ep₀ Fr) (E.get η).defValue ∧
      findConst decls Tn = some (.inductInfo I) ∧ findConst decls (mkRecName Tn) = some (.recInfo R) ∧
      c = .str Tn "casesOn" ∧ B R.name = some (.recr ηi s orders) ∧
      (∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
        (orders[t.val]?.bind (·[c'.val]?)) = some o →
        Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true) ∧
      ι.nsorts = 1 ∧ ι.nindices s = I.numIndices ∧ I.numParams = ι.nparams ∧ R.numMotives = 1 ∧
      R.numMinors = Fin.sum ι.nctors ∧ R.numParams = I.numParams ∧ R.numIndices = I.numIndices ∧
      R.all.idxOf Tn = 0 ∧ I.ctors.length = Fin.sum ι.nctors ∧ I.ctors.length = 1 ∧
      Fr ηi s.val = caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil) ∧
      closedn I.ctors.length (caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil)) = true ∧
      (∀ t ∈ rest, BrArg nsF.length t) ∧
      (∀ alts, ctorAlts decls I.ctors = some alts → ∀ i,
        altFields alts i ≤ minorArity R.type (I.numParams + 1 + i)) ∧
      (∀ alts, ctorAlts decls I.ctors = some alts →
        minorArity R.type (I.numParams + 1 + 0) = nsF.length + rest.length ∧
        altFields alts 0 = nsF.length) ∧
      casesMajor iv = I.numParams + 1 + I.numIndices ∧ nsF.length = cv.numFields ∧
      ∀ {n : Nat} (Γ' : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n) (Γs : List TyC) ta,
        LetCtx Δ → TrM E B lps Γ' Δ maj ta → ∀ k σl σr, SDT fl lenv T (recEnc Ep₀ Fr) Δ Γs k σl σr →
        ∀ i w', LBEvalN fl lenv (substl σr (erG (recEnc Ep₀ Fr) ta)) w' i → ∃ pr rs : List LBTerm,
          w' = mkApps (.construct ind 0 List.nil) (pr ++ rs) ∧ pr.length = pars ∧
          rs.length = nsF.length ∧ ∀ r ∈ rs, closedn 0 r = true ∧ LBEval fl lenv r r ∧ T.rz .er r
  /-- The quotient constants are bound to Metalean's quotient heads. -/
  quot : ∀ {c : Name} {qv : QuotVal}, findDecl σ.decls c = some (.quotInfo qv) →
    ∃ η, B c = some (.quot η (quotKindOf qv.kind))
  /-- `Nat`'s constructors: the encoding of the literals, the skeletons of the fields and the λ□
  declaration. -/
  lit : ∀ (ηNat : Metalean.Head ζ (.inductive natSig)) (iid : InductiveId),
    B ``Nat = some (.ind ηNat 0) → IndIdOf σ ``Nat = some iid →
    (recEnc Ep₀ Fr).ctor ηNat 0 0 List.nil = .construct iid 0 List.nil ∧
    (∀ w, (recEnc Ep₀ Fr).ctor ηNat 0 1 (w :: List.nil) = .app (.construct iid 1 List.nil) w) ∧
    T.sig iid List.nil 0 = some List.nil ∧ T.sig iid List.nil 1 = some (.ind iid List.nil :: List.nil) ∧
    (∃ (mdecl : MutualInductiveBody) (idecl : OneInductiveBody) (c₀ : ConstructorBody),
      lookupCtor lenv iid 0 = some (mdecl, idecl, c₀) ∧ mdecl.npars = 0 ∧ c₀.nargs = 0) ∧
    (∃ (mdecl : MutualInductiveBody) (idecl : OneInductiveBody) (c₁ : ConstructorBody),
      lookupCtor lenv iid 1 = some (mdecl, idecl, c₁) ∧ mdecl.npars = 0 ∧ c₁.nargs = 1)
  /-- The constructor encoding puts `□` for the parameters and the fields in Lean order. -/
  ctorEnc : CtorEncP B σ (recEnc Ep₀ Fr)
  /-- The constructors at their admissible skeletons: the field skeletons, the λ□ declaration,
  and Metalean field orders that are permutations (every Lean field position is reached). -/
  ctor : ∀ {c : Name} {cv : ConstructorVal} {iid : InductiveId} {ps fts : List TyC},
    findDecl σ.decls c = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid → CtorOK c ps fts →
    T.sig iid ps cv.cidx = some fts ∧
    (∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (order : List Nat), B c = some (.ctor η s k order) ∧
      cv.numParams = ι.nparams ∧ cv.numFields = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields ∧
      ∀ j, j < cv.numFields → ∃ o, o < cv.numFields ∧ order[o]? = some j) ∧
    ∃ (mdecl : MutualInductiveBody) (idecl : OneInductiveBody) (cdecl : ConstructorBody),
      lookupCtor lenv iid cv.cidx = some (mdecl, idecl, cdecl) ∧ mdecl.npars = cv.numParams ∧
      cdecl.nargs = cv.numFields
  /-- The structures at their admissible projection skeletons: the field skeletons, the
  encoding's fixpoint `structFix` (`recFix_struct`), and the exclusion of
  `TrM.projProof` (`hstr`). -/
  proj : ∀ {S : Name} {i : Nat} {iid : InductiveId} {iv : InductiveVal} {ps : List TyC} {A : TyC},
    findDecl σ.decls S = some (.inductInfo iv) → IndIdOf σ S = some iid → ProjOK S i ps A →
    ∃ (nm na : BinderName) (ns : List BinderName) (fts : List TyC),
      T.sig iid ps 0 = some fts ∧ fts[i]? = some A ∧
      closedn 1 (structFix nm na iid iv.numParams ns) = true ∧
      (∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
        (c : Fin (ι.nctors s)), B S = some (.ind η s) → (∀ d, d = c) →
          (E.get η).block.IsStructure s c) ∧
      (∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
        (c : Fin (ι.nctors s)), B S = some (.ind η s) →
          Fr η s.val = structFix nm na iid iv.numParams ns ∧ (ι.ctors s c).nfields = ns.length)
  /-- Closed λ□ values that the erasure rule `recFix` substitutes evaluate only to themselves under
  the flags of the run (`LBFixed` is stated for the default flags). -/
  fixedEval : ∀ w, LBFixed w → ∀ y, LBEval fl lenv w y → y = w
  /-- The recursors at their admissible skeletons: the restrictions of
  `orelD_recLet` (one sort, no indices, identity field orders), the encoding condition
  `Fr η s = F`, and the typed fixpoint condition (`ort_caseFix` for `recFix`'s one-member
  fixpoints). -/
  recr : ∀ {c : Name} {us : List Level} {rv : RecursorVal} {minors : List Erasure.RecMinor}
    {F : LBTerm} {As : List TyC} {I : InductiveId} {pks : List TyC} {Bm : TyC},
    findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F → RecOK c As I pks Bm →
    ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (orders : List (List (List Nat))), B c = some (.recr η s orders) ∧
      (∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
        (orders[t.val]?.bind (·[c'.val]?)) = some o →
        Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true) ∧
      ι.nsorts = 1 ∧ ι.nindices s = 0 ∧ rv.numParams = ι.nparams ∧ rv.numMotives = 1 ∧
      rv.numMinors = Fin.sum ι.nctors ∧ Fr η s.val = F ∧
      ORT fl lenv T As.reverse (.pi (.ind I pks) Bm) F F

variable {fl lenv T E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Ep₀ Fr}

/-- **The typed term lemma over contexts with `let`-bound locals** (`erases_orelT` over `SDT`,
with the `let` cases): for a typed erasure derivation with skeletons `Γs` and every context `Δ'` of
the same length without free variables, the pipeline's output and the erasure of every
translation in `Δ'` are `ORTD`-related at the skeleton. -/
theorem erases_orelTD (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hc₀ : Ep₀.Closed) (H : ErasesSim4HypD fl lenv T E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Ep₀ Fr) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC} {e : Expr}
    {tb : LBTerm} {A : TyC} (h : ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs e tb A) :
    ∀ (Δ' : MLCtx ζ lps.length n), LetCtx Δ' → Δ'.length = Δ.length →
      ∀ (Γ' : Metalean.Ctx ζ lps.length 0 n) t, TrM E B lps Γ' Δ' e t →
        ORTD fl lenv T (recEnc Ep₀ Fr) Δ' Γs A tb t := by
  have hc := recEnc_closed hc₀ Fr
  induction h with
  | bvar hA =>
    intro Δ' hΔ' hlen Γ' t ht
    exact ortD_bvar hc (trM_bvar_inv ht) hA
  | lam hA hty hb ih =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨A₀, b₀, rfl, hb'⟩ := trM_lam_inv ht
    have ih' := ih (Δ'.pushLam none) hΔ'.pushLam (by simp [MLCtx.pushLam, hlen]) _ _ hb'
    have hrz := H.rz (ErasesTD.lam hA hty hb) Δ' hΔ' hlen Γ' _ ht
    exact ortD_lam (epLift_recEnc hc₀ H.ctorLift) ih' hrz
  | @letE n Γ Δ Γs x Ty v b nd v₀ v' b' D C hv hty hlv _ _ ihv ihb =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨T', v'', b'', rfl, htv, htb⟩ := trM_letE_inv ht
    have ihv' := ihv Δ' hΔ' hlen _ _ htv
    have ihb' := ihb ((none, .vlet v'') :: Δ') (hΔ'.cons _) (by simp [hlen]) _ _ htb
    refine ortD_letE hcl hfl ihv' ihb' (fun {k σl σr} hσ => ?_)
    have hl : LValL lenv v' := by
      rcases hlv with ⟨na, bb, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact .lam na bb
      · exact .box
      · exact .bvar i
    exact lvalL_term hfl (sdt_ok Δ' Γs) hl ihv'.1 hσ
  | @letEC n Γ Δ Γs x Ty v b nd v₀ v' b' D C hv hty hok hdv _ ihv ihb =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨T', v'', b'', rfl, htv, htb⟩ := trM_letE_inv ht
    have ihv' := ihv Δ' hΔ' hlen _ _ htv
    have ihb' := ihb ((none, .vlet v'') :: Δ') (hΔ'.cons _) (by simp [hlen]) _ _ htb
    exact ortD_letE hcl hfl ihv' ihb' (fun {k σl σr} hσ => H.letTerm hok hdv Δ' hΔ' hlen ihv'.1 k σl σr hσ)
  | app _ hsh _ _ ihf iha =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨tf, ta, rfl, htf, hta⟩ := trM_app_inv hsh ht
    exact ortD_app hcl hfl (ihf Δ' hΔ' hlen _ _ htf) (iha Δ' hΔ' hlen _ _ hta)
  | @const n Γ Δ Γs c us _ _ _ hη hok =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨kind₀, nl₀, η₀, hB₀⟩ := hη
    generalize he : Expr.const c us = e at ht
    cases ht with
    | @const _ _ _ _ _ kind nl η ls hB _ =>
      cases he
      have hcr := H.cst c us η hB hok
      refine ⟨rfl, TargetLift.closedn_mono _ _ _ (hc.cst η) (Nat.zero_le _),
        fun k σl σr _ => ?_⟩
      show CRT fl lenv T k (Kty c us) (substl σl (.const (toKername c))) (substl σr ((recEnc Ep₀ Fr).cst η))
      rw [substl_closed σl _ rfl, substl_closed σr _ (hc.cst η)]
      exact hcr k
    | special hB hsp _ _ _ =>
      have hfn := congrArg Expr.getAppFn he
      rw [mkAppN_const_getAppFn] at hfn
      simp only [Expr.getAppFn, Expr.const.injEq] at hfn
      obtain ⟨rfl, rfl⟩ := hfn
      rw [hB₀] at hB
      cases hB
      simp [MBinding.isSpecial] at hsp
    | _ => cases he
  | @constFix n Γ Δ Γs c us ci pre x b t₀ h₁ _ _ _ _ h₆ _ _ _ h₁₀ h₁₁ _ hη =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨kind₀, nl₀, η₀, hB₀⟩ := hη
    generalize he : Expr.const c us = e at ht
    cases ht with
    | @const _ _ _ _ _ kind nl η ls hB _ =>
      cases he
      have hcr := H.PreDefRel (us := us) h₁ h₆ h₁₀ h₁₁ η hB
      have hcf : closedn 0 (LBTerm.fix (⟨Erasure.fixDefName c, toBvar x 0 b, 0⟩ :: List.nil) 0) = true := by
        simp [closedn, closednD, h₁₁]
      refine ⟨TargetLift.closedn_mono _ _ _ hcf (Nat.zero_le _),
        TargetLift.closedn_mono _ _ _ (hc.cst η) (Nat.zero_le _),
        fun k σl σr _ => ?_⟩
      show CRT fl lenv T k (Kty c us) (substl σl _) (substl σr ((recEnc Ep₀ Fr).cst η))
      rw [substl_closed σl _ hcf, substl_closed σr _ (hc.cst η)]
      exact hcr k
    | special hB hsp _ _ _ =>
      have hfn := congrArg Expr.getAppFn he
      rw [mkAppN_const_getAppFn] at hfn
      simp only [Expr.getAppFn, Expr.const.injEq] at hfn
      obtain ⟨rfl, rfl⟩ := hfn
      rw [hB₀] at hB
      cases hB
      simp [MBinding.isSpecial] at hsp
    | _ => cases he
  | mdata _ ih =>
    intro Δ' hΔ' hlen Γ' t ht
    exact ih Δ' hΔ' hlen _ _ (trM_mdata_inv ht)
  | box hE =>
    intro Δ' hΔ' hlen Γ' t ht
    exact ortD_box hcl hfl hc (H.rz (ErasesTD.box hE) Δ' hΔ' hlen Γ' t ht)
  | @etaQuotLift3 n Γ Δ Γs c us as e' qv A Bq hok _ _ h₁ h₂ hlt =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨η, hB⟩ := H.quot h₁
    rw [h₂] at hB
    exact ortSM_quotLiftEta3 hcl hfl (H.etaRz c hok) (epLift_recEnc hc₀ H.ctorLift) hc (sdt_ok _ _)
      hB hlt A Bq ht
  | @etaQuotLiftF n Γ Δ Γs c us as e' qv A Bq f f' hok _ _ h₁ h₂ hge hlt hf _ ihf =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨η, hB⟩ := H.quot h₁
    rw [h₂] at hB
    exact ortSM_quotLiftEtaF hcl hfl (H.etaRz c hok) (epLift_recEnc hc₀ H.ctorLift) hc (sdt_ok _ _)
      hB hge hlt hf (fun Γ'' ta hta => ihf Δ' hΔ' hlen Γ'' ta hta) ht
  | @etaQuotMk n Γ Δ Γs c us as e' qv A hok _ _ h₁ h₂ hlt =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨η, hB⟩ := H.quot h₁
    rw [h₂] at hB
    exact ortSM_quotMkEta hcl hfl (H.etaRz c hok) (epLift_recEnc hc₀ H.ctorLift) hc (sdt_ok _ _)
      hB hlt A ht
  | @etaCtorP n Γ Δ Γs c us as e' cv iid ps fts hok _ _ h₁ h₃ hlt hcok hfts =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨hsig, ⟨ι, η, s, k, order, hB, hnp, hnf, hsurj⟩, mdecl, idecl, cdecl, hlk, hmnp, hmna⟩ :=
      H.ctor h₁ h₃ hcok
    exact ortSM_ctorEtaP hcl hfl (H.etaRz c hok) (epLift_recEnc hc₀ H.ctorLift) hc H.ctorEnc
      (sdt_ok _ _) h₁ h₃ hB hnp hnf hsurj hlk hmnp hmna hsig hfts hlt ht
  | @etaCtor n Γ Δ Γs c us as e' cv iid ps fts as' hok _ _ h₁ h₃ hlt hnpl hlen' hpar hcok hfts _ ih =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨hsig, ⟨ι, η, s, k, order, hB, hnp, hnf, hsurj⟩, mdecl, idecl, cdecl, hlk, hmnp, hmna⟩ :=
      H.ctor h₁ h₃ hcok
    exact ortSM_ctorEta hcl hfl (H.etaRz c hok) (epLift_recEnc hc₀ H.ctorLift) hc H.ctorEnc
      (sdt_ok _ _) h₁ h₃ hB hnp hnf hsurj hlk hmnp hmna hsig hfts hlt hnpl hlen' hpar
      (fun i a a' A hi ha ha' hA Γ'' ta hta => ih i a a' A hi ha ha' hA Δ' hΔ' hlen Γ'' ta hta) ht
  | @ctor n Γ Δ Γs c us as as' cv iid ps fts h₁ h₂ h₃ h₄ h₅ h₆ h₇ hok hfts hsub ih =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨hsig, ⟨ι, η, s, k, order, hB, hnp, hnf, hord⟩, mdecl, idecl, cdecl, hlk, hmnp, hmna⟩ :=
      H.ctor h₁ h₃ hok
    exact ortSM_ctorP hcl hfl (sdt_ok _ _) H.ctorEnc h₁ h₃ hB hnp hnf hord hlk hmnp hmna hsig hfts h₄ h₅ h₆
      (fun i a a' A hi ha ha' hA Γ'' ta hta => ih i a a' A hi ha ha' hA Δ' hΔ' hlen Γ'' ta hta)
      (H.rz (ErasesTD.ctor h₁ h₂ h₃ h₄ h₅ h₆ h₇ hok hfts hsub) Δ' hΔ' hlen Γ' t ht) ht
  | @cases n Γ Δ Γs c us iv iid pre alts maj maj' brs ps Bm ftss h₁ _ _ h₄ h₅ h₆ _ h₈ _ _ hok hbl _
      ihM ihA =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨decls, ci, d, Tn, I, R, η, ι, ηi, s, orders, nm, na, brsF, hci, hd, hBc, hval, hEp, hT, hR,
      hcT, hB, hord, hns, hni, hnp, hnm, hnmin, hRp, hRi, hj, hnc, hFr, hF, hnf, hshape, hcm, hivc,
      hbrsF, hfts⟩ := H.cases h₁ h₄ hok
    rw [List.append_nil] at ht
    show ORTD fl lenv T (recEnc Ep₀ Fr) Δ' Γs Bm (.case (iid, iv.numParams) maj' brs) _
    refine ortSM_cases (ps := ps) hcl hfl hc₀ hci hd hBc hval hEp hT hR hcT hB hord hns hni hnp hnm
      hnmin hRp hRi hj hnc hFr hF hnf hshape (sdt_ok _ _) (by rw [h₅, hcm]) (by rw [h₆, hivc])
      (fun Γ'' ta hta => ihM Δ' hΔ' hlen Γ'' ta hta) ?_ (by rw [h₈, h₆, hivc, hbrsF]) ht
    intro c' nsF bF hb
    obtain ⟨fts, hft, hsig, hftl⟩ := hfts c' nsF bF hb
    have hc' : c' < brs.length := by
      rw [h₈, h₆, hivc, ← hbrsF]; exact (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨⟨nsL, bL⟩, hbr⟩ : ∃ x, brs[c']? = some x := ⟨_, List.getElem?_eq_getElem hc'⟩
    refine ⟨nsL, bL, fts, hbr, by rw [hbl c' _ fts hbr hft, hftl], hsig, hftl, fun a ha Γ'' ta hta => ?_⟩
    exact ihA c' a (nsL, bL) fts ha hbr hft Δ' hΔ' hlen Γ'' ta hta
  | @casesI n Γ Δ Γs c us iv iid pre alts maj maj' brs ps Bm ftss etas alts' hηc h₁ _ _ h₄ h₅ h₆ _ h₈ _ _
      hok hbl hel hal _ hsh _ ihM ihA ihB =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨decls, ci, d, Tn, I, R, η, ι, ηi, s, orders, nm, na, brsF, hci, hd, hBc, hval, hEp, hT, hR,
      hcT, hB, hord, hns, hni, hnp, hnm, hnmin, hRp, hRi, hj, hnc, hFr, hF, hnf, hshape, hcm, hivc,
      hbrsF, hfts⟩ := H.cases h₁ h₄ hok
    rw [List.append_nil] at ht
    show ORTD fl lenv T (recEnc Ep₀ Fr) Δ' Γs Bm (.case (iid, iv.numParams) maj' brs) _
    refine ortSM_cases (ps := ps) hcl hfl hc₀ hci hd hBc hval hEp hT hR hcT hB hord hns hni hnp hnm
      hnmin hRp hRi hj hnc hFr hF hnf hshape (sdt_ok _ _) (by rw [h₅, hcm]) (by rw [h₆, hivc])
      (fun Γ'' ta hta => ihM Δ' hΔ' hlen Γ'' ta hta) ?_ (by rw [h₈, h₆, hivc, hbrsF]) ht
    intro c' nsF bF hb
    obtain ⟨fts, hft, hsig, hftl⟩ := hfts c' nsF bF hb
    have hc' : c' < brs.length := by
      rw [h₈, h₆, hivc, ← hbrsF]; exact (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨⟨nsL, bL⟩, hbr⟩ : ∃ x, brs[c']? = some x := ⟨_, List.getElem?_eq_getElem hc'⟩
    have hnl := hbl c' _ fts hbr hft
    refine ⟨nsL, bL, fts, hbr, by rw [hnl, hftl], hsig, hftl, fun a ha Γ'' ta hta => ?_⟩
    obtain ⟨b, hb'⟩ : ∃ b, etas[c']? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rcases b with _ | _
    · exact ihA c' a (nsL, bL) fts ha hbr hft hb' Δ' hΔ' hlen Γ'' ta hta
    · obtain ⟨a', ha'⟩ : ∃ a', alts'[c']? = some a' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hbL : bL = mkApps (lbLift nsL.length 0 a') (boundVarsR nsL.length) := hsh c' _ a' hbr hb' ha'
      rw [hbL]
      exact ots_etaL hcl hfl (H.etaRz c hηc) (sdt_ok _ _) fts nsL hnl
        (ihB c' a a' fts ha ha' hft hb' Δ' hΔ' hlen Γ'' ta hta)
  | @casesReduced n Γ Δ Γs c us iv cn cv pre maj alt alt' Bm h₁ _ h₃ h₄ _ h₆ hok _ ihA =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨decls, ci, d, Tn, I, R, η, ι, ηi, s, orders, nm, na, ind, pars, nsF, rest, hci, hd, hBc,
      hval, hEp, hT, hR, hcT, hB, hord, hns, hni, hnp, hnm, hnmin, hRp, hRi, hj, hnc, hone, hFr, hF,
      hrest, hnf, hshape, hcm, hnsF, hmajR⟩ := H.casesRed h₁ h₃ h₄ hok
    rw [List.append_nil] at ht
    rw [List.append_nil, ← hnsF]
    rw [← hnsF] at ihA
    exact ortSM_casesReduced hcl hfl hc₀ hci hd hBc hval hEp hT hR hcT hB hord hns hni hnp hnm hnmin
      hRp hRi hj hnc hone hFr hF hrest hnf hshape (sdt_ok _ _) (by rw [h₆, hcm])
      (fun ta hta k σl σr hσ i w' hw' => hmajR Γ' Δ' Γs ta hΔ' hta k σl σr hσ i w' hw')
      (fun ta hta => ihA Δ' hΔ' hlen Γ' ta hta) ht
  | @casesX n Γ Δ Γs c us iv iid pre alts maj maj' brs ps Bm ftss extra extra' Es Bres h₁ _ _ h₄ h₅ h₆ _ h₈ _ _ hok hbl _
      hBm hlx hEs _ ihM ihA ihx =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨decls, ci, d, Tn, I, R, η, ι, ηi, s, orders, nm, na, brsF, hci, hd, hBc, hval, hEp, hT, hR,
      hcT, hB, hord, hns, hni, hnp, hnm, hnmin, hRp, hRi, hj, hnc, hFr, hF, hnf, hshape, hcm, hivc,
      hbrsF, hfts⟩ := H.cases h₁ h₄ hok
    have hns' : ¬ SpecialHead B (.const c us) := by
      rintro ⟨c', us', b, hfn, hb, hs⟩
      cases hfn
      rw [hBc] at hb; cases hb; cases hs
    refine ortSM_spineX hcl hfl (sdt_ok _ _) hns' (pre := pre ++ [maj] ++ alts) (Es := Es)
      (fun t0 ht0 => ?_) hlx hEs
      (fun i a a' A ha ha' hA Γ'' ta hta => ihx i a a' A ha ha' hA Δ' hΔ' hlen Γ'' ta hta) ht
    rw [← hBm]
    show ORTD fl lenv T (recEnc Ep₀ Fr) Δ' Γs Bm (.case (iid, iv.numParams) maj' brs) _
    refine ortSM_cases (ps := ps) hcl hfl hc₀ hci hd hBc hval hEp hT hR hcT hB hord hns hni hnp hnm
      hnmin hRp hRi hj hnc hFr hF hnf hshape (sdt_ok _ _) (by rw [h₅, hcm]) (by rw [h₆, hivc])
      (fun Γ'' ta hta => ihM Δ' hΔ' hlen Γ'' ta hta) ?_ (by rw [h₈, h₆, hivc, hbrsF]) ht0
    intro c' nsF bF hb
    obtain ⟨fts, hft, hsig, hftl⟩ := hfts c' nsF bF hb
    have hc' : c' < brs.length := by
      rw [h₈, h₆, hivc, ← hbrsF]; exact (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨⟨nsL, bL⟩, hbr⟩ : ∃ x, brs[c']? = some x := ⟨_, List.getElem?_eq_getElem hc'⟩
    refine ⟨nsL, bL, fts, hbr, by rw [hbl c' _ fts hbr hft, hftl], hsig, hftl, fun a ha Γ'' ta hta => ?_⟩
    exact ihA c' a (nsL, bL) fts ha hbr hft Δ' hΔ' hlen Γ'' ta hta
  | @casesReducedX n Γ Δ Γs c us iv cn cv pre maj alt alt' Bm extra extra' Es Bres h₁ _ h₃ h₄ _ h₆ hok _
      hBm hlx hEs _ ihA ihx =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨decls, ci, d, Tn, I, R, η, ι, ηi, s, orders, nm, na, ind, pars, nsF, rest, hci, hd, hBc,
      hval, hEp, hT, hR, hcT, hB, hord, hns, hni, hnp, hnm, hnmin, hRp, hRi, hj, hnc, hone, hFr, hF,
      hrest, hnf, hshape, hcm, hnsF, hmajR⟩ := H.casesRed h₁ h₃ h₄ hok
    have hns' : ¬ SpecialHead B (.const c us) := by
      rintro ⟨c', us', b, hfn, hb, hs⟩
      cases hfn
      rw [hBc] at hb; cases hb; cases hs
    rw [mkApps_append₄]
    refine ortSM_spineX hcl hfl (sdt_ok _ _) hns' (pre := pre ++ [maj] ++ [alt]) (Es := Es)
      (fun t0 ht0 => ?_) hlx hEs
      (fun i a a' A ha ha' hA Γ'' ta hta => ihx i a a' A ha ha' hA Δ' hΔ' hlen Γ'' ta hta) ht
    rw [← hBm, ← hnsF]
    rw [← hnsF] at ihA
    exact ortSM_casesReduced hcl hfl hc₀ hci hd hBc hval hEp hT hR hcT hB hord hns hni hnp hnm hnmin
      hRp hRi hj hnc hone hFr hF hrest hnf hshape (sdt_ok _ _) (by rw [h₆, hcm])
      (fun ta hta k σl σr hσ i w' hw' => hmajR Γ' Δ' Γs ta hΔ' hta k σl σr hσ i w' hw')
      (fun ta hta => ihA Δ' hΔ' hlen Γ' ta hta) ht0
  | @quotMk n Γ Δ Γs c qv us α r a a' A h₁ h₂ _ ih =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨η, hB⟩ := H.quot h₁
    rw [h₂] at hB
    obtain ⟨u, α', r', a₀, rest, rfl, hta, hlr, htx⟩ := trM_quotMk_inv hB ht
    have hrest : rest = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hlr.symm)
    subst hrest
    have := ih Δ' hΔ' hlen _ _ hta
    exact this
  | @quotLift n Γ Δ Γs c qv us α r β f hh q f' q' A Bq h₁ h₂ _ _ ihf ihq =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨η, hB⟩ := H.quot h₁
    rw [h₂] at hB
    obtain ⟨u, v, α', r', β', f₀, h₀, q₀, rest, rfl, htf, htq, hlr, htx⟩ := trM_quotLift_inv hB ht
    have hrest : rest = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hlr.symm)
    subst hrest
    exact ortD_app hcl hfl (ihf Δ' hΔ' hlen _ _ htf) (ihq Δ' hΔ' hlen _ _ htq)
  | @quotMkX n Γ Δ Γs c qv us α r a a' extra extra' Es Bres h₁ h₂ _ hlx hEs _ ih ihx =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨η, hB⟩ := H.quot h₁
    rw [h₂] at hB
    obtain ⟨u, α', r', a₀, rest, rfl, hta, hlr, htx⟩ := trM_quotMk_inv hB ht
    rw [ortD_iff_ots, erG_appList]
    refine ots_mkApps hcl hfl (sdt_ok _ _) (As := Es) (by omega) (by simp; omega) ?_
      (by have h := ih Δ' hΔ' hlen Γ' a₀ hta; exact h)
    intro i A x x' hA hx hx'
    rw [List.getElem?_map] at hx'
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hx'
    obtain ⟨y, hy⟩ : ∃ y, extra[i]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlx]; exact (List.getElem?_eq_some_iff.mp hx).1)⟩
    exact ihx i y x A hy hx hA Δ' hΔ' hlen _ _ (htx i y b₀ hy hb₀)
  | @quotLiftX n Γ Δ Γs c qv us α r β f hh q f' q' A extra extra' Es Bres h₁ h₂ _ _ hlx hEs _ ihf ihq
      ihx =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨η, hB⟩ := H.quot h₁
    rw [h₂] at hB
    obtain ⟨u, v, α', r', β', f₀, h₀, q₀, rest, rfl, htf, htq, hlr, htx⟩ := trM_quotLift_inv hB ht
    rw [ortD_iff_ots, erG_appList]
    refine ots_mkApps hcl hfl (sdt_ok _ _) (As := Es) (f := .app f' q') (by omega) (by simp; omega) ?_
      (ortD_app hcl hfl (ihf Δ' hΔ' hlen _ _ htf) (ihq Δ' hΔ' hlen _ _ htq))
    intro i A x x' hA hx hx'
    rw [List.getElem?_map] at hx'
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hx'
    obtain ⟨y, hy⟩ : ∃ y, extra[i]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlx]; exact (List.getElem?_eq_some_iff.mp hx).1)⟩
    exact ihx i y x A hy hx hA Δ' hΔ' hlen _ _ (htx i y b₀ hy hb₀)
  | @litZero n Γ Δ Γs iid h₁ =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨ηNat, hB, rfl⟩ := trM_lit_inv' ht
    obtain ⟨h0, -, hs0, -, ⟨md, id, c₀, hlk, hnp, hna⟩, -⟩ := H.lit ηNat iid hB h₁
    have hrz : RzD fl lenv T (recEnc Ep₀ Fr) Δ' Γs (.ind iid List.nil) ((recEnc Ep₀ Fr).ctor ηNat 0 0 List.nil) :=
      H.rz (ErasesTD.litZero (Γ := Γ) (Γs := Γs) h₁) Δ' hΔ' hlen Γ' _ ht
    show OTS fl lenv T (SDT fl lenv T (recEnc Ep₀ Fr) Δ' Γs) Δ'.length n _ _ ((recEnc Ep₀ Fr).ctor ηNat 0 0 List.nil)
    rw [h0] at hrz ⊢
    exact ots_ctorSpine (al := List.nil) (ar := List.nil) hcl hfl (sdt_ok _ _) hlk hs0 (by simp [hna])
      (by simp [hnp, hna]) rfl (fun q hq => by omega) (fun q a b A _ ha _ _ => by simp at ha) hrz
  | @litSucc n Γ Δ Γs iid k tb h₁ hE ih =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨ηNat, hB, rfl⟩ := trM_lit_inv' ht
    obtain ⟨-, h1, -, hs1, -, ⟨md, id, c₁, hlk, hnp, hna⟩⟩ := H.lit ηNat iid hB h₁
    have hrz : RzD fl lenv T (recEnc Ep₀ Fr) Δ' Γs (.ind iid List.nil) ((recEnc Ep₀ Fr).ctor ηNat 0 1
        (List.nil ++ List.cons (erG (recEnc Ep₀ Fr) (natLitM ηNat k)) List.nil)) :=
      H.rz (ErasesTD.litSucc (Γ := Γ) (Γs := Γs) h₁ hE) Δ' hΔ' hlen Γ' _ ht
    have ih' := ih Δ' hΔ' hlen _ _ (trM_lit_pred ht)
    show OTS fl lenv T (SDT fl lenv T (recEnc Ep₀ Fr) Δ' Γs) Δ'.length n _ _ ((recEnc Ep₀ Fr).ctor ηNat 0 1
      (List.nil ++ List.cons (erG (recEnc Ep₀ Fr) (natLitM ηNat k)) List.nil))
    rw [List.nil_append, h1] at hrz ⊢
    exact ots_ctorSpine (al := tb :: List.nil) (ar := erG (recEnc Ep₀ Fr) (natLitM ηNat k) :: List.nil)
      hcl hfl (sdt_ok _ _) hlk hs1 (by simp [hna]) (by simp [hnp, hna]) rfl (fun q hq => by omega)
      (fun q a b A _ ha hb hA => by
        match q, ha, hb, hA with
        | 0, ha, hb, hA => simp at ha hb hA; subst ha hb hA; exact ih'
        | q + 1, ha, _, _ => simp at ha) hrz
  | @proj n Γ Δ Γs S i e e' iid iv ps A _ h₂ h₃ _ hok _ ih =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨nm, na, ns, fts, hsig, hfa, hcF, hstr, hFr⟩ := H.proj h₃ h₂ hok
    exact ortSM_proj (p := ⟨iid, iv.numParams, i⟩) hcl hfl (sdt_ok _ _) rfl hsig hfa hstr hFr hcF
      (fun Γ'' ta hta => ih Δ' hΔ' hlen Γ'' ta hta) ht
  | @recFix n Γ Δ Γs c us rv minors F ps ms mins maj ws maj' As I pks Bm h₁ h₂ h₃ h₄ h₅ h₆ h₇ hw
      h₈ hok _ _ ihm ihM =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨ι, η, s, orders, hB, hord, hns, hni, hnp, hnm, hnmin, hFr, hfix⟩ := H.recr h₁ h₂ hok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hml, _, _, _, _, _, _, _, _, hFc, _⟩ := h₂
    have hlm : rv.numMinors = ws.length := by omega
    have hps : ps.length = ι.nparams := by omega
    have hms : ms.length = 1 := by omega
    have hmins : mins.length = Fin.sum ι.nctors := by omega
    have hargs : (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).length = ι.recrEnd s := by
      simp only [List.length_append, List.length_nil, List.length_singleton, hps, hms, hmins,
        Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd, Metalean.IndSig.motivesEnd, hni, hns]
    obtain ⟨_, _, _, A₀, _, hA, -⟩ := CasesWhred.trM_recr_inv hB hargs ht
    obtain ⟨x, hx, htx⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
    have hres : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
        ps.length + ms.length + mins.length := by
      simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_last, Metalean.IndSig.casesEnd,
        Metalean.IndSig.motivesEnd, hni, hps, hms, hmins, hns]
      omega
    rw [hres, args_idx_major] at hx
    cases hx
    have hmaj := (ihM Δ' hΔ' hlen _ _ htx).1
    have hlet := ortSM_recLet hcl hfl (sdt_ok _ _) (mins' := ws) (minors := minors) hB hord hns hni (by omega) (by omega)
      (by omega) h₇ (by omega) h₈
      (fun i a a' A ha ha' hA Γ'' ta hta => ihm i a a' A ha ha' hA Δ' hΔ' hlen Γ'' ta hta)
      (fun Γ'' ta hta => ihM Δ' hΔ' hlen Γ'' ta hta) hFr (by rw [← hlm]; exact hFc) hfix ht
    exact ots_recFix_of_recLet (sdt_ok _ _) (by omega) (fun w hw' => ⟨(hw w hw').1, H.fixedEval w (hw w hw').2.2⟩)
      (by rw [← hlm]; exact hFc) hmaj hlet
  | @recFixX n Γ Δ Γs c us rv minors F ps ms mins extra maj ws extra' maj' As I pks Es Bres h₁ h₂ h₃ h₄
      h₅ h₆ h₇ hw h₈ hok _ _ hlx hEs _ ihm ihM ihx =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨ι, η, s, orders, hB, hord, hns, hni, hnp, hnm, hnmin, hFr, hfix⟩ := H.recr h₁ h₂ hok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hml, _, _, _, _, _, _, _, _, hFc, _⟩ := h₂
    have hlm : rv.numMinors = ws.length := by omega
    have hps : ps.length = ι.nparams := by omega
    have hms : ms.length = 1 := by omega
    have hmins : mins.length = Fin.sum ι.nctors := by omega
    have hargs : (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).length = ι.recrEnd s := by
      simp only [List.length_append, List.length_nil, List.length_singleton, hps, hms, hmins,
        Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd, Metalean.IndSig.motivesEnd, hni, hns]
    have hfull : ps ++ ms ++ mins ++ List.nil ++ [maj] ++ extra =
        (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil) ++ extra := by simp
    rw [hfull] at ht
    have hl : (List.nil ++ [maj'] ++ extra') = (List.nil ++ [maj'] ++ List.nil) ++ extra' := by simp
    rw [hl, mkApps_append₄]
    refine ortSM_recrX hcl hfl (sdt_ok _ _) hB hargs (fun t0 ht0 => ?_) hlx hEs
      (fun i a a' A ha ha' hA Γ'' ta hta => ihx i a a' A ha ha' hA Δ' hΔ' hlen Γ'' ta hta) ht
    obtain ⟨_, _, _, A₀, _, hA, -⟩ := CasesWhred.trM_recr_inv hB hargs ht0
    obtain ⟨x, hx, htx⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
    have hres : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
        ps.length + ms.length + mins.length := by
      simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_last, Metalean.IndSig.casesEnd,
        Metalean.IndSig.motivesEnd, hni, hps, hms, hmins, hns]
      omega
    rw [hres, args_idx_major] at hx
    cases hx
    have hmaj := (ihM Δ' hΔ' hlen _ _ htx).1
    have hlet := ortSM_recLet hcl hfl (sdt_ok _ _) (mins' := ws) (minors := minors) hB hord hns hni (by omega) (by omega)
      (by omega) h₇ (by omega) h₈
      (fun i a a' A ha ha' hA Γ'' ta hta => ihm i a a' A ha ha' hA Δ' hΔ' hlen Γ'' ta hta)
      (fun Γ'' ta hta => ihM Δ' hΔ' hlen Γ'' ta hta) hFr (by rw [← hlm]; exact hFc) hfix ht0
    exact ots_recFix_of_recLet (sdt_ok _ _) (by omega) (fun w hw' => ⟨(hw w hw').1, H.fixedEval w (hw w hw').2.2⟩)
      (by rw [← hlm]; exact hFc) hmaj hlet
  | @recLet n Γ Δ Γs c us rv minors F ps ms mins maj mins' maj' As I pks Bm h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      hok _ _ ihm ihM =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨ι, η, s, orders, hB, hord, hns, hni, hnp, hnm, hnmin, hFr, hfix⟩ := H.recr h₁ h₂ hok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hml, _, _, _, _, _, _, _, _, hFc, _⟩ := h₂
    have hlm : rv.numMinors = mins'.length := by omega
    rw [hlm]
    exact ortSM_recLet hcl hfl (sdt_ok _ _) hB hord hns hni (by omega) (by omega) (by omega) h₇ (by omega) h₈
      (fun i a a' A ha ha' hA Γ'' ta hta => ihm i a a' A ha ha' hA Δ' hΔ' hlen Γ'' ta hta)
      (fun Γ'' ta hta => ihM Δ' hΔ' hlen Γ'' ta hta) hFr (by rw [← hlm]; exact hFc) hfix ht
  | @recLetX n Γ Δ Γs c us rv minors F ps ms mins extra maj mins' extra' maj' As I pks Es Bres
      h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hok _ _ hlx hEs _ ihm ihM ihx =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨ι, η, s, orders, hB, hord, hns, hni, hnp, hnm, hnmin, hFr, hfix⟩ := H.recr h₁ h₂ hok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hml, _, _, _, _, _, _, _, _, hFc, _⟩ := h₂
    have hlm : rv.numMinors = mins'.length := by omega
    rw [hlm]
    exact ortSM_recLetX hcl hfl (sdt_ok _ _) hB hord hns hni (by omega) (by omega) (by omega) h₇
      (by omega) h₈
      (fun i a a' A ha ha' hA Γ'' ta hta => ihm i a a' A ha ha' hA Δ' hΔ' hlen Γ'' ta hta)
      (fun Γ'' ta hta => ihM Δ' hΔ' hlen Γ'' ta hta) hFr (by rw [← hlm]; exact hFc) hfix hlx hEs
      (fun i a a' A ha ha' hA Γ'' ta hta => ihx i a a' A ha ha' hA Δ' hΔ' hlen Γ'' ta hta) ht
  | @etaRec n Γ Δ Γs c us rv minors F ps ms mins e' mins' As I pks Bm
      hok _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hn0 hrok _ ihm =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨ι, η, s, orders, hB, hord, hns, hni, hnp, hnm, hnmin, hFr, hfix⟩ := H.recr h₁ h₂ hrok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hml, _, _, _, _, _, _, _, _, hFc, _⟩ := h₂
    have hlm : rv.numMinors = mins'.length := by omega
    exact ortSM_recEta hcl hfl (H.etaRz c hok) (epLift_recEnc hc₀ H.ctorLift) hc (sdt_ok _ _)
      hB hord hns hni (by omega) (by omega) (by omega) h₇ (by omega) hn0 h₈
      (fun i a a' A ha ha' hA Γ'' ta hta => ihm i a a' A ha ha' hA Δ' hΔ' hlen Γ'' ta hta)
      hFr (by rw [← hlm]; exact hFc) hfix ht
  | @etaRecN n Γ Δ Γs c us rv minors F ps ms mins e' mins' As I pks Bm
      hok _ _ h₁ h₂ h₃ h₄ h₅ h₆ hle hn0 hAs hrok _ ihm =>
    intro Δ' hΔ' hlen Γ' t ht
    obtain ⟨ι, η, s, orders, hB, hord, hns, hni, hnp, hnm, hnmin, hFr, hfix⟩ := H.recr h₁ h₂ hrok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hml, _, _, _, _, _, _, _, _, hFc, _⟩ := h₂
    exact ortSM_recEtaN hcl hfl (H.etaRz c hok) (epLift_recEnc hc₀ H.ctorLift) hc (sdt_ok _ _)
      hB hord hns hni (by omega) (by omega) (by omega) (by omega) h₆ (by omega) (by omega)
      (fun i a a' A ha ha' hA Γ'' ta hta => ihm i a a' A ha ha' hA Δ' hΔ' hlen Γ'' ta hta)
      hFr (by rw [hAs]; exact hFc) hfix ht

end Main

/-- `letTerm` for the left value forms (`LValL`: λ, `□`, variables, constructor spines of
these): with `LetOK v v' := LValL lenv v'` the field holds. -/
theorem letTerm_lvalL {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv} {Ep : ErParams ζ}
    (hfl : fl.with_constructor_as_block = false) {ℓ n : Nat} {Δ' : MLCtx ζ ℓ n} {Γs : List TyC}
    {v' : LBTerm} (hl : LValL lenv v') (hcv : closedn Δ'.length v' = true) :
    ∀ k σl σr, SDT fl lenv T Ep Δ' Γs k σl σr → ∃ va, LBEval fl lenv (substl σl v') va :=
  fun _ _ _ hσ => lvalL_term hfl (sdt_ok Δ' Γs) hl hcv hσ

/-- Every typed erasure derivation of `ErasesT` is one of `ErasesTD`. -/
theorem ErasesT.toD {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
    {Kty : Name → List Level → TyC} {RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop}
    {ProjOK : Name → Nat → List TyC → TyC → Prop} {CtorOK : Name → List TyC → List TyC → Prop}
    {CasesOK : Name → List TyC → TyC → List (List TyC) → Prop} {RedOK : Name → Lean.Expr → TyC → Prop}
    {LetOK : Lean.Expr → LBTerm → Prop} {EtaOK : Name → Prop} {CstOK : Name → Prop}
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
    {e : Lean.Expr} {tb : LBTerm} {A : TyC}
    (h : ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs e tb A) :
    ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs e tb A := by
  induction h with
  | bvar h => exact .bvar h
  | lam hA hty _ ih => exact .lam hA hty ih
  | app h₁ h₂ _ _ ihf iha => exact .app h₁ h₂ ihf iha
  | const h₁ h₂ h₃ h₄ h₅ => exact .const h₁ h₂ h₃ h₄ h₅
  | constFix h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ =>
    exact .constFix h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  | mdata _ ih => exact .mdata ih
  | box h => exact .box h
  | ctor h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ _ ih => exact .ctor h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ ih
  | cases h₁ h₂ h₃ h₄ h₅ h₆ _ h₈ h₉ h₁₀ h₁₁ h₁₂ _ ihM ihA =>
    exact .cases h₁ h₂ h₃ h₄ h₅ h₆ ihM h₈ h₉ h₁₀ h₁₁ h₁₂ ihA
  | casesReduced h₁ h₂ h₃ h₄ h₅ h₆ h₇ _ ih => exact .casesReduced h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih
  | quotMk h₁ h₂ _ ih => exact .quotMk h₁ h₂ ih
  | quotLift h₁ h₂ _ _ ihf ihq => exact .quotLift h₁ h₂ ihf ihq
  | litZero h => exact .litZero h
  | litSucc h _ ih => exact .litSucc h ih
  | proj h₁ h₂ h₃ h₄ h₅ _ ih => exact .proj h₁ h₂ h₃ h₄ h₅ ih
  | recFix h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ _ _ ihm ihM =>
    exact .recFix h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ ihm ihM
  | recLet h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ _ _ ihm ihM =>
    exact .recLet h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ ihm ihM

end NaturalModel.EraseSim4
