import CLAccept.Carve.Extend
import CLAccept.Carve.G3.NatInvBase
import CLAccept.Carve.Install.RulesG.Bridge
import ConLeche.Semantics.Bridge.DeclRun
import ConLeche.Verify.Cached.PureRun
import ConLeche.Semantics.DeclWF
import CLAccept.Carve.MathlibBase

/-!
# Con-leche's acceptance yields Metalean typing derivations (definitions)

* `defnRun_derivs`: an accepted definition's run record (con-leche's `DeclDefnRun`, from
  `checkDecl` by con-leche's `checkDeclRun_of`) gives con-leche derivations (`Infer`, `Red`, `DefEq`) by the run-to-relation
  bridge (`inferTypeCore_bridge`, `whnf_bridge`, `isDefEqCore_bridge`).
* `accept_defn_step`: with the correspondence of the environment before it, these give the
  Metalean typing of the definition's translated type and value (`infer_ml`, `check_closed`).
* `accept_defs`: along an accepting run of definitions (`PureRun`) from a base environment with a
  correspondence, the Metalean environment built by `envCorr_defn` is well formed and corresponds
  to the checker's environment at the end.
* `accept_program`: the same from `checkDecls … = .ok env` for a stream `dsInd ++ dsDef`, whose
  prefix `dsInd` installs the inductive types (its correspondence is part of the hypothesis
  `hbase`) and whose suffix `dsDef` consists of definitions.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)
open ConLeche.RulesG

variable {ζ : Sigs}

/-! ## From the run to derivations -/

theorem defnRun_derivs {env env₂ : ConLeche.Env} {cv : ConLeche.ConstantVal} {value : CExpr}
    {hint : ConLeche.ReducibilityHint}
    (h : ConLeche.Semantics.DeclDefnRun env cv value hint env₂) :
    env.find? cv.name = none ∧
    (∃ stype u, Infer env .full 0 cv.type stype ∧ Red env 0 stype (.sort u)) ∧
    (∃ vtype, Infer env .full 0 value vtype ∧ DefEq env 0 vtype cv.type) ∧
    env₂ = ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ := by
  obtain ⟨type', value', hcv, hvf, henv₂, -, -⟩ := h
  obtain ⟨hnone, -, -, -, htype', -, -, ⟨stype, u, hinf, hsort⟩, -⟩ := hcv
  obtain ⟨-, -, hval, -, -, ⟨vtype, hvinf, hdq⟩⟩ := hvf
  subst htype' hval
  refine ⟨Option.isNone_iff_eq_none.mp hnone, ⟨stype, u, inferTypeCore_bridge hinf, ?_⟩,
    ⟨vtype, inferTypeCore_bridge hvinf, isDefEqCore_bridge hdq⟩, henv₂⟩
  exact whnf_bridge (ConLeche.ensureSort_inv hsort)

theorem ctxOK_nil {E : Env ζ} {B : CBinds ζ} {lps : LvCtx} :
    CtxOK E B lps (.nil : Ctx ζ lps.ℓ 0 0) (fun _ => .bvar 0) :=
  ⟨.nil, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- **One accepted definition**: its translated type is a type and its translated value has it. -/
theorem accept_defn_step {E : Env ζ} {B : CBinds ζ} {env env₂ : ConLeche.Env}
    {cv : ConLeche.ConstantVal} {value : CExpr} {hint : ConLeche.ReducibilityHint}
    {L₀ : LvCtx} (hEC : EnvCorr E B L₀ env) (hO : Open E B L₀ env)
    (hrun : ConLeche.Semantics.DeclDefnRun env cv value hint env₂)
    {t e : Expr ζ L₀.ℓ 0} (htr : TrX B L₀ 0 0 cv.type t) (hetr : TrX B L₀ 0 0 value e)
    (htw : WPT E B L₀ .nil cv.type t) (hew : WPT E B L₀ .nil value e) :
    E[.nil] ⊢ t typ ∧ E[.nil] ⊢ e : t ∧
      env₂ = ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ ∧ env.find? cv.name = none := by
  obtain ⟨hnone, ⟨stype, u, hinfT, hred⟩, ⟨vtype, hinfV, hdq⟩, henv₂⟩ := defnRun_derivs hrun
  obtain ⟨st', hst', hstfv, htst⟩ :=
    infer_ml hEC hO hinfT .nil _ ctxOK_nil (htr.fvTys_zero _ 0) t htr (fun h => nomatch h)
      (fun _ => htw)
  obtain ⟨l, -, htl⟩ := typed_sort_of_red ctxOK_nil (red_ml hEC hO hred) hstfv hst' htst
  exact ⟨⟨l, htl⟩, check_closed hEC hO hinfV hdq hetr hew htr ⟨l, htl⟩, henv₂, hnone⟩

/-! ## Along a run of definitions -/

/-- The states the definition steps reach from a base. -/
inductive Reach {ζ₀ : Sigs} (E₀ : Env ζ₀) (B₀ : CBinds ζ₀) (env₀ : ConLeche.Env) :
    {ζ : Sigs} → Env ζ → CBinds ζ → ConLeche.Env → Prop
  | base : Reach E₀ B₀ env₀ E₀ B₀ env₀
  | defn {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
      {cv : ConLeche.ConstantVal} {value : CExpr} {hint : ConLeche.ReducibilityHint}
      {L₀ : LvCtx} {t e : Expr ζ L₀.ℓ 0} :
      Reach E₀ B₀ env₀ E B env → L₀.ℓ = cv.levelParams.length →
      Reach E₀ B₀ env₀ (E.snoc (.def t e)) (extendBinds B cv.name L₀.ℓ)
        ⟨.defnInfo cv value hint :: env.consts, env.tables⟩

/-- A declaration is a definition. -/
def IsDefn : ConLeche.Declaration → Prop
  | .defnDecl .. => True
  | _ => False

/-- The hypotheses along the chain: at every reached state, the open steps (`Open`) hold and the
next definition's type and value translate. Both are about the reached states only, which the
construction determines from the base. -/
structure ChainHyps {ζ₀ : Sigs} (E₀ : Env ζ₀) (B₀ : CBinds ζ₀) (env₀ : ConLeche.Env)
    (ds : List ConLeche.Declaration) : Prop where
  /-- The open steps at the reached states with the literal invariant (`NatInv`:
  at a state `Reach` admits after definitions named `Nat`, `Nat.zero`, `Nat.succ` whose binding
  binds no literal, con-leche's `Red.natSucc` has no translated reduct). -/
  open_ : ∀ {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env},
      Reach E₀ B₀ env₀ E B env → NatInv E B env → ∀ lps, Open E B lps env
  tr : ∀ {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env},
      Reach E₀ B₀ env₀ E B env → CBound B env → ∀ {cv value hint},
      ConLeche.Declaration.defnDecl cv value hint ∈ ds →
      ∀ {env₂ : ConLeche.Env}, ConLeche.Semantics.DeclDefnRun env cv value hint env₂ →
      ∃ (t e : Expr ζ cv.levelParams.length 0),
        TrX B (.ofNames cv.levelParams) 0 0 cv.type t ∧
          TrX B (.ofNames cv.levelParams) 0 0 value e ∧
          WPT E B (.ofNames cv.levelParams) .nil cv.type t ∧
          WPT E B (.ofNames cv.levelParams) .nil value e
  /-- No definition is named `Nat`, `Nat.zero`, `Nat.succ` (keeps `NatInv`). -/
  natNames : ∀ {cv value hint}, ConLeche.Declaration.defnDecl cv value hint ∈ ds →
    cv.name ∉ [ConLeche.natName, ConLeche.natZeroName, ConLeche.natSuccName]

theorem ChainHyps.tail {ζ₀ : Sigs} {E₀ : Env ζ₀} {B₀ : CBinds ζ₀} {env₀ : ConLeche.Env}
    {d : ConLeche.Declaration} {ds : List ConLeche.Declaration}
    (h : ChainHyps E₀ B₀ env₀ (d :: ds)) : ChainHyps E₀ B₀ env₀ ds :=
  ⟨h.open_, fun hr hb _ _ _ hm => h.tr hr hb (List.mem_cons_of_mem _ hm),
    fun hm => h.natNames (List.mem_cons_of_mem _ hm)⟩

/-- **Acceptance of a run of definitions**: from a reached state whose environment corresponds,
an accepting run of definitions ends at a reached state whose Metalean environment is well
formed and corresponds to the checker's. -/
theorem accept_defs {pins : List ConLeche.NatOpPinSet} {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {B₀ : CBinds ζ₀} {env₀ : ConLeche.Env} :
    ∀ {ds : List ConLeche.Declaration} {ζ : Sigs} {E : Env ζ} {B : CBinds ζ}
      {env env' : ConLeche.Env},
      ConLeche.PureRun pins ds env env' → (∀ d ∈ ds, IsDefn d) →
      Reach E₀ B₀ env₀ E B env → (∀ lps, EnvCorr E B lps env) → NatInv E B env →
      CBound B env → ChainHyps E₀ B₀ env₀ ds →
      ∃ (ζ' : Sigs) (E' : Env ζ') (B' : CBinds ζ'), Reach E₀ B₀ env₀ E' B' env' ∧
        (∀ lps, EnvCorr E' B' lps env') ∧ Metalean.EnvWF E'
  | [], _, E, B, _, _, .nil _, _, hr, hEC, _, _, _ => ⟨_, E, B, hr, hEC, (hEC (.ofNames [])).wf⟩
  | d :: ds, _, E, B, env, env', .cons hstep rest, hdefs, hr, hEC, hNI, hCB, hH => by
    cases d with
    | defnDecl cv value hint =>
      have hrun := (ConLeche.Semantics.checkDeclRun_of (Ind := fun _ _ _ => True)
        (fun _ => trivial) hstep).2
      obtain ⟨t, e, htr, hetr, htw, hew⟩ := hH.tr hr hCB (List.mem_cons_self ..) hrun
      obtain ⟨ht, he, henv₂, hnone⟩ :=
        accept_defn_step (hEC (.ofNames cv.levelParams))
          (hH.open_ hr hNI (.ofNames cv.levelParams)) hrun htr hetr htw hew
      subst henv₂
      obtain ⟨u, htu⟩ := ht
      exact accept_defs rest (fun d hd => hdefs d (List.mem_cons_of_mem _ hd))
        (.defn (L₀ := .ofNames cv.levelParams) (t := t) (e := e) hr rfl)
        (envCorr_defn hEC hnone (LvCtx.ofNames_reads _) htr hetr htu he)
        (hNI.consE (ci := .defnInfo cv value hint) hEC hnone (hH.natNames (List.mem_cons_self ..))
          _ (fun _ hc => ite_eq_right_of_eq_false _ _ (eq_false hc)) (fun _ => rfl))
        (hCB.cons (ci := .defnInfo cv value hint) ⟨_, ite_eq_left rfl⟩
          (fun _ hc => ite_eq_right_of_eq_false _ _ (eq_false hc))) hH.tail
    | _ => exact (hdefs _ (List.mem_cons_self ..)).elim

/-! ## From the checker's verdict -/

theorem pureRun_split {pins : List ConLeche.NatOpPinSet} :
    ∀ {ds ds' : List ConLeche.Declaration} {E E₂ : ConLeche.Env},
      ConLeche.PureRun pins (ds ++ ds') E E₂ →
      ∃ E₁, ConLeche.PureRun pins ds E E₁ ∧ ConLeche.PureRun pins ds' E₁ E₂
  | [], _, E, _, h => ⟨E, .nil E, h⟩
  | d :: ds, ds', E, E₂, .cons hstep rest => by
    obtain ⟨E₁, h₁, h₂⟩ := pureRun_split (ds := ds) rest
    exact ⟨E₁, .cons hstep h₁, h₂⟩

/-- The checker's verdict is an accepting pure run from the empty environment. -/
theorem checkDecls_pureRun {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    {ds : List ConLeche.Declaration} {env : ConLeche.Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize ds.toArray = .ok env) :
    ConLeche.PureRun pins ds ConLeche.Env.empty env := by
  obtain ⟨n, fe, r, rfl⟩ := ConLeche.Cached.checkDecls_run .verified h
  exact (ConLeche.Cached.DeclsRun.pureRun r rfl ConLeche.Semantics.EnvWF.empty).1

/-- **Acceptance of a program**: a stream accepted by con-leche, whose suffix `dsDef`
consists of definitions over the environment its prefix `dsInd` installs, has a well-formed
Metalean environment corresponding to the checker's, whose entries are the definitions'
translated types and values (`EnvWF` contains their typing derivations, `EntryWF.def`). The
hypothesis `hbase` is the correspondence for the prefix (its inductive types) and the
chain hypotheses (`ChainHyps`: the open steps and the translations of the definitions). -/
theorem accept_program {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    {dsInd dsDef : List ConLeche.Declaration} {env : ConLeche.Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (dsInd ++ dsDef).toArray = .ok env)
    (hdefs : ∀ d ∈ dsDef, IsDefn d) {ζ₀ : Sigs} {E₀ : Env ζ₀} {B₀ : CBinds ζ₀}
    (hbase : ∀ env₀, ConLeche.PureRun pins dsInd ConLeche.Env.empty env₀ →
      (∀ lps, EnvCorr E₀ B₀ lps env₀) ∧ NatInv E₀ B₀ env₀ ∧ CBound B₀ env₀ ∧
        ChainHyps E₀ B₀ env₀ dsDef) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : CBinds ζ), (∀ lps, EnvCorr E B lps env) ∧ Metalean.EnvWF E := by
  obtain ⟨env₀, h₀, h₁⟩ := pureRun_split (checkDecls_pureRun h)
  obtain ⟨hEC, hNI, hCB, hH⟩ := hbase env₀ h₀
  obtain ⟨ζ, E, B, -, hEC', hwf⟩ := accept_defs h₁ hdefs .base hEC hNI hCB hH
  exact ⟨ζ, E, B, hEC', hwf⟩

/-- The empty correspondence. -/
def CBinds.empty (ζ : Sigs) : CBinds ζ := ⟨fun _ => none, fun _ => none, fun _ => none⟩

/-- The literal invariant at the empty state. -/
theorem natInv_empty : NatInv (Env.nil : Env .nil) (CBinds.empty .nil) ConLeche.Env.empty where
  natLitB := natLitB_empty (fun _ => rfl) rfl
  zero h := absurd rfl h

theorem envCorr_empty (lps : LvCtx) :
    EnvCorr (Env.nil : Env .nil) (CBinds.empty .nil) lps ConLeche.Env.empty where
  wf := .nil
  dom h := nomatch h
  const _ h := nomatch h
  delta _ h := nomatch h
  lit h := nomatch h

/-- **Acceptance of a program of definitions** over the empty environment: no hypothesis on a
base; the chain hypotheses only. -/
theorem accept_program_defs {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    {ds : List ConLeche.Declaration} {env : ConLeche.Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize ds.toArray = .ok env)
    (hdefs : ∀ d ∈ ds, IsDefn d)
    (hH : ChainHyps (Env.nil : Env .nil) (CBinds.empty .nil) ConLeche.Env.empty ds) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : CBinds ζ), (∀ lps, EnvCorr E B lps env) ∧
      Metalean.EnvWF E := by
  obtain ⟨ζ, E, B, -, hEC', hwf⟩ := accept_defs (checkDecls_pureRun h) hdefs .base
    envCorr_empty natInv_empty (cBound_empty _) hH
  exact ⟨ζ, E, B, hEC', hwf⟩

end CLAccept
