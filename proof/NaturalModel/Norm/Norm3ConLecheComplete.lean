import NaturalModel.Norm.Norm3ConLeche

/-!
# Completeness of con-leche on NF-A

`ConLecheCompleteNFAStatement` (the converse of the acceptance theorems of `CLAccept` on
definitions, restricted to NF-A) is false as stated: con-leche's definition check refuses a
declaration whose level parameters repeat a name (con-leche's `ConstantValRun`: `Name.nodup cv.levelParams`),
while the statement's hypotheses (the translations, the well-formedness of the Metalean
environment, NF-A) do not see the names. `not_conLecheCompleteNFAStatement`: the definition
`x.{u, u} : Type := Prop` over the empty stream.

The restated statement `ConLecheCompleteNFAGuardStatement` adds the guards of con-leche's
definition path that read the declaration's names and not its typing: distinct level
parameters, a name that is not one of the reserved basis names (`basisNamesOk`), of the `Nat`
operations (`natOpNames`, whose definitions con-leche checks against their recurrence equations)
or of `Nat.div`/`Nat.mod` (`natDivModNames`, checked against pinned certificates), of the
compiler-trust operations (`reduceOpNames`, which only an opaque constant may take) or of the
tolerated axiom (`sorryAxNameAt`), and the shape of a literal's name (`LitShapeAt`). A first
restatement without the last two name guards is false too (`not_conLecheCompleteNFAGuardStatement₀`:
the definition `Lean.reduceBool : Type := Prop`). The restated statement is false as well, at a
level-polymorphic definition whose level comparison exhausts con-leche's fuel, which con-leche
declines (`not_conLecheCompleteNFAGuardStatement`: `s.{u} : Sort (M + 1) := Sort u`, `M` a chain
of `max` over `u` one deeper than the fuel). The third restatement
`ConLecheCompleteNFAClosedStatement` is for definitions without level parameters.

Termination of con-leche's conversion check at closed levels is false
(`not_conLecheTermNFAClosedStatement`, `Norm4Term.lean`). `ConLecheCompleteSteps` states
steps of completeness that are open: the cached checker is complete for the pure run
(`streamComplete`), and on the image of NF-A without level parameters the type's inferred type
reduces to a sort (`sortComplete`) and the value's inferred type translates to a type `≡` to the
declared one (`inferComplete`). The front door's syntactic guards on bound variables, free variables and level
parameters hold on every translation at depth `0` (`trX_guards`); the resolution of the
constants is a hypothesis of the restatement; the definition check is complete for its run
record outside the names of the certified `Nat` operations (`checkDecl_of_defnRun`).
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-! ## The counterexample -/

/-- The definition `x.{u, u} : Type := Prop`: two level parameters with one name. -/
def cvDup : ConLeche.ConstantVal :=
  ⟨.anonymous, [.anonymous, .anonymous], .sort (.succ .zero)⟩

theorem checkDecls_nil_empty (pins : List ConLeche.NatOpPinSet) (N : Nat) :
    ConLeche.Cached.checkDecls .verified pins N ([] : List ConLeche.Declaration).toArray =
      .ok ConLeche.Env.empty := by
  rfl

/-- **`ConLecheCompleteNFAStatement` is false**: over the empty stream (which the checker accepts,
and whose empty environment corresponds to the empty Metalean environment), the definition
`x.{u, u} : Type := Prop` translates to `Prop : Type` (well formed, NF-A), but con-leche refuses
it at every `maxNatSize`: its run record would contain `Name.nodup [u, u] = true`. -/
theorem not_conLecheCompleteNFAStatement : ¬ ConLecheCompleteNFAStatement := by
  intro h
  have hE : EnvWF ((Env.nil : Env .nil).snoc
      (.def (.sort (.succ .zero) : Expr .nil cvDup.levelParams.length 0) (.sort .zero))) :=
    .snoc .nil (.def ⟨_, Defeq.sortDF⟩ Defeq.sortDF)
  obtain ⟨N', env', hrun⟩ := h List.nil 0 List.nil ConLeche.Env.empty (Env.nil : Env .nil)
    (CBinds.empty .nil) cvDup (.sort .zero) .opaque (.sort (.succ .zero)) (.sort .zero)
    (checkDecls_nil_empty List.nil 0) (fun lps => envCorr_empty lps) (.def .nil) hE
    (.sort le_rfl rfl) (.sort le_rfl rfl) rfl
  have hpr := checkDecls_pureRun hrun
  cases hpr with
  | cons hstep _ =>
    have hdr := (ConLeche.Semantics.checkDeclRun_of (Ind := fun _ _ _ => True) (fun _ => trivial)
      hstep).2
    obtain ⟨_, _, hcv, -⟩ := hdr
    exact absurd hcv.2.1 (by decide)

/-! ## The restated statement -/

/-- **`ConLecheCompleteNFAGuardStatement`** (false: `not_conLecheCompleteNFAGuardStatement`):
`ConLecheCompleteNFAStatement` for the declarations
that pass the guards of con-leche's definition path that read names: distinct level parameters,
not a reserved basis name, not a `Nat` operation or `Nat.div`/`Nat.mod` (whose definitions
con-leche checks against equations and certificates), not a compiler-trust operation
(`reduceOpNames`) or the tolerated axiom's name (`sorryAxNameAt`), the resolution of the
constants of the type and the value in the environment, by name (`constsResolve`, which also
asks for the support constants of the literals), the shape of a literal's name. -/
def ConLecheCompleteNFAGuardStatement : Prop :=
  ∀ (pins : List ConLeche.NatOpPinSet) (N : Nat) (ds : List ConLeche.Declaration)
    (env : ConLeche.Env) {ζ : Sigs} (E : Env ζ) (B : CBinds ζ)
    (cv : ConLeche.ConstantVal) (value : ConLeche.Expr) (hint : ConLeche.ReducibilityHint)
    (t e : Expr ζ cv.levelParams.length 0),
    ConLeche.Cached.checkDecls .verified pins N ds.toArray = .ok env →
    (∀ lps, CLAccept.EnvCorr E B lps env) →
    NFAEnv (E.snoc (.def t e)) → EnvWF (E.snoc (.def t e)) →
    CLAccept.TrX B (.ofNames cv.levelParams) 0 0 cv.type t →
    CLAccept.TrX B (.ofNames cv.levelParams) 0 0 value e →
    env.find? cv.name = none →
    ConLeche.Name.nodup cv.levelParams = true →
    ConLeche.basisNamesOk (.defnDecl cv value hint) = true →
    ConLeche.natOpNames.contains cv.name = false →
    ConLeche.natDivModNames.contains cv.name = false →
    ConLeche.reduceOpNames.contains cv.name = false →
    ConLeche.sorryAxNameAt cv.name = false →
    cv.type.constsResolve env = true → value.constsResolve env = true →
    ConLeche.LitShapeAt cv →
    ∃ (N' : Nat) (env' : ConLeche.Env),
      ConLeche.Cached.checkDecls .verified pins N'
        (ds ++ [ConLeche.Declaration.defnDecl cv value hint]).toArray = .ok env'

/-- **`ConLecheCompleteNFAClosedStatement`**, the third restatement:
`ConLecheCompleteNFAGuardStatement` for definitions without level parameters. The second
restatement is false at a level-polymorphic definition whose level comparison exhausts
con-leche's fuel (`not_conLecheCompleteNFAGuardStatement`), which con-leche declines; at closed
levels con-leche's level comparison is complete. -/
def ConLecheCompleteNFAClosedStatement : Prop :=
  ∀ (pins : List ConLeche.NatOpPinSet) (N : Nat) (ds : List ConLeche.Declaration)
    (env : ConLeche.Env) {ζ : Sigs} (E : Env ζ) (B : CBinds ζ)
    (cv : ConLeche.ConstantVal) (value : ConLeche.Expr) (hint : ConLeche.ReducibilityHint)
    (t e : Expr ζ cv.levelParams.length 0), cv.levelParams = [] →
    ConLeche.Cached.checkDecls .verified pins N ds.toArray = .ok env →
    (∀ lps, CLAccept.EnvCorr E B lps env) →
    NFAEnv (E.snoc (.def t e)) → EnvWF (E.snoc (.def t e)) →
    CLAccept.TrX B (.ofNames cv.levelParams) 0 0 cv.type t →
    CLAccept.TrX B (.ofNames cv.levelParams) 0 0 value e →
    env.find? cv.name = none →
    ConLeche.Name.nodup cv.levelParams = true →
    ConLeche.basisNamesOk (.defnDecl cv value hint) = true →
    ConLeche.natOpNames.contains cv.name = false →
    ConLeche.natDivModNames.contains cv.name = false →
    ConLeche.reduceOpNames.contains cv.name = false →
    ConLeche.sorryAxNameAt cv.name = false →
    cv.type.constsResolve env = true → value.constsResolve env = true →
    ConLeche.LitShapeAt cv →
    ∃ (N' : Nat) (env' : ConLeche.Env),
      ConLeche.Cached.checkDecls .verified pins N'
        (ds ++ [ConLeche.Declaration.defnDecl cv value hint]).toArray = .ok env'

/-! ## The first restatement and its counterexample -/


/-- **`ConLecheCompleteNFAGuardStatement₀`**, the first restatement (false, see
`not_conLecheCompleteNFAGuardStatement₀`): `ConLecheCompleteNFAStatement` with the guards
distinct level parameters, not a reserved basis name, not a `Nat` operation or
`Nat.div`/`Nat.mod`, the shape of a literal's name. -/
def ConLecheCompleteNFAGuardStatement₀ : Prop :=
  ∀ (pins : List ConLeche.NatOpPinSet) (N : Nat) (ds : List ConLeche.Declaration)
    (env : ConLeche.Env) {ζ : Sigs} (E : Env ζ) (B : CBinds ζ)
    (cv : ConLeche.ConstantVal) (value : ConLeche.Expr) (hint : ConLeche.ReducibilityHint)
    (t e : Expr ζ cv.levelParams.length 0),
    ConLeche.Cached.checkDecls .verified pins N ds.toArray = .ok env →
    (∀ lps, CLAccept.EnvCorr E B lps env) →
    NFAEnv (E.snoc (.def t e)) → EnvWF (E.snoc (.def t e)) →
    CLAccept.TrX B (.ofNames cv.levelParams) 0 0 cv.type t →
    CLAccept.TrX B (.ofNames cv.levelParams) 0 0 value e →
    env.find? cv.name = none →
    ConLeche.Name.nodup cv.levelParams = true →
    ConLeche.basisNamesOk (.defnDecl cv value hint) = true →
    ConLeche.natOpNames.contains cv.name = false →
    ConLeche.natDivModNames.contains cv.name = false →
    ConLeche.LitShapeAt cv →
    ∃ (N' : Nat) (env' : ConLeche.Env),
      ConLeche.Cached.checkDecls .verified pins N'
        (ds ++ [ConLeche.Declaration.defnDecl cv value hint]).toArray = .ok env'

/-- A definition passes `checkConstantVal` only at a name that is neither a compiler-trust
operation nor the tolerated axiom's (guards that the run record `ConstantValRun` does not list). -/
theorem checkConstantVal_defn_names {env : ConLeche.Env} {cv : ConLeche.ConstantVal}
    (h : ConLeche.checkConstantVal (ConLeche.pureOps .verified) env cv true false false = .ok ()) :
    ConLeche.reduceOpNames.contains cv.name = false ∧ ConLeche.sorryAxNameAt cv.name = false := by
  simp only [ConLeche.checkConstantVal, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  by_cases hfind : (env.find? cv.name).isSome = true
  · simp [hfind] at h
  simp only [hfind] at h
  by_cases hop : (ConLeche.natOpName cv.name && !true) = true
  · simp at hop
  simp only [hop] at h
  by_cases hred : (ConLeche.reduceOpNames.contains cv.name && !false) = true
  · rw [ite_eq_left hred] at h
    exact nomatch h
  simp only [hred] at h
  by_cases hsy : (ConLeche.sorryAxNameAt cv.name && !false) = true
  · rw [ite_eq_left hsy] at h
    exact nomatch h
  exact ⟨by simpa using hred, by simpa using hsy⟩

/-- An accepted definition has such a name. -/
theorem checkDecl_defn_names {pins : List ConLeche.NatOpPinSet} {env env₂ : ConLeche.Env}
    {cv : ConLeche.ConstantVal} {value : ConLeche.Expr} {hint : ConLeche.ReducibilityHint}
    (h : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) pins env
      (.defnDecl cv value hint) = .ok env₂) :
    ConLeche.reduceOpNames.contains cv.name = false ∧ ConLeche.sorryAxNameAt cv.name = false := by
  simp only [ConLeche.checkDecl, ConLeche.checkDeclKind, Bind.bind, Except.bind] at h
  match hc : ConLeche.checkConstantVal (ConLeche.pureOps .verified) env cv true false false with
  | .error e => rw [hc] at h; cases h
  | .ok u => exact checkConstantVal_defn_names (by cases u; exact hc)

/-- The definition `Lean.reduceBool : Type := Prop`. -/
def cvRed : ConLeche.ConstantVal := ⟨ConLeche.reduceBoolName, [], .sort (.succ .zero)⟩

/-- **The first restatement is false**: the definition `Lean.reduceBool : Type := Prop` over the
empty stream passes its guards (its name is not a reserved basis name, nor a `Nat` operation),
translates to `Prop : Type`, but con-leche refuses it: `Lean.reduceBool` is a compiler-trust
operation, which only an opaque constant may take (`checkDecl_defn_names`). -/
theorem not_conLecheCompleteNFAGuardStatement₀ : ¬ ConLecheCompleteNFAGuardStatement₀ := by
  intro h
  have hE : EnvWF ((Env.nil : Env .nil).snoc
      (.def (.sort (.succ .zero) : Expr .nil cvRed.levelParams.length 0) (.sort .zero))) :=
    .snoc .nil (.def ⟨_, Defeq.sortDF⟩ Defeq.sortDF)
  obtain ⟨N', env', hrun⟩ := h List.nil 0 List.nil ConLeche.Env.empty (Env.nil : Env .nil)
    (CBinds.empty .nil) cvRed (.sort .zero) .opaque (.sort (.succ .zero)) (.sort .zero)
    (checkDecls_nil_empty List.nil 0) (fun lps => envCorr_empty lps) (.def .nil) hE
    (.sort le_rfl rfl) (.sort le_rfl rfl) rfl rfl (by decide) (by decide) (by decide)
    (ConLeche.litShapeAt_of_check (by decide))
  have hpr := checkDecls_pureRun hrun
  cases hpr with
  | cons hstep _ =>
    exact absurd (checkDecl_defn_names hstep).1 (by decide)

/-! ## The restatement at a level beyond con-leche's fuel -/

theorem leqCore_param_maxChain (p : ConLeche.Name) :
    ∀ fuel k, fuel ≤ k → ConLeche.Level.leqCore fuel (.param p) (maxChain p k) 0 = none
  | 0, _, _ => by simp [ConLeche.Level.leqCore]
  | _ + 1, 0, h => absurd h (by omega)
  | fuel + 1, k + 1, h => by
    have ih := leqCore_param_maxChain p fuel k (by omega)
    simp [ConLeche.Level.leqCore, ConLeche.Level.rest, maxChain, ih]

/-- The comparison of `succ p` with `succ` of the chain one deeper than the fuel is
exhausted. -/
theorem leqCore_succ_succ (p : ConLeche.Name) (r : ConLeche.Level) (f : Nat) :
    ConLeche.Level.leqCore (f + 2) (.succ (.param p)) (.succ r) 0 =
      ConLeche.Level.leqCore f (.param p) r 0 := by
  simp [ConLeche.Level.leqCore, ConLeche.Level.rest]

theorem isEquiv_succ_maxChain (p : ConLeche.Name) :
    ConLeche.Level.isEquiv (.succ (.param p)) (.succ (maxChain p (ConLeche.Level.defaultFuel + 1))) =
      none := by
  have hne := maxChain_succ_ne p ConLeche.Level.defaultFuel
  have hne' : ConLeche.Level.succ (.param p) ≠ .succ (maxChain p (ConLeche.Level.defaultFuel + 1)) :=
    fun h => hne (by injection h with h; exact h.symm)
  have hb : (ConLeche.Level.succ (.param p) ==
      .succ (maxChain p (ConLeche.Level.defaultFuel + 1))) = false := beq_eq_false_iff_ne.mpr hne'
  have hs : ConLeche.Level.simplify (.succ (.param p)) = .succ (.param p) := rfl
  have hs' : ConLeche.Level.simplify (.succ (maxChain p (ConLeche.Level.defaultFuel + 1))) =
      .succ (maxChain p (ConLeche.Level.defaultFuel + 1)) := by
    simp only [ConLeche.Level.simplify, simplify_maxChain]
  have hl : ConLeche.Level.leq (.succ (.param p))
      (.succ (maxChain p (ConLeche.Level.defaultFuel + 1))) = none := by
    simp only [ConLeche.Level.leq, hs, hs']
    rw [show ConLeche.Level.defaultFuel = 9998 + 2 from rfl, leqCore_succ_succ]
    exact leqCore_param_maxChain p 9998 _ (by omega)
  simp [ConLeche.Level.isEquiv, hb, hs, hs', hne', hl]

/-- A run of `isDefEqCore` on two sorts whose level comparison is exhausted does not answer (the
sort case of `quickDefEq` lifts the exhaustion to an error). -/
theorem isDefEqCore_sort_none {env : ConLeche.Env} {d : Nat} {u v : ConLeche.Level}
    (hne : u ≠ v) (hnone : ConLeche.Level.isEquiv u v = none) (r : Bool) :
    ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v) ≠ .ok r := by
  rw [ConLeche.isDefEqCore_unfold]
  have hb : ((ConLeche.Expr.sort u) == ConLeche.Expr.sort v) = false :=
    beq_eq_false_iff_ne.mpr (by simpa using hne)
  simp [ConLeche.defeqBody, ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.defeqLazy,
    ConLeche.quickDefEq, ConLeche.liftFueled, ConLeche.Expr.hasFvar, ConLeche.Expr.getAppFn, hb,
    hnone]

/-! ## The front door's guards on translations -/

/-- Levels with translations have their parameters among `ks`. -/
theorem mapM_trL_allParamsDefined {ks : List ConLeche.Name} :
    ∀ {us : List ConLeche.Level} {ls : List (Level (LvCtx.ofNames ks).ℓ)},
      us.mapM (TrL (.ofNames ks)) = some ls → us.all (ConLeche.Level.allParamsDefined ks) = true
  | [], _, _ => rfl
  | u :: us, _, h => by
    cases hu : TrL (.ofNames ks) u with
    | none => simp [hu] at h
    | some _ =>
      cases hus : us.mapM (TrL (.ofNames ks)) with
      | none => simp [hu, hus] at h
      | some _ =>
        simp [List.all_cons, trL_allParamsDefined hu, mapM_trL_allParamsDefined hus]

/-- **The front door's syntactic guards hold on translations at depth `0`**: no free variable
(`TrX.fvar` needs one below the depth), bound variables below the binders (`TrX.bvar`), and level
parameters among the names (`TrL` reads only them). -/
theorem trX_guards {ζ : Sigs} {B : CBinds ζ} {ks : List ConLeche.Name} {n : Nat} {a : CExpr}
    {x : Expr ζ (LvCtx.ofNames ks).ℓ n} (h : TrX B (.ofNames ks) 0 n a x) :
    a.looseBVarsBounded n = true ∧ a.hasFvar = false ∧ a.allLevelParamsDefined ks = true := by
  induction h with
  | fvar hi _ => exact absurd hi (Nat.not_lt_zero _)
  | bvar hj =>
    refine ⟨?_, rfl, rfl⟩
    simp only [ConLeche.Expr.looseBVarsBounded, decide_eq_true_eq]
    omega
  | sort _ hu =>
    exact ⟨rfl, rfl, by
      simpa [ConLeche.Expr.allLevelParamsDefined] using trL_allParamsDefined hu⟩
  | @const _ _ us _ _ _ _ hus =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [TrLs] at hus
    cases hm : List.mapM (TrL (.ofNames ks)) us with
    | none => simp [hm] at hus
    | some _ =>
      simpa [ConLeche.Expr.allLevelParamsDefined] using mapM_trL_allParamsDefined hm
  | lit => exact ⟨rfl, rfl, rfl⟩
  | app _ _ ihf iha =>
    simp [ConLeche.Expr.looseBVarsBounded, ConLeche.Expr.hasFvar,
      ConLeche.Expr.allLevelParamsDefined, ihf.1, ihf.2.1, ihf.2.2, iha.1, iha.2.1, iha.2.2]
  | lam _ _ ihA ihb =>
    simp [ConLeche.Expr.looseBVarsBounded, ConLeche.Expr.hasFvar,
      ConLeche.Expr.allLevelParamsDefined, ihA.1, ihA.2.1, ihA.2.2, ihb.1, ihb.2.1, ihb.2.2]
  | forallE _ _ ihA ihb =>
    simp [ConLeche.Expr.looseBVarsBounded, ConLeche.Expr.hasFvar,
      ConLeche.Expr.allLevelParamsDefined, ihA.1, ihA.2.1, ihA.2.2, ihb.1, ihb.2.1, ihb.2.2]
  | letE _ _ _ ihT ihv ihb =>
    simp [ConLeche.Expr.looseBVarsBounded, ConLeche.Expr.hasFvar,
      ConLeche.Expr.allLevelParamsDefined, ihT.1, ihT.2.1, ihT.2.2, ihv.1, ihv.2.1, ihv.2.2,
      ihb.1, ihb.2.1, ihb.2.2]
  | proj _ _ _ ih =>
    simp [ConLeche.Expr.looseBVarsBounded, ConLeche.Expr.hasFvar,
      ConLeche.Expr.allLevelParamsDefined, ih.1, ih.2.1, ih.2.2]

/-! ## The definition check against its run record -/

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

/-- **Con-leche's definition check is complete for its run record** (the converse of
`checkDeclRun_of` on definitions), outside the names of the certified `Nat` operations: every
guard of `checkConstantVal` and `checkDefnVal` is a conjunct of `DeclDefnRun`, and the name
guards are hypotheses. -/
theorem checkDecl_of_defnRun (pins : List ConLeche.NatOpPinSet) {env env₂ : ConLeche.Env}
    {cv : ConLeche.ConstantVal} {value : ConLeche.Expr} {hint : ConLeche.ReducibilityHint}
    (hb : ConLeche.basisNamesOk (.defnDecl cv value hint) = true)
    (hred : ConLeche.reduceOpNames.contains cv.name = false)
    (hsy : ConLeche.sorryAxNameAt cv.name = false)
    (hnat : ConLeche.natOpNames.contains cv.name = false)
    (hdm : ConLeche.natDivModNames.contains cv.name = false)
    (hr : ConLeche.Semantics.DeclDefnRun env cv value hint env₂) :
    ConLeche.checkDecl .verified (ConLeche.pureOps .verified) pins env
      (.defnDecl cv value hint) = .ok env₂ := by
  obtain ⟨type', value', ⟨hfind, hnd, hlb, hfv, rfl, hlp, hcr, ⟨stype, u, hinf, hsort⟩, hlit⟩,
    ⟨vlb, vfv, rfl, vlp, vcr, ⟨vtype, vinf, vdef⟩⟩, rfl, -, -⟩ := hr
  have hfind' : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hfind
  have hlit' : ConLeche.litShapeOk (.axiomInfo cv) = true := hlit _ rfl
  simp only [ConLeche.checkDecl, ConLeche.checkDeclKind, ConLeche.checkConstantVal,
    ConLeche.checkDefnVal, ConLeche.pureOps, hfind', hred, hsy, hlit', hnd, hlb, hfv, hlp, hcr,
    vlb, vfv, vlp, vcr, hinf, hsort, vinf, vdef, hnat, hdm, hb, except_ok_bind]
  simp
  rfl

/-! ## The open steps and the derivation -/

/-- **Open steps of completeness on NF-A**: con-leche's
checker against its run records, and inference on the image of NF-A. -/
structure ConLecheCompleteSteps : Prop where
  /-- The cached checker is complete for the pure run (con-leche's side: the cached core refines
  the pure knot, and its fuel is a bound no terminating run reaches). -/
  streamComplete : ∀ (pins : List ConLeche.NatOpPinSet) (ds : List ConLeche.Declaration)
    (env : ConLeche.Env), ConLeche.PureRun pins ds ConLeche.Env.empty env →
      ∃ N, ConLeche.Cached.checkDecls .verified pins N ds.toArray = .ok env
  /-- Inference on types of the image of NF-A without level parameters: the inferred type of a
  type reduces to a sort (with parameters, con-leche's level fuel can be exhausted). -/
  sortComplete : ∀ {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env)
    (ks : List ConLeche.Name) (a : CExpr) (x : Expr ζ ks.length 0), ks = [] →
    (∀ lps, EnvCorr E B lps env) → NFAEnv E → EnvWF E → TrX B (.ofNames ks) 0 0 a x →
    E[.nil] ⊢ x typ →
      ∃ sa u, ConLeche.inferTypeCore .verified false env 0 a = .ok sa ∧
        ConLeche.ensureSortCore .verified false env 0 sa = .ok u
  /-- Inference on the image of NF-A without level parameters: the inferred type of a typed term
  translates to a type convertible with the term's type. -/
  inferComplete : ∀ {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env)
    (ks : List ConLeche.Name) (a : CExpr) (x A : Expr ζ ks.length 0), ks = [] →
    (∀ lps, EnvCorr E B lps env) → NFAEnv E → EnvWF E → TrX B (.ofNames ks) 0 0 a x →
    E[.nil] ⊢ x : A →
      ∃ (ta : CExpr) (T : Expr ζ ks.length 0) (l : Level ks.length),
        ConLeche.inferTypeCore .verified false env 0 a = .ok ta ∧ TrX B (.ofNames ks) 0 0 ta T ∧
          E[.nil] ⊢ T ≡ A : .sort l

theorem pureRun_snoc {pins : List ConLeche.NatOpPinSet} :
    ∀ {ds : List ConLeche.Declaration} {E E₁ E₂ : ConLeche.Env} {d : ConLeche.Declaration},
      ConLeche.PureRun pins ds E E₁ →
      ConLeche.checkDecl .verified (ConLeche.pureOps .verified) pins E₁ d = .ok E₂ →
      ConLeche.PureRun pins (ds ++ [d]) E E₂
  | [], _, _, _, _, .nil _, h => .cons h (.nil _)
  | _ :: _, _, _, _, _, .cons hstep rest, h => .cons hstep (pureRun_snoc rest h)

/-! ## Witnesses -/

/-- The definition `x : Type := Prop`. -/
def cvOne : ConLeche.ConstantVal := ⟨.anonymous, [], .sort (.succ .zero)⟩

theorem inferTypeCore_sort (env : ConLeche.Env) (d : Nat) (u : ConLeche.Level) :
    ConLeche.inferTypeCore .verified false env d (.sort u) = .ok (.sort (.succ u)) := by
  rw [ConLeche.inferTypeCore_unfold]
  rfl

theorem ensureSortCore_sort (env : ConLeche.Env) (d : Nat) (u : ConLeche.Level) :
    ConLeche.ensureSortCore .verified false env d (.sort u) = .ok u := by
  simp [ConLeche.ensureSortCore, ConLeche.ensureSort, ConLeche.pureFns, ConLeche.whnf_sort]
  rfl

/-- **The completeness of con-leche's rules for conversion, at every level context of every NF-A
environment, is refuted**: at the
empty environment and a level context of one parameter it fails (con-leche's level comparison
exhausts its fuel on a level equal to the parameter), so a
derivation of completeness for level-polymorphic definitions cannot take it as a hypothesis. -/
theorem not_rulesCompleteSteps_nfa (p : ConLeche.Name) :
    ¬ ∀ {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (lps : LvCtx) (env : ConLeche.Env),
      NFAEnv E → (∀ lps, EnvCorr E B lps env) → RulesCompleteSteps E B lps env := fun h =>
  not_rulesCompleteSteps_param p
    (h (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [p]) ConLeche.Env.empty .nil
      envCorr_empty)

/-- **Witness of `ConLecheCompleteSteps`**, its three fields: `streamComplete` at the
empty stream (the pure run `PureRun.nil`; the cached checker accepts it), `sortComplete` at `Type`
(its inferred type `.sort 2` is a sort), `inferComplete` at `Prop : Type` (its inferred type
`.sort 1` translates to `Type`, `≡` to itself). -/
theorem conLecheCompleteSteps_witness :
    (ConLeche.PureRun List.nil List.nil ConLeche.Env.empty ConLeche.Env.empty ∧
      ConLeche.Cached.checkDecls .verified List.nil 0
        (List.nil : List ConLeche.Declaration).toArray = .ok ConLeche.Env.empty) ∧
    ((∀ lps, EnvCorr (Env.nil : Env .nil) (CBinds.empty .nil) lps ConLeche.Env.empty) ∧
      TrX (CBinds.empty .nil) (.ofNames List.nil) 0 0 (.sort (.succ .zero)) (.sort (.succ .zero))) ∧
    (NFAEnv (Env.nil : Env .nil) ∧ EnvWF (Env.nil : Env .nil) ∧
      (Env.nil : Env .nil)[(.nil : Ctx .nil 0 0 0)] ⊢ .sort (.succ .zero) typ ∧
      ∃ sa u, ConLeche.inferTypeCore .verified false ConLeche.Env.empty 0 (.sort (.succ .zero)) =
          .ok sa ∧ ConLeche.ensureSortCore .verified false ConLeche.Env.empty 0 sa = .ok u) ∧
    ((Env.nil : Env .nil)[(.nil : Ctx .nil 0 0 0)] ⊢ .sort .zero : .sort (.succ .zero) ∧
      ∃ (ta : CExpr) (T : Expr .nil 0 0) (l : Level 0),
        ConLeche.inferTypeCore .verified false ConLeche.Env.empty 0 (.sort .zero) = .ok ta ∧
        TrX (CBinds.empty .nil) (.ofNames List.nil) 0 0 ta T ∧
        (Env.nil : Env .nil)[(.nil : Ctx .nil 0 0 0)] ⊢ T ≡ .sort (.succ .zero) : .sort l) := by
  refine ⟨⟨.nil _, checkDecls_nil_empty _ _⟩, ⟨envCorr_empty, .sort le_rfl rfl⟩,
    ⟨.nil, .nil, ⟨_, Defeq.sortDF⟩, .sort (.succ (.succ .zero)), .succ (.succ .zero),
      inferTypeCore_sort _ _ _, ensureSortCore_sort _ _ _⟩,
    ⟨Defeq.sortDF, .sort (.succ .zero), .sort (.succ .zero), .succ (.succ .zero),
      inferTypeCore_sort _ _ _, .sort le_rfl rfl, Defeq.sortDF⟩⟩

/-- The environment after `x : Type := Prop`. -/
def envOne : ConLeche.Env :=
  ⟨.defnInfo ⟨cvOne.name, cvOne.levelParams, cvOne.type⟩ (.sort .zero) .opaque ::
    ConLeche.Env.empty.consts, ConLeche.Env.empty.tables⟩

/-- Con-leche's definition check accepts `x : Type := Prop` in the empty environment. -/
theorem checkDecl_cvOne :
    ConLeche.checkDecl .verified (ConLeche.pureOps .verified) List.nil ConLeche.Env.empty
      (.defnDecl cvOne (.sort .zero) .opaque) = .ok envOne := by
  simp only [ConLeche.checkDecl, ConLeche.checkDeclKind, ConLeche.checkConstantVal,
    ConLeche.checkDefnVal, ConLeche.pureOps, cvOne, inferTypeCore_sort, ensureSortCore_sort,
    isDefEqCore_self, except_ok_bind]
  rfl

/-- **An instance of `checkDecl_of_defnRun`**: the hypotheses (the name guards and the run
record) and the conclusion at `x : Type := Prop` in the empty environment. -/
theorem declComplete_witness :
    ConLeche.basisNamesOk (.defnDecl cvOne (.sort .zero) .opaque) = true ∧
    ConLeche.reduceOpNames.contains cvOne.name = false ∧ ConLeche.sorryAxNameAt cvOne.name = false ∧
    ConLeche.Semantics.DeclDefnRun ConLeche.Env.empty cvOne (.sort .zero) .opaque envOne ∧
    ConLeche.checkDecl .verified (ConLeche.pureOps .verified) List.nil ConLeche.Env.empty
      (.defnDecl cvOne (.sort .zero) .opaque) = .ok envOne :=
  ⟨rfl, by decide, by decide, ⟨cvOne.type, .sort .zero,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, _, inferTypeCore_sort _ _ _, ensureSortCore_sort _ _ _⟩,
      ConLeche.litShapeAt_of_check rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨_, inferTypeCore_sort _ _ _, isDefEqCore_self _ _ _⟩⟩, rfl,
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, checkDecl_cvOne⟩

/-! ## The restatement is false at a level beyond con-leche's fuel -/

theorem trL_succ (lps : LvCtx) (u : ConLeche.Level) :
    TrL lps (.succ u) = (TrL lps u).map .succ := rfl

/-- The level parameter `u`. -/
def lpU : ConLeche.Name := .str .anonymous "u"

/-- The definition `s.{u} : Sort (M + 1) := Sort u`, `M` the chain of `max` over `u` one deeper
than con-leche's fuel (con-leche's fixture `tests/e2e/level_fuel_sort`). -/
def cvFuel : ConLeche.ConstantVal :=
  ⟨.str .anonymous "s", [lpU], .sort (.succ (maxChain lpU (ConLeche.Level.defaultFuel + 1)))⟩

/-- **The restated statement is false** at a level beyond con-leche's fuel: the definition
`s.{u} : Sort (M + 1) := Sort u` over the empty stream passes every guard and translates to
`Sort u : Sort (u + 1)` (`M` translates to `u`), but an accepting run would
record `isDefEqCore (Sort (u + 1)) (Sort (M + 1)) = .ok true`, and that run is an error: the
level comparison is exhausted (`isEquiv_succ_maxChain`, `isDefEqCore_sort_none`). -/
theorem not_conLecheCompleteNFAGuardStatement : ¬ ConLecheCompleteNFAGuardStatement := by
  intro h
  have hl0 : (0 : Nat) < cvFuel.levelParams.length := by decide
  have htl : TrL (.ofNames [lpU]) (.succ (maxChain lpU (ConLeche.Level.defaultFuel + 1))) =
      some (.succ (.param ⟨0, hl0⟩)) := by
    rw [trL_succ, trL_maxChain, trL_param]
    rfl
  have hE : EnvWF ((Env.nil : Env .nil).snoc
      (.def (.sort (.succ (.param ⟨0, hl0⟩)) : Expr .nil cvFuel.levelParams.length 0)
        (.sort (.param ⟨0, hl0⟩)))) :=
    .snoc .nil (.def ⟨_, Defeq.sortDF⟩ Defeq.sortDF)
  obtain ⟨N', env', hrun⟩ := h List.nil 0 List.nil ConLeche.Env.empty (Env.nil : Env .nil)
    (CBinds.empty .nil) cvFuel (.sort (.param lpU)) .opaque (.sort (.succ (.param ⟨0, hl0⟩)))
    (.sort (.param ⟨0, hl0⟩))
    (checkDecls_nil_empty List.nil 0) (fun lps => envCorr_empty lps) (.def .nil) hE
    (.sort le_rfl htl) (.sort le_rfl (trL_param lpU)) rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl (ConLeche.litShapeAt_of_check (by decide))
  have hpr := checkDecls_pureRun hrun
  cases hpr with
  | cons hstep _ =>
    have hdr := (ConLeche.Semantics.checkDeclRun_of (Ind := fun _ _ _ => True) (fun _ => trivial)
      hstep).2
    obtain ⟨type', value', hcv, ⟨-, -, hvv, -, -, ⟨vtype, hinf, hdef⟩⟩, -⟩ := hdr
    obtain rfl : type' = cvFuel.type := hcv.2.2.2.2.1
    subst hvv
    rw [inferTypeCore_sort] at hinf
    cases hinf
    have hne : ConLeche.Level.succ (.param lpU) ≠
        .succ (maxChain lpU (ConLeche.Level.defaultFuel + 1)) := fun h' =>
      maxChain_succ_ne lpU ConLeche.Level.defaultFuel (ConLeche.Level.succ.inj h').symm
    exact isDefEqCore_sort_none hne (isEquiv_succ_maxChain lpU) true hdef

/-- **Termination of con-leche's conversion check is false** at a level context with a parameter:
over the empty environment, `Sort (u + 1)` and `Sort (M + 1)` (`M` the chain beyond the fuel) are a pair of the
bridge's image (both translate to `Sort (u + 1)`), and the run of `isDefEqCore` on them does not
answer (`isDefEqCore_sort_none`). Hence the restatement of termination at closed levels. -/
theorem not_conLecheTermNFAStatement : ¬ ConLecheTermNFAStatement := by
  intro h
  have hl0 : (0 : Nat) < [lpU].length := by decide
  have htl : TrL (.ofNames [lpU]) (.succ (maxChain lpU (ConLeche.Level.defaultFuel + 1))) =
      some (.succ (.param ⟨0, hl0⟩)) := by
    rw [trL_succ, trL_maxChain, trL_param]
    rfl
  have htu : TrL (.ofNames [lpU]) (.succ (.param lpU)) = some (.succ (.param ⟨0, hl0⟩)) := by
    rw [trL_succ, trL_param]
    rfl
  have htr₁ : TrX (CBinds.empty .nil) (.ofNames [lpU]) 0 0 (.sort (.succ (.param lpU)))
      (.sort (.succ (.param ⟨0, hl0⟩))) := .sort le_rfl htu
  have htr₂ : TrX (CBinds.empty .nil) (.ofNames [lpU]) 0 0
      (.sort (.succ (maxChain lpU (ConLeche.Level.defaultFuel + 1))))
      (.sort (.succ (.param ⟨0, hl0⟩))) := .sort le_rfl htl
  have hp : BridgePair (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [lpU])
      (.nil : Ctx .nil (LvCtx.ofNames [lpU]).ℓ 0 0) (fun _ => .bvar 0)
      (.sort (.succ (.param lpU))) (.sort (.succ (maxChain lpU (ConLeche.Level.defaultFuel + 1))))
      (.sort (.succ (.param ⟨0, hl0⟩))) (.sort (.succ (.param ⟨0, hl0⟩)))
      (.sort (.succ (.succ (.param ⟨0, hl0⟩)))) :=
    ⟨ctxOK_nil, htr₁.fvTys_zero _ 0, htr₂.fvTys_zero _ 0, htr₁, htr₂, Defeq.sortDF, Defeq.sortDF⟩
  obtain ⟨v, hv⟩ := (h (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [lpU])
    ConLeche.Env.empty .nil .nil (envCorr_empty _)).defeq hp
  have hne : ConLeche.Level.succ (.param lpU) ≠
      .succ (maxChain lpU (ConLeche.Level.defaultFuel + 1)) := fun h' =>
    maxChain_succ_ne lpU ConLeche.Level.defaultFuel (ConLeche.Level.succ.inj h').symm
  exact isDefEqCore_sort_none hne (isEquiv_succ_maxChain lpU) v hv

end NaturalModel.Norm
