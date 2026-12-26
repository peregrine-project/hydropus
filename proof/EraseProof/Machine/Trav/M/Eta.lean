import EraseProof.Machine.Trav.M.Assemble

/-!
# Saturating spines at `.machine`

The η-expansion of a short spine by `withAppEtaToMinArity`, then the continuation on the
saturated spine, for the specification of the traversal of expressions (`etaGoM_specX`,
`withAppEtaM_specX`), used by the steps of the
spines with a special head. The fragment test `Q` holds of free variables (`hQfv`).

Counterpart: none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- `visitAppArgs (j + 1) tf args`, from `visitExpr` at `j` (`ih`): the head applied to erasures of
the arguments, one by one. Reference: the `tApp` case of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem visitAppArgsM_listI {I : ErasureState → Prop} {X : Name → Prop} {j : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : ∀ e, ExprSpecMI E B view cfg decls I X Q j e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    {r tf : LBTerm} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hargs : ∀ a ∈ args, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (hrun : (visitAppArgs (m := PureM) (j + 1) tf args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ as' : List LBTerm, r = mkApps tf as' ∧ args.length = as'.length ∧
      (∀ (i : Nat) a a', args[i]? = some a → as'[i]? = some a' →
        ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ a a') ∧
      (∀ a' ∈ as', ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls a') ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  rw [visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun
  induction args generalizing tf st ps hI with
  | nil =>
    cases hrun
    exact ⟨[], rfl, rfl, by simp, by simp, .refl hok⟩
  | cons a l ihl =>
    rw [List.foldlM_cons, runPure_bind] at hrun
    obtain ⟨⟨⟨x, st₁⟩, ps₁⟩, hx, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [runPure_bind] at hx
    obtain ⟨⟨⟨ta, st₂⟩, ps₂⟩, ha, hx⟩ := OracleWhnf.ok_of_bind hx
    cases hx
    obtain ⟨hoa, hqa, a', hta, A, hA⟩ := hargs a (.head _)
    have ⟨hera, hdepsa, hgra⟩ := ih a hctx hsc hoa hqa hok hI hfX hta ⟨A, hA⟩ ha
    obtain ⟨as', rfl, hlen, hers, hdeps, hgr⟩ := ihl (tf := .app tf ta) (hctx.mono hgra.next)
      (fun b hb => hargs b (.tail _ hb)) hgra.inv (hK.grows hok hgra hI) hrun
    refine ⟨ta :: as', rfl, by simp [hlen], fun i b b' h1 h2 => ?_, fun b hb => ?_,
      hgra.trans hgr⟩
    · cases i with
      | zero => simp at h1 h2; subst h1 h2; exact hera
      | succ i => exact hers i b b' (by simpa using h1) (by simpa using h2)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ErasesDepsM.ext hgr.ext hdepsa
      · exact hdeps b hb

theorem visitAppArgsM_list {j : Nat} (ih : ∀ e, ExprSpecM E B view cfg decls Q j e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    {r tf : LBTerm} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hargs : ∀ a ∈ args, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hrun : (visitAppArgs (m := PureM) (j + 1) tf args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ as' : List LBTerm, r = mkApps tf as' ∧ args.length = as'.length ∧
      (∀ (i : Nat) a a', args[i]? = some a → as'[i]? = some a' →
        ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ a a') ∧
      (∀ a' ∈ as', ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls a') ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitAppArgsM_listI (I := fun _ => True) (X := fun _ => False) keepI_true (fun e => (ih e).toI) hctx
    (ScopeOK.toX hsc) hargs hok trivial (fixFree_false _) hrun

/-- A λ□ spine whose head and arguments have erased dependencies has erased dependencies. -/
theorem depsM_mkApps_intro {lenv : GlobalDeclarations} :
    ∀ {f : LBTerm} {as : List LBTerm}, ErasesDepsM E B (evalEnvOf view cfg decls) lenv f →
      (∀ a ∈ as, ErasesDepsM E B (evalEnvOf view cfg decls) lenv a) →
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv (mkApps f as)
  | _, [], hf, _ => hf
  | _, a :: as, hf, ha => depsM_mkApps_intro (as := as) (.app hf (ha a (.head _)))
      fun b hb => ha b (.tail _ hb)

/-- What the continuation `kont` of `withAppEtaToMinArity` at the arity `ar` does on the head
`c.{us}` and at least `ar` translated, typed arguments, from a state with the state invariant and the
property `I` (which `withAppEtaToMinArity` does not change), on a spine that translates to a typed
term: a successful run erases the spine, with erased dependencies, `Grows` within the scope, and
returns a closed term. -/
def SatSpecM (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (Q : Lean.Expr → Prop) (ar : Nat) (c : Name) (us : List Level)
    (I : ErasureState → Prop) (kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃S : Name → Prop⦄ ⦃st st' : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps ps' : PureState⦄ ⦃r : LBTerm⦄
    ⦃as : List Lean.Expr⦄,
    CtxOK E B lps Γ Δ cfg tc ps → ScopeOK view cfg decls S →
    (∀ a ∈ as, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
    ar ≤ as.length → StateOKM E B (evalEnvOf view cfg decls) st → I st →
    (∃ t U, TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t ∧ E[Γ] ⊢ t : U) →
    (kont (.const c us) as.toArray).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ closedn 0 r = true

/-- `SatSpecM` in contexts whose fix variables avoid `X`. -/
def SatSpecMX (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (Q : Lean.Expr → Prop) (ar : Nat) (c : Name) (us : List Level)
    (I : ErasureState → Prop) (X : Name → Prop) (kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃S : Name → Prop⦄ ⦃st st' : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps ps' : PureState⦄ ⦃r : LBTerm⦄
    ⦃as : List Lean.Expr⦄,
    CtxOK E B lps Γ Δ cfg tc ps → ScopeOKX view cfg decls X S →
    (∀ a ∈ as, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
    ar ≤ as.length → StateOKM E B (evalEnvOf view cfg decls) st → I st → FixFree X tc →
    (∃ t U, TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t ∧ E[Γ] ⊢ t : U) →
    (kont (.const c us) as.toArray).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ closedn 0 r = true

theorem SatSpecM.toX {ar : Nat} {c : Name} {us : List Level} {I : ErasureState → Prop}
    {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (h : SatSpecM E B view cfg decls Q ar c us I kont) :
    SatSpecMX E B view cfg decls Q ar c us I (fun _ => False) kont :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hctx hsc hargs hle hok hI _ ht hrun =>
    h hctx (ScopeOKX.toOK hsc) hargs hle hok hI ht hrun

/-- The η-expansion loop of `withAppEtaToMinArity` at the arity `ar` on a spine `c.{us} as` whose
type `T` has `m` leading `Π`s left before the arity, given what the continuation does on a
saturated spine: the result erases the η-expansion `lamsOf m T (etaBody c us as m)`,
under binders named as `T`'s (`EvalEnv.etaSpine?`), and is closed. Reference: none (MetaRocq
η-expands in λ□, `MR E/EEtaExpanded.v`). -/
theorem etaGoM_specX (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x)) {ar : Nat} {c : Name} {us : List Level}
    {I : ErasureState → Prop} {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    {X : Name → Prop} (hk : SatSpecMX E B view cfg decls Q ar c us I X kont) :
    ∀ (m fuel : Nat) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx}
      {ps ps' : PureState} {r : LBTerm} {T : Lean.Expr} {T' : Metalean.Expr ζ lps.length n}
      {as : List Lean.Expr},
      CtxOK E B lps Γ Δ cfg tc ps → ScopeOKX view cfg decls X S →
      (∀ a ∈ as, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
      (ar = as.length + m ∨ (m = 0 ∧ ar ≤ as.length)) →
      (∃ body, peelForalls m T = some body) → TrM E B lps Γ Δ T T' → E[Γ] ⊢ T' typ →
      StateOKM E B (evalEnvOf view cfg decls) st → I st → FixFree X tc →
      (∃ t, TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t ∧ E[Γ] ⊢ t : T') →
      (withAppEtaToMinArity.go (m := PureM) ar kont fuel T (.const c us) as.toArray).runPure
        st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
      ∀ w, lamsOf m T (etaBody c us as m) = some w →
        ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ w r ∧
          ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
          GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ closedn 0 r = true := by
  intro m
  induction m with
  | zero =>
    intro fuel lps n Γ Δ S st st' tc ps ps' r T T' as hctx hsc hargs hlen _ _ _ hok hI hfX hsp hrun w hw
    cases fuel with
    | zero => rw [withAppEtaToMinArity.go] at hrun; cases hrun
    | succ fuel =>
    rw [withAppEtaToMinArity.go, ite_eq_left (show as.toArray.size ≥ ar by simp; omega)] at hrun
    cases hw
    have hw : etaBody c us as 0 = mkAppN (.const c us) as.toArray := by
      simp [etaBody, liftLooseBVars'_zero]
    rw [hw]
    obtain ⟨t, ht, htT⟩ := hsp
    exact hk hctx hsc hargs (by omega) hok hI hfX ⟨t, T', ht, htT⟩ hrun
  | succ m ihm =>
    intro fuel lps n Γ Δ S st st' tc ps ps' r T T' as hctx hsc hargs hlen hpk hT hT' hok hI hfX hsp hrun
      w hw
    cases fuel with
    | zero => rw [withAppEtaToMinArity.go] at hrun; cases hrun
    | succ fuel =>
    rw [withAppEtaToMinArity.go, ite_eq_right (by simp; omega)] at hrun
    obtain ⟨body, hpk⟩ := hpk
    obtain ⟨nm, d, b, bi, rfl, hpb⟩ := OracleInfer.peelForalls_succ hpk
    obtain ⟨d', b', rfl, hd, hb⟩ := SrcDefeq.trM_forallE_inv hT
    obtain ⟨lT, hlT⟩ := hT'
    obtain ⟨hd', hb'⟩ := Metalean.Defeq.forallE_inv hlT
    simp only [forallMonocular, Lean.Expr.isForall, ite_true, withLocalDecl] at hrun
    rw [runPure_bind, show (pure (Lean.Expr.forallE nm d b bi) : EraseT PureM Lean.Expr).runPure st tc
      ⟨decls, view⟩ ps = .ok ((.forallE nm d b bi, st), ps) from rfl, ok_bind'] at hrun
    dsimp only at hrun
    rw [runPure_bind, fresh_run, ok_bind'] at hrun
    dsimp only at hrun
    rw [runPure_withReader, runPure_bind] at hrun
    obtain ⟨⟨⟨r₀, st₁⟩, ps₁⟩, hgo, hrun⟩ := OracleWhnf.ok_of_bind hrun
    dsimp only at hrun
    rw [mkLambda_run (l := ⟨pureFVar ps.next, nm, d, none⟩) rfl rfl] at hrun
    cases hrun
    have hxΔ : Δ.findF (pureFVar ps.next) = none := hctx.freshNext
    have hctx' := hctx.pushFVar (nm := nm) hd hd' (tc.lctx.mkLocalDecl (pureFVar ps.next) nm d bi)
    have hΓ' : E[Γ.snoc d'] ⊢ ok := hctx'.wf
    have hargs' : ∀ a ∈ as ++ [.fvar (pureFVar ps.next)], (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧
        Q a ∧
        ∃ a', TrM E B lps (Γ.snoc d') (Δ.pushLam (some (pureFVar ps.next))) a a' ∧
          ∃ A, E[Γ.snoc d'] ⊢ a' : A := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨h1, h2, a', hta, A, hA⟩ := hargs a ha
        exact ⟨h1, h2, a'.wk, TrM.weakFV hxΔ hta, A.wk, hA.wk d'⟩
      · rw [List.mem_singleton] at ha
        subst ha
        refine ⟨fun _ _ h => h.elim, hQfv _, .var (Fin.last n),
          .fvar ?_, _, hΓ'.var (Fin.last n)⟩
        simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote]
    simp only [lamsOf, Option.map_eq_some_iff] at hw
    obtain ⟨w₁, hw₁, rfl⟩ := hw
    have hw' := lamsOf_inst (.fvar (pureFVar ps.next)) m b _ w₁ 0 hw₁
    rw [Nat.zero_add, etaBody_inst] at hw'
    rw [show Backend.instantiate1 PureM b (.fvar (pureFVar ps.next)) =
      b.instantiate1' (.fvar (pureFVar ps.next)) from rfl, List.push_toArray] at hgo
    -- the spine applied to the new variable translates to a term typed at the codomain
    have hsp' : ∃ t₁, TrM E B lps (Γ.snoc d') (Δ.pushLam (some (pureFVar ps.next)))
        (mkAppN (.const c us) (as ++ [Lean.Expr.fvar (pureFVar ps.next)]).toArray) t₁ ∧
        E[Γ.snoc d'] ⊢ t₁ : b' := by
      obtain ⟨t, ht, htT⟩ := hsp
      have hvar : TrM E B lps (Γ.snoc d') (Δ.pushLam (some (pureFVar ps.next)))
          (.fvar (pureFVar ps.next)) (.var (Fin.last n)) :=
        .fvar (by simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote])
      obtain ⟨t₁, ht₁, hred⟩ := TrM.apps (TrM.weakFV hxΔ ht) (.cons hvar .nil)
      have happ := app_var_typed htT hΓ'
      have hd₁ := Metalean.WHRedS.defeq hG.wf hΓ' hred (by simpa using happ)
      refine ⟨t₁, ?_, hd₁.right⟩
      rw [SrcDefeq.mkAppN_snoc]
      exact ht₁
    obtain ⟨her, hdeps, hgr, hcl⟩ := ihm fuel hctx' hsc hargs' (by
        rcases hlen with h | ⟨h, -⟩
        · left; simp only [List.length_append, List.length_singleton]; omega
        · omega)
      ⟨_, OracleInfer.peelForalls_inst _ m b body 0 hpb⟩ (TrM.inst_fvar hxΔ hb) hb' hok hI hfX hsp' hgo _
      hw'
    have hfvΔ : ∀ {e : Lean.Expr}, FVarsIn (fun y => (Δ.findF y).isSome) e →
        FVarsIn (· ≠ pureFVar ps.next) e :=
      fun h => fvarsIn_mono (fun y hy hyx => by subst hyx; simp [hxΔ] at hy) h
    have hfv : FVarsIn (· ≠ pureFVar ps.next) w₁ :=
      fvarsIn_lamsOf hw₁ (hfvΔ (TrM.fvarsIn hT).2) (fvarsIn_etaBody fun a ha => by
        obtain ⟨-, -, a', hta, -⟩ := hargs a ha
        exact hfvΔ (TrM.fvarsIn hta))
    exact ⟨.lam hd hd' (ErasesM.abstract hG.prog hG.sub hxΔ hfv hcl her),
      .lambda (ErasesDepsM.toBvar hdeps 0),
      ⟨hgr.inv, hgr.ext, Nat.le_trans (Nat.le_succ _) hgr.next, hgr.scope⟩,
      closedn_toBvar _ r₀ 0 hcl⟩

/-- `withAppEtaToMinArity f e ar kont` at the pure backend, on a translated, typed spine `e` of
`c.{us}` whose arity (`specialArity`) is `ar` and whose declared type is a `Π`-telescope of `ar`
binders, given what `kont` does on a saturated spine: with fewer than `ar` arguments
the result erases the η-expansion (`ErasesM.eta`, `EvalEnv.etaSpine?`), otherwise `kont`'s result
erases `e`. Reference: none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`). -/
theorem withAppEtaM_specX (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x)) {ar f : Nat} {c : Name}
    {us : List Level} {ci : ConstantInfo} {body : Lean.Expr}
    {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (hci : findDecl decls c = some ci) (hsa : specialArity (evalEnvOf view cfg decls) c = some ar)
    {I : ErasureState → Prop}
    (hpk : peelForalls ar ci.type = some body) {X : Name → Prop}
    (hk : SatSpecMX E B view cfg decls Q ar c us I X kont)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr} (hfn : e.getAppFn = .const c us)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (withAppEtaToMinArity (m := PureM) f e ar kont).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  have hA : (e.withApp fun _ as => as) = (spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN (.const c us) (spineArgs e).toArray = e := by rw [← hfn]; exact mkAppN_spine e
  rw [withAppEtaToMinArity, runPure_read_bind, runPure_read_bind, runPure_bind,
    inferType_runPure] at hrun
  rcases hinf : Pure.inferType ⟨decls⟩ oracleFuel tc.locals List.nil e with err | T
  · rw [hinf] at hrun; cases hrun
  rw [hinf, show Except.map (fun T => ((T, st), ps)) (Except.ok T : Except EraseError Lean.Expr) =
    Except.ok ((T, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [withApp_eq, hfn, hA] at hrun
  obtain ⟨T', hTT', htT'⟩ :=
    Pure.inferType_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hinf
  have hT'typ : E[Γ] ⊢ T' typ := htT'.regular
  have hpkI := OracleInfer.peelForalls_instLevels ci.levelParams us _ _ _ hpk
  have hfc : findConst decls c = some ci := hci
  have hinf' := hinf
  rw [← hsp] at hinf'
  by_cases hlt : (spineArgs e).length < ar
  · have hc'' : ∀ ci', findConst decls c = some ci' → us.length = ci'.levelParams.length →
        peelForalls ar (Pure.instLevels ci'.levelParams us ci'.type) =
          some (Pure.instLevels ci.levelParams us body) := by
      intro ci' hci' _
      rw [hfc] at hci'
      cases hci'
      exact hpkI
    have hpT := OracleInfer.spine_type hc'' (spineArgs e) (by omega) hinf'
    have hpiT := spine_piInst hfc hpkI (spineArgs e) (by omega) hinf'
    obtain ⟨w, hw⟩ := lamsOf_some _ T (etaBody c us (spineArgs e) (ar - (spineArgs e).length)) hpT
    obtain ⟨her, hdeps, hgr, -⟩ := etaGoM_specX hG hQfv hk _ f hctx hsc hargs
      (.inl (by omega)) ⟨_, hpT⟩ hTT' hT'typ hok hI hfX ⟨t, by rw [hsp]; exact he, htT'⟩ hrun w hw
    refine ⟨?_, hdeps, hgr⟩
    have hη : (evalEnvOf view cfg decls).etaSpine? c us (spineArgs e) = some w := by
      unfold EvalEnv.etaSpine?
      rw [show findDecl (evalEnvOf view cfg decls).decls c = some ci from hci, hsa]
      simp only [ite_eq_left hlt]
      rw [hpiT]
      exact hw
    rw [← hsp]
    exact .eta hη her
  · obtain ⟨her, hdeps, hgr, -⟩ := etaGoM_specX hG hQfv hk 0 f hctx hsc hargs
      (.inr ⟨rfl, by omega⟩) ⟨T, rfl⟩ hTT' hT'typ hok hI hfX ⟨t, by rw [hsp]; exact he, htT'⟩ hrun _ rfl
    refine ⟨?_, hdeps, hgr⟩
    have hw : etaBody c us (spineArgs e) 0 = e := by
      simp only [etaBody, liftLooseBVars'_zero, List.map_id', List.range_zero, List.reverse_nil,
        List.map_nil, List.append_nil]
      exact hsp
    rw [hw] at her
    exact her

/-! ### Without the fix-variable premise -/

theorem etaGoM_spec (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x)) {ar : Nat} {c : Name} {us : List Level}
    {I : ErasureState → Prop} {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (hk : SatSpecM E B view cfg decls Q ar c us I kont) :
    ∀ (m fuel : Nat) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx}
      {ps ps' : PureState} {r : LBTerm} {T : Lean.Expr} {T' : Metalean.Expr ζ lps.length n}
      {as : List Lean.Expr},
      CtxOK E B lps Γ Δ cfg tc ps → ScopeOK view cfg decls S →
      (∀ a ∈ as, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
      (ar = as.length + m ∨ (m = 0 ∧ ar ≤ as.length)) →
      (∃ body, peelForalls m T = some body) → TrM E B lps Γ Δ T T' → E[Γ] ⊢ T' typ →
      StateOKM E B (evalEnvOf view cfg decls) st → I st →
      (∃ t, TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t ∧ E[Γ] ⊢ t : T') →
      (withAppEtaToMinArity.go (m := PureM) ar kont fuel T (.const c us) as.toArray).runPure
        st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
      ∀ w, lamsOf m T (etaBody c us as m) = some w →
        ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ w r ∧
          ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
          GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ closedn 0 r = true := by
  intro m fuel lps n Γ Δ S st st' tc ps ps' r T T' as hctx hsc hargs hlen hpk hT hT' hok hI hsp hrun
  exact etaGoM_specX (X := fun _ => False) hG hQfv hk.toX m fuel hctx (ScopeOK.toX hsc) hargs hlen hpk hT hT' hok hI
    (fixFree_false _) hsp hrun

theorem withAppEtaM_spec (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x)) {ar f : Nat} {c : Name}
    {us : List Level} {ci : ConstantInfo} {body : Lean.Expr}
    {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (hci : findDecl decls c = some ci) (hsa : specialArity (evalEnvOf view cfg decls) c = some ar)
    {I : ErasureState → Prop}
    (hpk : peelForalls ar ci.type = some body) (hk : SatSpecM E B view cfg decls Q ar c us I kont)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr} (hfn : e.getAppFn = .const c us)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (withAppEtaToMinArity (m := PureM) f e ar kont).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  withAppEtaM_specX (X := fun _ => False) hG hQfv hci hsa hpk hk.toX hfn hctx (ScopeOK.toX hsc) hargs hok hI
    (fixFree_false _) he ht hrun

end

end EraseProof.Machine.Trav.M
