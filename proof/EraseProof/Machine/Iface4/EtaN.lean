import EraseProof.Machine.Iface4.AppN
import EraseProof.Machine.Trav.M.Eta

/-!
# The η-expansion of special spines over `StateOKMX`

A step of the port of `.machine` induction to the invariant with the exception for
`Nat.rec` (`StateOKMX`) and the corrected relations (A3, A8, A12, A13):

* `SatSpecN`: `SatSpecMX` over `StateOKMX`, without the scope: what the continuation
  of `withAppEtaToMinArity` does on a saturated spine;
* `etaGoN_spec`, `withAppEtaN_spec`: `etaGoM_specX`, `withAppEtaM_specX`: below the
  arity, the result erases the η-expansion (`ErasesMR.eta`), otherwise the continuation's.

Counterpart: none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **The continuation on a saturated spine, over `StateOKMX`** (`SatSpecMX` at the
corrected relation, without the scope): on a spine of `c.{us}` with at least `ar` arguments of
`Q`, translated and typed, from a state with `StateOKMX`, a successful run of the continuation
erases the spine, with erased dependencies, keeps `StateOKMX`, extends the λ□ environment, does
not decrease the counter and returns a closed term. Counterpart: none. -/
def SatSpecN (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (Q : Lean.Expr → Prop) (ar : Nat) (c : Name) (us : List Level)
    (kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃st st' : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps ps' : PureState⦄ ⦃r : LBTerm⦄
    ⦃as : List Lean.Expr⦄,
    CtxOK E B lps Γ Δ cfg tc ps →
    (∀ a ∈ as, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
    ar ≤ as.length → StateOKMX E B (evalEnvOf view cfg decls) st →
    (∃ t U, TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t ∧ E[Γ] ⊢ t : U) →
    (kont (.const c us) as.toArray).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ closedn 0 r = true

/-- **The η-expansion loop over `StateOKMX`** (`etaGoM_specX` at the corrected
relation, without the scope). Counterpart: none. -/
theorem etaGoN_spec (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x)) {ar : Nat}
    {c : Name} {us : List Level} {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (hk : SatSpecN E B view cfg decls Q ar c us kont) :
    ∀ (m fuel : Nat) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
      {ps ps' : PureState} {r : LBTerm} {T : Lean.Expr} {T' : Metalean.Expr ζ lps.length n}
      {as : List Lean.Expr},
      CtxOK E B lps Γ Δ cfg tc ps →
      (∀ a ∈ as, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
      (ar = as.length + m ∨ (m = 0 ∧ ar ≤ as.length)) →
      (∃ body, peelForalls m T = some body) → TrM E B lps Γ Δ T T' → E[Γ] ⊢ T' typ →
      StateOKMX E B (evalEnvOf view cfg decls) st →
      (∃ t, TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t ∧ E[Γ] ⊢ t : T') →
      (withAppEtaToMinArity.go (m := PureM) ar kont fuel T (.const c us) as.toArray).runPure
        st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
      ∀ w, lamsOf m T (etaBody c us as m) = some w →
        ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ w r ∧
          ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
          StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
          ps.next ≤ ps'.next ∧ closedn 0 r = true := by
  intro m
  induction m with
  | zero =>
    intro fuel lps n Γ Δ st st' tc ps ps' r T T' as hctx hargs hlen _ _ _ hok hsp hrun w hw
    cases fuel with
    | zero => rw [withAppEtaToMinArity.go] at hrun; cases hrun
    | succ fuel =>
    rw [withAppEtaToMinArity.go, ite_eq_left (show as.toArray.size ≥ ar by simp; omega)] at hrun
    cases hw
    have hw : etaBody c us as 0 = mkAppN (.const c us) as.toArray := by
      simp [etaBody, liftLooseBVars'_zero]
    rw [hw]
    obtain ⟨t, ht, htT⟩ := hsp
    exact hk hctx hargs (by omega) hok ⟨t, T', ht, htT⟩ hrun
  | succ m ihm =>
    intro fuel lps n Γ Δ st st' tc ps ps' r T T' as hctx hargs hlen hpk hT hT' hok hsp hrun w hw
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
    have hargs' : ∀ a ∈ as ++ [.fvar (pureFVar ps.next)], Q a ∧
        ∃ a', TrM E B lps (Γ.snoc d') (Δ.pushLam (some (pureFVar ps.next))) a a' ∧
          ∃ A, E[Γ.snoc d'] ⊢ a' : A := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨h2, a', hta, A, hA⟩ := hargs a ha
        exact ⟨h2, a'.wk, TrM.weakFV hxΔ hta, A.wk, hA.wk d'⟩
      · rw [List.mem_singleton] at ha
        subst ha
        refine ⟨hQfv _, .var (Fin.last n),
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
    obtain ⟨her, hdeps, hok', hx', hn', hcl⟩ := ihm fuel hctx' hargs' (by
        rcases hlen with h | ⟨h, -⟩
        · left; simp only [List.length_append, List.length_singleton]; omega
        · omega)
      ⟨_, OracleInfer.peelForalls_inst _ m b body 0 hpb⟩ (TrM.inst_fvar hxΔ hb) hb' hok hsp' hgo _
      hw'
    have hfvΔ : ∀ {e : Lean.Expr}, FVarsIn (fun y => (Δ.findF y).isSome) e →
        FVarsIn (· ≠ pureFVar ps.next) e :=
      fun h => fvarsIn_mono (fun y hy hyx => by subst hyx; simp [hxΔ] at hy) h
    have hfv : FVarsIn (· ≠ pureFVar ps.next) w₁ :=
      fvarsIn_lamsOf hw₁ (hfvΔ (TrM.fvarsIn hT).2) (fvarsIn_etaBody fun a ha => by
        obtain ⟨-, a', hta, -⟩ := hargs a ha
        exact hfvΔ (TrM.fvarsIn hta))
    exact ⟨.lam hd hd' (ErasesMR.abstract hG.prog hG.sub hxΔ hfv hcl her),
      .lambda (ErasesDepsMR.toBvar hdeps 0), hok', hx', Nat.le_trans (Nat.le_succ _) hn',
      closedn_toBvar _ r₀ 0 hcl⟩

/-- **`withAppEtaToMinArity` over `StateOKMX`** (`withAppEtaM_specX` at the
corrected relation, without the scope): `withAppEtaToMinArity f e ar kont` on a translated, typed
spine `e` of
`c.{us}` whose arity (`specialArity`) is `ar` and whose declared type is a `Π`-telescope of `ar`
binders, given what `kont` does on a saturated spine (`SatSpec`): with fewer than `ar` arguments
the result erases the η-expansion (`Erases.eta`, `EvalEnv.etaSpine?`), otherwise `kont`'s result
erases `e`. Reference: none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`). -/
theorem withAppEtaN_spec (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    {ar f : Nat} {c : Name}
    {us : List Level} {ci : ConstantInfo} {body : Lean.Expr}
    {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (hci : findDecl decls c = some ci) (hsa : specialArity (evalEnvOf view cfg decls) c = some ar)
    (hpk : peelForalls ar ci.type = some body)
    (hk : SatSpecN E B view cfg decls Q ar c us kont)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr} (hfn : e.getAppFn = .const c us)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hargs : ∀ a ∈ Steps.spineArgs e, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (withAppEtaToMinArity (m := PureM) f e ar kont).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hA : (e.withApp fun _ as => as) = (Steps.spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by rw [← hfn]; exact mkAppN_spine e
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
  by_cases hlt : (Steps.spineArgs e).length < ar
  · have hc'' : ∀ ci', findConst decls c = some ci' → us.length = ci'.levelParams.length →
        peelForalls ar (Pure.instLevels ci'.levelParams us ci'.type) =
          some (Pure.instLevels ci.levelParams us body) := by
      intro ci' hci' _
      rw [hfc] at hci'
      cases hci'
      exact hpkI
    have hpT := OracleInfer.spine_type hc'' (Steps.spineArgs e) (by omega) hinf'
    have hpiT := spine_piInst hfc hpkI (Steps.spineArgs e) (by omega) hinf'
    obtain ⟨w, hw⟩ := lamsOf_some _ T (etaBody c us (Steps.spineArgs e) (ar - (Steps.spineArgs e).length)) hpT
    obtain ⟨her, hdeps, hok', hx', hn', -⟩ := etaGoN_spec hG hQfv hk _ f hctx hargs
      (.inl (by omega)) ⟨_, hpT⟩ hTT' hT'typ hok ⟨t, by rw [hsp]; exact he, htT'⟩ hrun w hw
    refine ⟨?_, hdeps, hok', hx', hn'⟩
    have hη : (evalEnvOf view cfg decls).etaSpine? c us (Steps.spineArgs e) = some w := by
      unfold EvalEnv.etaSpine?
      rw [show findDecl (evalEnvOf view cfg decls).decls c = some ci from hci, hsa]
      simp only [ite_eq_left hlt]
      rw [hpiT]
      exact hw
    rw [← hsp]
    exact .eta hη her
  · obtain ⟨her, hdeps, hok', hx', hn', -⟩ := etaGoN_spec hG hQfv hk 0 f hctx hargs
      (.inr ⟨rfl, by omega⟩) ⟨T, rfl⟩ hTT' hT'typ hok ⟨t, by rw [hsp]; exact he, htT'⟩ hrun _ rfl
    refine ⟨?_, hdeps, hok', hx', hn'⟩
    have hw : etaBody c us (Steps.spineArgs e) 0 = e := by
      simp only [etaBody, liftLooseBVars'_zero, List.map_id', List.range_zero, List.reverse_nil,
        List.map_nil, List.append_nil]
      exact hsp
    rw [hw] at her
    exact her

end

end EraseProof.Machine.Iface4
