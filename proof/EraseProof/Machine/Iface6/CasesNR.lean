import EraseProof.Machine.Iface6.StepsN
import EraseProof.Machine.Iface14.FvCl

/-!
# The `casesOn` step from the saturated spines

A `casesOn` spine is saturated when it has at least the arity of the `casesOn` many arguments.
`CasesSatSpecNR` states that a successful run of `visitCases` on a saturated spine returns an
erasure of the spine. `CasesSatSpecI` is the same statement with an arbitrary property `I` of the
context and the arguments in place of the fragment `Q`.

* `goNPR_specI`: the η-expansion of an unsaturated spine, when `I` is kept by a new λ-bound
  variable as additional argument.
* `casesNPR_step_of_satI`, `casesNPR_step_of_sat`: `ExprSpecNR` at a spine with a recognized
  `casesOn` as head, from the specification of the saturated spines.

Counterpart: the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas TravFrame StepsCases Machine

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- `FixUs` of an application to a free variable: the variable has no constant occurrence. -/
theorem FixUs.app_fvar {tc : TravCtx} {lps : List Name} {f : Lean.Expr} {x : FVarId}
    (h : FixUs tc lps f) : FixUs tc lps (.app f (.fvar x)) :=
  fun d us y ho hy => ho.elim (fun ho => h d us y ho hy) (fun ho => by simp [OccursAt] at ho)

/-- **The saturated `casesOn` spines at the restricted hypothesis**: on a
saturated spine of `Q` at a context with
`FixUs` and a state with `R`, a successful run of `visitCases` erases the spine. Counterpart: the
`tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
def CasesSatSpecNR (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (Q : Lean.Expr → Prop)
    (R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop) (j : Nat) (c : Name)
    (ci : CasesInfo) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃us : List Level⦄ ⦃as : List Lean.Expr⦄ ⦃t : Metalean.Expr ζ lps.length n⦄
    ⦃st : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps : PureState⦄ ⦃r : LBTerm⦄ ⦃st' : ErasureState⦄
    ⦃ps' : PureState⦄,
    CtxOK E B lps Γ Δ cfg tc ps →
    Q (mkAppN (.const c us) as.toArray) → FixUs tc lps (mkAppN (.const c us) as.toArray) →
    StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
    TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t → (∃ T, E[Γ] ⊢ t : T) →
    ci.arity ≤ as.length →
    (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps') →
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next

/-- **The saturated `casesOn` spines at an invariant of the spine and the context**:
`CasesSatSpecNR` with a property `I` of the translation context, the levels and the arguments in place
of the fragment at the spine. Counterpart: the `tCase` case of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
def CasesSatSpecI (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo)
    (I : (ℓ n : Nat) → MLCtx ζ ℓ n → List Level → List Lean.Expr → Prop)
    (R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop) (j : Nat) (c : Name)
    (ci : CasesInfo) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃us : List Level⦄ ⦃as : List Lean.Expr⦄ ⦃t : Metalean.Expr ζ lps.length n⦄
    ⦃st : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps : PureState⦄ ⦃r : LBTerm⦄ ⦃st' : ErasureState⦄
    ⦃ps' : PureState⦄,
    CtxOK E B lps Γ Δ cfg tc ps →
    I lps.length n Δ us as → FixUs tc lps (mkAppN (.const c us) as.toArray) →
    StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
    TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t → (∃ T, E[Γ] ⊢ t : T) →
    ci.arity ≤ as.length →
    (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps') →
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next

/-- `CasesSatSpecNR` is `CasesSatSpecI` at "the spine is in the fragment". Counterpart: none. -/
theorem CasesSatSpecNR.toI {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    {j : Nat} {c : Name} {ci : CasesInfo} (h : CasesSatSpecNR E B view cfg decls Q R j c ci) :
    CasesSatSpecI E B view cfg decls (fun _ _ _ us as => Q (mkAppN (.const c us) as.toArray)) R j c ci :=
  h

/-- **The `casesOn` η-expansion at an invariant**: let `I` be a property of the context and the
arguments that is kept by the new λ-bound variable (`hIeta`). A successful run of the η-expansion
returns an erasure of the η-expanded spine when arguments are missing, and of the spine itself when
it is saturated. Counterpart: none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`). -/
theorem goNPR_specI {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    {I : (ℓ n : Nat) → MLCtx ζ ℓ n → List Level → List Lean.Expr → Prop}
    (hG : CoreEnvM E B P decls view cfg) {c : Name} {us : List Level}
    (hIeta : ∀ {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {as : List Lean.Expr} {x : FVarId}, Δ.findF x = none →
      I ℓ n Δ us as → I ℓ (n + 1) (Δ.pushLam (some x)) us (as ++ [.fvar x])) {j : Nat}
    {ci : CasesInfo} {ci₀ : ConstantInfo} (hsat : CasesSatSpecI E B view cfg decls I R j c ci)
    (hd : findDecl decls c = some ci₀)
    (hspec : specialArity (evalEnvOf view cfg decls) c = some ci.arity)
    (hsp : ∀ b, B c = some b → b.isSpecial = false) :
    ∀ (f : Nat) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {as : List Lean.Expr} {T : Lean.Expr}
      {t : Metalean.Expr ζ lps.length n} {st : ErasureState} {tc : TravCtx} {ps : PureState}
      {r : LBTerm} {st' : ErasureState} {ps' : PureState},
      CtxOK E B lps Γ Δ cfg tc ps →
      I lps.length n Δ us as → FixUs tc lps (mkAppN (.const c us) as.toArray) →
      StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
      TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t → (∃ U, E[Γ] ⊢ t : U) →
      (as.length < ci.arity → piInst as (Pure.instLevels ci₀.levelParams us ci₀.type) = some T ∧
        ci.arity - as.length ≤ forallArity T ∧ ∃ T', TrM E B lps Γ Δ T T' ∧ E[Γ] ⊢ t : T') →
      (withAppEtaToMinArity.go (m := PureM) ci.arity
        (fun _ args => visitCases (m := PureM) j ci args) f T (.const c us) as.toArray).runPure
          st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
      (as.length < ci.arity → ∃ e', (evalEnvOf view cfg decls).etaSpine? c us as = some e' ∧
        ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e' r) ∧
      (ci.arity ≤ as.length →
        ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r) ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hns : ∀ as : List Lean.Expr, ¬ SpecialHead B (mkAppN (.const c us) as.toArray) := by
    rintro as ⟨c', us', b, hc', hb, hs⟩
    rw [SrcDefeq.getAppFn_mkAppN_const] at hc'
    cases hc'
    rw [hsp b hb] at hs
    cases hs
  intro f
  induction f with
  | zero =>
    intro lps n Γ Δ as T t st tc ps r st' ps' _ _ _ _ _ _ _ _ hrun
    rw [withAppEtaToMinArity.go] at hrun
    cases hrun
  | succ f ih =>
    intro lps n Γ Δ as T t st tc ps r st' ps' hctx hq hfu hok hR he ht0 hshape hrun
    rw [withAppEtaToMinArity.go] at hrun
    split at hrun
    · rename_i hge
      simp only [List.size_toArray, ge_iff_le] at hge
      obtain ⟨h1, h2, h3, h4, h5⟩ := hsat hctx hq hfu hok hR he ht0 hge hrun
      exact ⟨fun h => absurd hge (by omega), fun _ => h1, h2, h3, h4, h5⟩
    · rename_i hge
      simp only [List.size_toArray, ge_iff_le, Nat.not_le] at hge
      obtain ⟨hpi, hTa, htyp⟩ := hshape hge
      obtain ⟨x, A, b, bi, b₀, rfl, heta⟩ := etaSpine?_cases (σ := evalEnvOf view cfg decls)
        (us := us) hd hspec hge hpi hTa
      rw [forallMonocular_run, runPure_bind] at hrun
      obtain ⟨⟨⟨r₁, st₁⟩, ps₁⟩, hgo, hrun⟩ := OracleWhnf.ok_of_bind hrun
      dsimp only at hrun
      rw [mkLambda_run (l := ⟨pureFVar ps.next, x, A, none⟩) rfl rfl] at hrun
      cases hrun
      obtain ⟨T', hTT', htT'⟩ := htyp
      obtain ⟨A₁, B₁, rfl, hA, hb⟩ := SrcDefeq.trM_forallE_inv hTT'
      obtain ⟨_, hTs⟩ := htT'.regular
      have hA₁ : E[Γ] ⊢ A₁ typ := (Metalean.Defeq.forallE_inv hTs).1
      have hxΔ := hctx.freshNext
      have hctx' := hctx.pushFVar (nm := x) hA hA₁ (tc.lctx.mkLocalDecl (pureFVar ps.next) x A bi)
      have harr : as.toArray.push (Lean.Expr.fvar (pureFVar ps.next)) =
          (as ++ [Lean.Expr.fvar (pureFVar ps.next)]).toArray := by simp
      rw [harr] at hgo
      have hsnoc := SrcDefeq.mkAppN_snoc c us as (Lean.Expr.fvar (pureFVar ps.next))
      have he' : TrM E B lps (Γ.snoc A₁) (Δ.pushLam (some (pureFVar ps.next)))
          (mkAppN (.const c us) (as ++ [Lean.Expr.fvar (pureFVar ps.next)]).toArray)
          (.app t.wk (.var (Fin.last n))) := by
        rw [hsnoc]
        exact .app (hns as) (TrM.weakFV hxΔ he)
          (TrM.fvar (by simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote]))
      have ht' := app_var_typed htT' hctx'.wf
      have hpi' : piInst (as ++ [Lean.Expr.fvar (pureFVar ps.next)])
          (Pure.instLevels ci₀.levelParams us ci₀.type) =
          some (b.instantiate1' (Lean.Expr.fvar (pureFVar ps.next))) := by
        rw [SimIota.piInst_append, hpi]; rfl
      have hTa' : ci.arity - (as ++ [Lean.Expr.fvar (pureFVar ps.next)]).length ≤
          forallArity (b.instantiate1' (Lean.Expr.fvar (pureFVar ps.next))) := by
        have := forallArity_inst (Lean.Expr.fvar (pureFVar ps.next)) b 0
        simp only [forallArity] at hTa
        simp only [List.length_append, List.length_singleton]
        omega
      obtain ⟨hshort, hsat', hdeps, hok', hx', hn'⟩ := ih hctx'
        (hIeta hxΔ hq) (by rw [hsnoc]; exact FixUs.app_fvar hfu) hok hR he' ⟨_, ht'⟩
        (fun _ => ⟨hpi', hTa', B₁, TrM.inst_fvar hxΔ hb, ht'⟩) hgo
      obtain ⟨ar, har, -, hsh, hst⟩ := SimIota.etaSpine?_snoc (Lean.Expr.fvar (pureFVar ps.next)) heta
      rw [hspec] at har
      cases har
      have hb₀ : ErasesMR E B lps (evalEnvOf view cfg decls) (Γ.snoc A₁)
          (Δ.pushLam (some (pureFVar ps.next))) (b₀.instantiate1' (Lean.Expr.fvar (pureFVar ps.next)))
          r₁ := by
        by_cases hlt' : as.length + 1 < ci.arity
        · obtain ⟨e', he'', her⟩ := hshort (by simpa using hlt')
          rw [hsh hlt'] at he''
          cases he''
          exact her
        · rw [hst (by omega)]
          exact hsat' (by simp; omega)
      have hcl : closedn 0 r₁ = true := by
        have hsp' : ErasesMR E B lps (evalEnvOf view cfg decls) (Γ.snoc A₁)
            (Δ.pushLam (some (pureFVar ps.next)))
            (mkAppN (.const c us) (as ++ [Lean.Expr.fvar (pureFVar ps.next)]).toArray) r₁ := by
          by_cases hlt' : as.length + 1 < ci.arity
          · exact .eta (hsh hlt') hb₀
          · exact hsat' (by simp; omega)
        have := ErasesM.closed he' hsp'.toM
        rwa [countP_none hctx'.nobv] at this
      have hfv : FVarsIn (· ≠ pureFVar ps.next) (Lean.Expr.lam x A b₀ bi) := by
        have h := fvarsIn_etaSpine heta
          (fun ci' hci' => fvarsIn_mono (fun _ h => h.elim)
            (AbsFV.closed_types hG.prog hG.sub c ci' hci').2) (TrM.fvarsIn he)
        exact fvarsIn_mono (fun y hy hyx => by subst hyx; simp [hxΔ] at hy) h
      refine ⟨fun _ => ⟨_, heta, .lam hA hA₁ (ErasesMR.abstract hG.prog hG.sub hxΔ hfv.2 hcl hb₀)⟩,
        fun h => absurd h (by omega), .lambda (ErasesDepsMR.toBvar hdeps 0), hok', hx',
        Nat.le_trans (Nat.le_succ _) hn'⟩

/-- The closure under application to a variable at one head gives the invariant "the spine is in the
fragment" of `goNPR_specI`. Counterpart: none. -/
theorem fvapp_toI {c : Name} {us : List Level}
    (hQfvapp : ∀ f x, f.getAppFn = .const c us → Q f → Q (.app f (.fvar x))) {ℓ n : Nat}
    {Δ : MLCtx ζ ℓ n} {as : List Lean.Expr} {x : FVarId} (_ : Δ.findF x = none)
    (h : Q (mkAppN (.const c us) as.toArray)) :
    Q (mkAppN (.const c us) (as ++ [Lean.Expr.fvar x]).toArray) := by
  rw [SrcDefeq.mkAppN_snoc c us as (Lean.Expr.fvar x)]
  exact hQfvapp _ _ (SrcDefeq.getAppFn_mkAppN_const ..) h

/-- **The `casesOn` η-expansion at the restricted hypothesis** (`goNP_spec`; the new
variable has no constant occurrence, `FixUs.app_fvar`). Counterpart: none (MetaRocq η-expands in
λ□, `MR E/EEtaExpanded.v`). The fragment is closed under application to a variable at the
terms whose head is the constant at hand (the weaker premise asks it at every term). -/
theorem goNPR_spec {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hG : CoreEnvM E B P decls view cfg) {c : Name} {us : List Level}
    (hQfvapp : ∀ f x, f.getAppFn = .const c us → Q f → Q (.app f (.fvar x))) {j : Nat}
    {ci : CasesInfo} {ci₀ : ConstantInfo} (hsat : CasesSatSpecNR E B view cfg decls Q R j c ci)
    (hd : findDecl decls c = some ci₀)
    (hspec : specialArity (evalEnvOf view cfg decls) c = some ci.arity)
    (hsp : ∀ b, B c = some b → b.isSpecial = false) :
    ∀ (f : Nat) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {as : List Lean.Expr} {T : Lean.Expr}
      {t : Metalean.Expr ζ lps.length n} {st : ErasureState} {tc : TravCtx} {ps : PureState}
      {r : LBTerm} {st' : ErasureState} {ps' : PureState},
      CtxOK E B lps Γ Δ cfg tc ps →
      Q (mkAppN (.const c us) as.toArray) → FixUs tc lps (mkAppN (.const c us) as.toArray) →
      StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
      TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t → (∃ U, E[Γ] ⊢ t : U) →
      (as.length < ci.arity → piInst as (Pure.instLevels ci₀.levelParams us ci₀.type) = some T ∧
        ci.arity - as.length ≤ forallArity T ∧ ∃ T', TrM E B lps Γ Δ T T' ∧ E[Γ] ⊢ t : T') →
      (withAppEtaToMinArity.go (m := PureM) ci.arity
        (fun _ args => visitCases (m := PureM) j ci args) f T (.const c us) as.toArray).runPure
          st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
      (as.length < ci.arity → ∃ e', (evalEnvOf view cfg decls).etaSpine? c us as = some e' ∧
        ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e' r) ∧
      (ci.arity ≤ as.length →
        ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r) ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next :=
  goNPR_specI (I := fun _ _ _ us as => Q (mkAppN (.const c us) as.toArray)) hG (fvapp_toI hQfvapp)
    hsat.toI hd hspec hsp

/-- **The recognized `casesOn` step at an invariant**: `casesNPR_step_of_sat` with a
property `I` that the spine at hand has in every context (`hstart`) and that the η-expansion keeps.
Counterpart: the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem casesNPR_step_of_satI {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    {I : (ℓ n : Nat) → MLCtx ζ ℓ n → List Level → List Lean.Expr → Prop}
    (hG : CoreEnvM E B P decls view cfg) {c : Name} {us : List Level}
    (hIeta : ∀ {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {as : List Lean.Expr} {x : FVarId}, Δ.findF x = none →
      I ℓ n Δ us as → I ℓ (n + 1) (Δ.pushLam (some x)) us (as ++ [.fvar x])) {fuel : Nat}
    {e : Lean.Expr} {ci : CasesInfo} (hc : e.getAppFn = .const c us) (hci : casesInfo? decls c = some ci)
    (hstart : ∀ {ℓ n : Nat} (Δ : MLCtx ζ ℓ n), Q (mkAppN (.const c us) (Steps.spineArgs e).toArray) →
      I ℓ n Δ us (Steps.spineArgs e))
    (hsat : ∀ j, j + 2 = fuel → CasesSatSpecI E B view cfg decls I R j c ci) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  have hor2 : (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok true ∧ r = .box ∧ st' = st ∧
      ps' = ps) ∨ (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false ∧
      (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) := by
    cases e with
    | app f a => rw [visitExpr] at hrun; exact oracle_run hrun
    | const c' us' => rw [visitExpr] at hrun; exact oracle_run hrun
    | _ => simp [Lean.Expr.getAppFn] at hc
  rcases hor2 with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hvA⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  clear hrun
  obtain ⟨iv, d, -, hd, har, hfa⟩ := casesInfo?_arity hci
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hc]; exact mkAppN_spine e
  have hA : (e.withApp fun _ as => as) = (Steps.spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hspc : ∀ b, B c = some b → b.isSpecial = false := by
    intro b hb
    cases hs : b.isSpecial
    · rfl
    · exfalso
      rcases SrcDefeq.special_kind hG.prog hb hs
        (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hd) with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  cases fuel with
  | zero => rw [visitApp] at hvA; cases hvA
  | succ k =>
  rw [visitApp] at hvA
  split at hvA
  swap
  · rename_i hne; exact absurd hc (hne c us)
  cases k with
  | zero => rw [visitConstApp] at hvA; cases hvA
  | succ j =>
  rw [visitConstApp, withApp_eq] at hvA
  split at hvA
  swap
  · rename_i hne; exact absurd hc (hne c us)
  rename_i c' us' hc'
  rw [hc] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) c) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((some ci, st), ps) by
    show Except.ok ((casesInfo? decls c, st), ps) = _; rw [hci], ok_bind'] at hvA
  dsimp only at hvA
  rw [Erasure.withAppEtaToMinArity, runPure_read_bind, runPure_read_bind, runPure_bind,
    runPure_liftM, inferType_run] at hvA
  cases hinf : Pure.inferType ⟨decls⟩ oracleFuel tc.locals List.nil e with
  | error err => rw [hinf] at hvA; cases hvA
  | «ok» T =>
  rw [hinf] at hvA
  dsimp only [Except.map] at hvA
  rw [ok_bind', ok_bind'] at hvA
  dsimp only at hvA
  rw [withApp_eq, hc, hA] at hvA
  have hdc : findConst decls c = some (.defnInfo d) := hd
  have hle : ∀ {as : List Lean.Expr}, as.length < ci.arity →
      as.length ≤ forallArity (Pure.instLevels d.levelParams us d.type) := fun h => by
    rw [forallArity_instLevels]; omega
  have he' : TrM E B lps Γ Δ (mkAppN (.const c us) (Steps.spineArgs e).toArray) t := by
    rw [hsp]; exact he
  obtain ⟨hshort, hsat', hdeps, hok', hx', hn'⟩ := goNPR_specI (us := us) hG hIeta (hsat j rfl) hd
    (specialArity_cases hci) hspc j hctx (hstart Δ (by rw [hsp]; exact hq)) (by rw [hsp]; exact hfu) hok hR
    he' ht
    (fun hlt => by
      have hpi : piInst (Steps.spineArgs e) (Pure.instLevels d.levelParams us d.type) = some T :=
        inferType_spine (cx := ⟨decls⟩) (ls := tc.locals) hdc (Steps.spineArgs e) (hle hlt)
        (by rw [hsp]; exact hinf)
      obtain ⟨T₀, hT₀, hfT⟩ := piInst_isSome (Steps.spineArgs e) (hle hlt)
      rw [hpi] at hT₀
      cases hT₀
      rw [forallArity_instLevels] at hfT
      exact ⟨hpi, by omega, Pure.inferType_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals
        hctx.nobv he ht hinf⟩) hvA
  refine ⟨?_, hdeps, hok', hx', hn'⟩
  by_cases hlt : (Steps.spineArgs e).length < ci.arity
  · obtain ⟨e', heta, her⟩ := hshort hlt
    have := ErasesMR.eta heta her
    rwa [hsp] at this
  · have := hsat' (by omega)
    rwa [hsp] at this

/-- **The recognized `casesOn` step at the restricted hypothesis**: `ExprSpecNR`
from the saturated-spine specification `CasesSatSpecNR` at the fuel that `visitConstApp` passes to
`visitCases`. Counterpart: the `tCase` case of MetaRocq's
`erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem casesNPR_step_of_sat {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hG : CoreEnvM E B P decls view cfg) {c : Name} {us : List Level}
    (hQfvapp : ∀ f x, f.getAppFn = .const c us → Q f → Q (.app f (.fvar x))) {fuel : Nat}
    {e : Lean.Expr} {ci : CasesInfo} (hc : e.getAppFn = .const c us) (hci : casesInfo? decls c = some ci)
    (hsat : ∀ j, j + 2 = fuel → CasesSatSpecNR E B view cfg decls Q R j c ci) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e :=
  casesNPR_step_of_satI (I := fun _ _ _ us as => Q (mkAppN (.const c us) as.toArray)) hG
    (fvapp_toI hQfvapp) hc hci (fun _ h => h) (fun j hj => (hsat j hj).toI)

/-- **The recognized `casesOn` step at the restricted hypothesis**, in the shape of
`StepsNRRest.cases`, from `CasesSatSpecNR` at the fuel below (`hsat`). Counterpart: the `tCase`
case of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem stepsNR_cases_of_satR {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hG : CoreEnvM E B P decls view cfg)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hsat : ∀ {fuel : Nat} {c : Name} {ci : CasesInfo}, StepIHNR E B view cfg decls R Q fuel →
      casesInfo? decls c = some ci → ∀ j, j + 2 = fuel → CasesSatSpecNR E B view cfg decls Q R j c ci)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hc : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = some ci) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e :=
  casesNPR_step_of_sat hG (fun f x _ => hQfvapp f x) hc hci (hsat ih hci)

/-- **The recognized `casesOn` step under `FvCl`**: `stepsNR_cases_of_satR` with
the closure under application to a variable asked at the heads other than `Nat.rec` (a recognized
`casesOn` is not named `Nat.rec`). Counterpart: the `tCase` case of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem stepsNR_cases_of_satG {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hG : CoreEnvM E B P decls view cfg) (hcl : EraseProof.Machine.Iface14.FvCl Q)
    (hsat : ∀ {fuel : Nat} {c : Name} {ci : CasesInfo}, StepIHNR E B view cfg decls R Q fuel →
      casesInfo? decls c = some ci → ∀ j, j + 2 = fuel → CasesSatSpecNR E B view cfg decls Q R j c ci)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hc : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = some ci) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  refine casesNPR_step_of_sat hG (fun f x hf hq => hcl.head f x c us hf ?_ hq) hc hci (hsat ih hci)
  obtain ⟨⟨T₀, hc₀, -⟩, -⟩ := casesInfo?_spec hci
  rw [hc₀]
  exact fun h => absurd (Name.str.inj h).2 (by decide)

/-- `CasesSatSpecNP` gives `CasesSatSpecNR` (the restriction). -/
theorem CasesSatSpecNP.toR {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    {j : Nat} {c : Name} {ci : CasesInfo} (h : CasesSatSpecNP E B view cfg decls Q R j c ci) :
    CasesSatSpecNR E B view cfg decls Q R j c ci :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hctx hq _ hok hR he ht hsat hrun => h hctx hq hok hR he ht hsat hrun

end

end EraseProof.Machine.Iface6
