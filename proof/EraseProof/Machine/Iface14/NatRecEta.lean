import EraseProof.Machine.Iface6.NatRecNR

/-!
# The `Nat.rec` step at a spine of any length

Under `nat := .machine`, `visitRec` η-expands an application of
`Nat.rec` with fewer arguments than its arity (`Iface4.stayArgs`) before it applies the λ□ constant
`Nat.rec`. So the run at a short spine returns an erasure of the spine by `ErasesMR.eta`,
`ErasesMR.lam` and `ErasesMR.natRec`, and the recursor step needs no arity premise.

The rule `natRec` asks the motive's erasure to be `□`. The motive is an argument of the spine
(checked by `motOKB`) or a variable of the η-expansion, whose type is the domain of the
recursor's first binder. The η-expansion loop therefore carries an invariant of the locals, the
arguments and the remaining type (`MotInv`).

* `MotTy`: a Π-type into a sort; `isErasable_motFvar`: the oracle erases a variable of such a type;
* `SatSpecNRW`, `etaGoNRW_spec`, `withAppEtaNRW_spec`: `SatSpecNR`, `etaGoNR_spec`,
  `withAppEtaNR_spec` with an invariant `W` of the locals, the arguments and the remaining type;
* `NatRecMotiveTy`: the recursor has no parameters and its type starts with a binder of such a type
  (decidable per program; asked only where the motive is missing);
* `satSpec_natRec`: the continuation at a saturated spine;
* `visitRec_natRec_stepShort`: the run of `visitRec` at a short spine;
* `exprSpecNR_natRecG`: the `Nat.rec` step at a spine of any length.

Counterpart: none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface14

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame

/-- **A Π-type into a sort**: the type of a motive. -/
def MotTy (d : Lean.Expr) : Prop := ∃ n a s bi, d = .forallE n a (.sort s) bi

/-- **The recursor's type starts with its motive**: no parameters, and the first binder's type is a
Π-type into a sort (as `Nat.rec`'s `motive : Nat → Sort u`). Decidable per program. -/
def NatRecMotiveTy (rv : RecursorVal) : Prop :=
  rv.numParams = 0 ∧ ∃ nm d b bi, rv.type = .forallE nm d b bi ∧ MotTy d

/-- **The oracle erases a variable whose type is a Π-type into a sort.** Counterpart: none. -/
theorem isErasable_motFvar {cx : Pure.Ctx} {ls : List Local} {y : FVarId} {l : Local} (k : Nat)
    (hl : Pure.findLocal ls y = some l) (ht : MotTy l.type) :
    Pure.isErasable cx (k + 3) ls (.fvar y) = .ok true := by
  obtain ⟨n, a, s, bi, ht⟩ := ht
  have hi : Pure.inferType cx (k + 3) ls List.nil (.fvar y) = .ok l.type := by
    simp only [Pure.inferType, hl]; rfl
  have ha : Pure.isArity cx (k + 3) ls l.type = .ok true := by
    rw [ht]
    simp only [Pure.isArity, Pure.whnf, pure_bind]
    rfl
  unfold Pure.isErasable
  simp only [Erasure.spine, hi, ok_bind', ha]
  rfl

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- The visit of a variable whose type is a Π-type into a sort returns `□`. Counterpart: none. -/
theorem motiveBoxN_fvar {tc : TravCtx} {y : FVarId} {l : Local} {j : Nat}
    (hl : Pure.findLocal tc.locals y = some l) (ht : MotTy l.type) :
    MotiveBoxN E B view cfg decls tc j (.fvar y) := by
  cases j with
  | zero => exact motiveBoxN_zero _
  | succ j =>
    have hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals (.fvar y) = .ok true :=
      isErasable_motFvar (2 ^ 20 - 3) hl ht
    intro st ps r st' ps' _ hrun
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨-, rfl, -, -⟩ | ⟨hfalse, -⟩
    · rfl
    · rw [hor] at hfalse
      cases hfalse

/-- **`SatSpecNR` with an invariant `W`** of the locals, the arguments and the remaining
type, which the continuation may read. Counterpart: none. -/
def SatSpecNRW (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo)
    (R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop) (Q : Lean.Expr → Prop)
    (W : List Local → List Lean.Expr → Lean.Expr → Prop) (ar : Nat) (c : Name) (us : List Level)
    (kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃st st' : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps ps' : PureState⦄ ⦃r : LBTerm⦄
    ⦃as : List Lean.Expr⦄,
    CtxOK E B lps Γ Δ cfg tc ps → (∃ T, W tc.locals as T) →
    (∀ a ∈ as, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
    (∀ a ∈ as, FixUs tc lps a) →
    ar ≤ as.length → StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
    (kont (.const c us) as.toArray).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ closedn 0 r = true

/-- **The η-expansion loop with an invariant** (`etaGoNR_spec`): `W` is kept when the
loop opens the next binder of the remaining type at a fresh variable. Counterpart: none. -/
theorem etaGoNRW_spec (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x)) {ar : Nat}
    {c : Name} {us : List Level} {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    {W : List Local → List Lean.Expr → Lean.Expr → Prop}
    (hW : ∀ ls as nm d b bi x, W ls as (.forallE nm d b bi) →
      (∀ a ∈ as, FVarsIn (· ≠ x) a) →
      W (⟨x, nm, d, none⟩ :: ls) (as ++ [.fvar x]) (b.instantiate1' (.fvar x)))
    (hk : SatSpecNRW E B view cfg decls R Q W ar c us kont) :
    ∀ (m fuel : Nat) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
      {ps ps' : PureState} {r : LBTerm} {T : Lean.Expr} {T' : Metalean.Expr ζ lps.length n}
      {as : List Lean.Expr},
      CtxOK E B lps Γ Δ cfg tc ps → W tc.locals as T →
      (∀ a ∈ as, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
      (∀ a ∈ as, FixUs tc lps a) →
      ar = as.length + m →
      (∃ body, peelForalls m T = some body) → TrM E B lps Γ Δ T T' → E[Γ] ⊢ T' typ →
      StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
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
    intro fuel lps n Γ Δ st st' tc ps ps' r T T' as hctx hw0 hargs hfa hlen _ _ _ hok hR hrun w hw
    cases fuel with
    | zero => rw [withAppEtaToMinArity.go] at hrun; cases hrun
    | succ fuel =>
    rw [withAppEtaToMinArity.go, ite_eq_left (show as.toArray.size ≥ ar by simp; omega)] at hrun
    cases hw
    have hw : etaBody c us as 0 = mkAppN (.const c us) as.toArray := by
      simp [etaBody, liftLooseBVars'_zero]
    rw [hw]
    exact hk hctx ⟨T, hw0⟩ hargs hfa (by omega) hok hR hrun
  | succ m ihm =>
    intro fuel lps n Γ Δ st st' tc ps ps' r T T' as hctx hw0 hargs hfa hlen hpk hT hT' hok hR hrun w hw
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
    have hfvΔ : ∀ {e : Lean.Expr}, FVarsIn (fun y => (Δ.findF y).isSome) e →
        FVarsIn (· ≠ pureFVar ps.next) e :=
      fun h => fvarsIn_mono (fun y hy hyx => by subst hyx; simp [hxΔ] at hy) h
    have hfvas : ∀ a ∈ as, FVarsIn (· ≠ pureFVar ps.next) a := fun a ha => by
      obtain ⟨-, a', hta, -⟩ := hargs a ha
      exact hfvΔ (TrM.fvarsIn hta)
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
    have hfa' : ∀ a ∈ as ++ [.fvar (pureFVar ps.next)], FixUs tc lps a := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hfa a ha
      · rw [List.mem_singleton] at ha
        subst ha
        intro d us y ho _
        simp [OccursAt] at ho
    simp only [lamsOf, Option.map_eq_some_iff] at hw
    obtain ⟨w₁, hw₁, rfl⟩ := hw
    have hw' := lamsOf_inst (.fvar (pureFVar ps.next)) m b _ w₁ 0 hw₁
    rw [Nat.zero_add, etaBody_inst] at hw'
    rw [show Backend.instantiate1 PureM b (.fvar (pureFVar ps.next)) =
      b.instantiate1' (.fvar (pureFVar ps.next)) from rfl, List.push_toArray] at hgo
    obtain ⟨her, hdeps, hok', hx', hn', hcl⟩ := ihm fuel hctx'
      (hW _ _ _ _ _ bi _ hw0 hfvas) hargs' hfa'
      (by simp only [List.length_append, List.length_singleton]; omega)
      ⟨_, OracleInfer.peelForalls_inst _ m b body 0 hpb⟩ (TrM.inst_fvar hxΔ hb) hb' hok hR hgo _ hw'
    have hfv : FVarsIn (· ≠ pureFVar ps.next) w₁ :=
      fvarsIn_lamsOf hw₁ (hfvΔ (TrM.fvarsIn hT).2) (fvarsIn_etaBody hfvas)
    exact ⟨.lam hd hd' (ErasesMR.abstract hG.prog hG.sub hxΔ hfv hcl her),
      .lambda (ErasesDepsMR.toBvar hdeps 0), hok', hx', Nat.le_trans (Nat.le_succ _) hn',
      closedn_toBvar _ r₀ 0 hcl⟩

/-- **`withAppEtaToMinArity` at a short spine, with an invariant** (`withAppEtaNR_spec`):
the invariant holds at the spine's arguments and its type (`hW0`). Counterpart: none (MetaRocq
η-expands in λ□, `MR E/EEtaExpanded.v`). -/
theorem withAppEtaNRW_spec (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    {ar f : Nat} {c : Name}
    {us : List Level} {ci : ConstantInfo} {body : Lean.Expr}
    {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    {W : List Local → List Lean.Expr → Lean.Expr → Prop}
    (hW : ∀ ls as nm d b bi x, W ls as (.forallE nm d b bi) →
      (∀ a ∈ as, FVarsIn (· ≠ x) a) →
      W (⟨x, nm, d, none⟩ :: ls) (as ++ [.fvar x]) (b.instantiate1' (.fvar x)))
    (hci : findDecl decls c = some ci) (hsa : specialArity (evalEnvOf view cfg decls) c = some ar)
    (hpk : peelForalls ar ci.type = some body)
    (hk : SatSpecNRW E B view cfg decls R Q W ar c us kont)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm} {e : Lean.Expr} (hfn : e.getAppFn = .const c us)
    (hlt : (Steps.spineArgs e).length < ar)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hW0 : ∀ T, Pure.inferType ⟨decls⟩ oracleFuel tc.locals List.nil e = .ok T →
      W tc.locals (Steps.spineArgs e) T)
    (hargs : ∀ a ∈ Steps.spineArgs e, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hfa : ∀ a ∈ Steps.spineArgs e, FixUs tc lps a)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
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
  have hc'' : ∀ ci', findConst decls c = some ci' → us.length = ci'.levelParams.length →
      peelForalls ar (Pure.instLevels ci'.levelParams us ci'.type) =
        some (Pure.instLevels ci.levelParams us body) := by
    intro ci' hci' _
    rw [hfc] at hci'
    cases hci'
    exact hpkI
  have hpT := OracleInfer.spine_type hc'' (Steps.spineArgs e) (by omega) hinf'
  have hpiT := spine_piInst hfc hpkI (Steps.spineArgs e) (by omega) hinf'
  obtain ⟨w, hw⟩ := lamsOf_some _ T (etaBody c us (Steps.spineArgs e) (ar - (Steps.spineArgs e).length)) hpT
  obtain ⟨her, hdeps, hok', hx', hn', -⟩ := etaGoNRW_spec hG hQfv hW hk _ f hctx (hW0 T hinf) hargs
    hfa (by omega) ⟨_, hpT⟩ hTT' hT'typ hok hR hrun w hw
  refine ⟨?_, hdeps, hok', hx', hn'⟩
  have hη : (evalEnvOf view cfg decls).etaSpine? c us (Steps.spineArgs e) = some w := by
    unfold EvalEnv.etaSpine?
    rw [show findDecl (evalEnvOf view cfg decls).decls c = some ci from hci, hsa]
    simp only [ite_eq_left hlt]
    rw [hpiT]
    exact hw
  rw [← hsp]
  exact .eta hη her

/-- **The invariant of the η-expansion at `Nat.rec`**: the argument at the motive's position `np`
passes the check, or it is a variable whose local has a Π-type into a sort; while the motive is
missing, the recursor has no parameters and the remaining type starts with the motive's binder.
Counterpart: none. -/
def MotInv (decls : List ConstantInfo) (np : Nat) (ls : List Local) (as : List Lean.Expr)
    (T : Lean.Expr) : Prop :=
  (∀ m, as[np]? = some m → motOKB decls m = true ∨
    ∃ y l, m = .fvar y ∧ Pure.findLocal ls y = some l ∧ MotTy l.type) ∧
  (as.length ≤ np → np = 0 ∧ ∃ nm d b bi, T = .forallE nm d b bi ∧ MotTy d)

/-- The invariant is kept when the loop opens the next binder. Counterpart: none. -/
theorem motInv_push {decls : List ConstantInfo} {np : Nat} : ∀ ls as nm d b bi x,
    MotInv decls np ls as (.forallE nm d b bi) → (∀ a ∈ as, FVarsIn (· ≠ x) a) →
    MotInv decls np (⟨x, nm, d, none⟩ :: ls) (as ++ [.fvar x]) (b.instantiate1' (.fvar x)) := by
  intro ls as nm d b bi x ⟨h1, h2⟩ hfv
  by_cases hle : as.length ≤ np
  · obtain ⟨rfl, _, _, _, _, hT, hd⟩ := h2 hle
    cases hT
    obtain rfl : as = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hle)
    refine ⟨fun m hm => ?_, fun h => by simp at h⟩
    simp only [List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hm
    subst hm
    exact .inr ⟨x, ⟨x, nm, d, none⟩, rfl, by simp [Pure.findLocal], hd⟩
  · refine ⟨fun m hm => ?_, fun h => by simp at h; omega⟩
    rw [List.getElem?_append_left (by omega)] at hm
    rcases h1 m hm with h | ⟨y, l, rfl, hl, ht⟩
    · exact .inl h
    · refine .inr ⟨y, l, rfl, ?_, ht⟩
      have hne : y ≠ x := hfv _ (List.mem_of_getElem? hm)
      have hb : (x == y) = false := by
        rcases Bool.eq_false_or_eq_true (x == y) with h | h
        · exact absurd ((fvarId_beq_iff _ _).mp h).symm hne
        · exact h
      unfold Pure.findLocal at hl ⊢
      rw [List.find?_cons, hb]
      exact hl

/-- **The continuation of the η-expansion at `Nat.rec` on a saturated spine**: the λ□ constant
applied to the erased arguments, an erasure by `ErasesMR.natRec`. Counterpart: none. -/
theorem satSpec_natRec
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hcl : ClosedDecls decls) {j : Nat} {rv : RecursorVal} {us : List Level}
    (hrc : findDecl decls ``Nat.rec = some (.recInfo rv)) (hall : rv.all = [``Nat])
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q j e) :
    SatSpecNRW E B view cfg decls
      (fun st fv => R st fv ∧
        ErasesDepsMR E B (evalEnvOf view cfg decls) st.gdecls (.const (toKername ``Nat.rec)))
      Q (MotInv decls rv.numParams) (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) ``Nat.rec us
      (fun _ args => visitAppArgs (m := PureM) (j + 1) (.const (toKername ``Nat.rec)) args) := by
  intro lps n Γ Δ st st' tc ps ps' r as hctx ⟨T, hW, _⟩ hargs hfa hlen hok ⟨hR, hd⟩ hrun
  beta_reduce at hrun
  have hmot : ∀ m, as[rv.numParams]? = some m → MotiveBoxN E B view cfg decls tc j m := by
    intro m hm
    rcases hW m hm with h | ⟨y, l, rfl, hl, ht⟩
    · cases j with
      | zero => exact motiveBoxN_zero _
      | succ j => exact motiveBoxN_of_OK hcl h
    · exact motiveBoxN_fvar hl ht
  have hqa : ∀ a ∈ as, Q a ∧ FixUs tc lps a := fun a ha => ⟨(hargs a ha).1, hfa a ha⟩
  have htyp := fun a ha => (hargs a ha).2
  rw [visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun
  obtain ⟨args', hF, rfl, hdeps, hok', hbox⟩ :=
    visitAppArgs_loopNRB hRk as rv.numParams (fun a _ => ih a) hqa hmot htyp hctx hok hR hd hrun
  obtain ⟨-, -, -, -, -, hx', hn'⟩ :=
    visitAppArgs_loopNR hRk as (fun a _ => ih a) hqa htyp hctx hok hR hd hrun
  refine ⟨ErasesMR.natRec (show findDecl (evalEnvOf view cfg decls).decls ``Nat.rec = _ from hrc)
    hall hlen hF.length_eq (forall₂_getElem? hF) hbox, hdeps, hok', hx', hn', ?_⟩
  refine AbsFV.closedn_mkApps.2 ⟨rfl, fun a' ha' => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha'
  have hil : i < as.length := by rw [hF.length_eq]; exact (List.getElem?_eq_some_iff.1 hi).1
  have hai : as[i]? = some as[i] := List.getElem?_eq_getElem hil
  obtain ⟨-, a₀, hta, -⟩ := hargs _ (List.mem_of_getElem? hai)
  have := ErasesM.closed hta (forall₂_getElem? hF i _ a' hai hi).toM
  rwa [countP_none hctx.nobv] at this

/-- **The run of `visitRec` at a short `Nat.rec` spine erases the spine**: the
η-expansion of `Iface4.stayArgs`, with `satSpec_natRec` at the saturated spine. Counterpart:
none. -/
theorem visitRec_natRec_stepShort (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hcl : ClosedDecls decls) (hm : cfg.nat = .machine) (hQfv : ∀ x, Q (.fvar x))
    {j : Nat} {rv : RecursorVal} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    {us : List Level} {e : Lean.Expr}
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (hrc : findDecl decls ``Nat.rec = some (.recInfo rv))
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec) (hr : rv.name = ``Nat.rec)
    (hall : rv.all = [``Nat])
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hstay : recStaysConstant cfg.nat rv ivs cvs = true)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.rec]?) = none)
    (hfn : e.getAppFn = .const ``Nat.rec us)
    (hlt : (Steps.spineArgs e).length <
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)
    (hmot: ∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → motOKB decls m = true)
    (hty : (Steps.spineArgs e).length ≤ rv.numParams → NatRecMotiveTy rv)
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q j e)
    (hargs : ∀ a ∈ Steps.spineArgs e, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hfa : ∀ a ∈ Steps.spineArgs e, FixUs tc lps a)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hctx : Steps.CtxOK E B lps Γ Δ cfg tc ps)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (hrun : (visitRec (m := PureM) (j + 2) rv e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  obtain ⟨st₂, ok₂, hx₂, hd₂, hva⟩ := visitRec_natRec_runNX (fuel := j + 1) hG.prog hG.wf hG.sub
    hinj hG.irr hG.phase hG.bn hax hrc hnb hctx.config hm hr hblk hstay hfn hfx hok hrun
  rw [stayArgs_short hr hlt] at hva
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hrc
  obtain ⟨ι, η, s, os, hB, harity⟩ := hG.prog.lookup_recr hcP
  obtain ⟨rv', hrv', hpk⟩ := OracleInfer.ProgEnv.recrType hG.prog hcP hB
  cases hrv'
  refine (fun h => ⟨h.1, h.2.1, h.2.2.1, LenvExt.trans hx₂ h.2.2.2.1, h.2.2.2.2⟩)
    (withAppEtaNRW_spec (ci := .recInfo rv) hG hQfv motInv_push hrc
      (by simp [specialArity, evalEnvOf, hrc]) (harity ▸ hpk)
      (satSpec_natRec hRk hcl hrc hall ih) hfn hlt hctx (fun T hT => ⟨fun m hm => ?_, fun h0 => ?_⟩)
      hargs hfa ok₂ ⟨hRk _ _ _ hok ok₂ hx₂ hR, hd₂⟩ he ht hva)
  · exact .inl (hmot m hm)
  · obtain ⟨hnp, nm, d, b, bi, hrt, a, x, s', bi', rfl⟩ := hty h0
    refine ⟨hnp, ?_⟩
    replace h0 : Steps.spineArgs e = [] := List.length_eq_zero_iff.1 (by omega)
    have he' : e = .const ``Nat.rec us := by
      have := mkAppN_spine e
      rw [h0, hfn] at this
      exact this.symm
    subst he'
    have hfc : findConst decls ``Nat.rec = some (.recInfo rv) := hrc
    rw [show oracleFuel = (2 ^ 20 - 1) + 1 from rfl, Pure.inferType] at hT
    simp only [hfc] at hT
    split at hT
    · cases hT
      simp only [ConstantInfo.levelParams, ConstantInfo.type, ConstantInfo.toConstantVal, hrt,
        Pure.instLevels]
      exact ⟨_, _, _, _, rfl, _, _, _, _, rfl⟩
    · cases hT

/-- **The `Nat.rec` step at a spine of any length**: at a saturated spine
`exprSpecNR_natRecF`; at a short one the η-expansion (`visitRec_natRec_stepShort`).
The shape of the recursor's type (`NatRecMotiveTy`) is asked only where the motive is missing.
Counterpart: none. -/
theorem exprSpecNR_natRecG (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRrec : ∀ st fv, R st fv → (fv.bind fun m => m[``Nat.rec]?) = none)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hcl : ClosedDecls decls) (hm : cfg.nat = .machine)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {fuel : Nat}
    (ih : StepIHNR E B view cfg decls R Q fuel) {rv : RecursorVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hrc : findDecl decls ``Nat.rec = some (.recInfo rv))
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hcs : casesInfo? decls ``Nat.rec = none) (hr : rv.name = ``Nat.rec)
    (hall : rv.all = [``Nat])
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hstay : recStaysConstant cfg.nat rv ivs cvs = true) {e : Lean.Expr} {us : List Level}
    (hfn : e.getAppFn = .const ``Nat.rec us)
    (hmot : ∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → motOKB decls m = true)
    (hty : (Steps.spineArgs e).length ≤ rv.numParams → NatRecMotiveTy rv)
    (htyp : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      E[Γ] ⊢ ok → TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs e, ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  by_cases hsat : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤
      (Steps.spineArgs e).length
  · cases e with
    | app f a =>
      exact exprSpecNR_natRecF hG hRk hRrec hinj hax hcl hm hQapp ih hrc hnb hcs hr hall hblk hstay
        hfn hsat hmot htyp
    | const c' us' => simp [Steps.spineArgs] at hsat
    | _ => simp [Lean.Expr.getAppFn] at hfn
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  have hor2 : (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok true ∧ r = .box ∧ st' = st ∧
      ps' = ps) ∨ (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false ∧
      (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) := by
    cases e with
    | app f a => rw [visitExpr] at hrun; exact oracle_run hrun
    | const c' us' => rw [visitExpr] at hrun; exact oracle_run hrun
    | _ => simp [Lean.Expr.getAppFn] at hfn
  rcases hor2 with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ Steps.spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hqA⟩ := hQ (Q := Q) hQapp hq
  obtain ⟨-, hfA⟩ := hQ (Q := FixUs tc lps) (fun _ _ h => FixUs.app h) hfu
  have htyp' := htyp hctx.wf he ht
  have hca : ctorArity? decls ``Nat.rec = none := by
    unfold ctorArity?
    rw [show findConst decls ``Nat.rec = findDecl decls ``Nat.rec from rfl, hrc]
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ k =>
  rw [visitApp] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne _ us)
  cases k with
  | zero => rw [visitConstApp] at hrun; cases hrun
  | succ k' =>
  rw [visitConstApp, withApp_eq] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne _ us)
  rename_i c' us' hc'
  rw [hfn] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((casesInfo? decls ``Nat.rec, st), ps) = _; rw [hcs], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((ctorArity? decls ``Nat.rec, st), ps) = _; rw [hca], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.recInfo rv), st), ps) by
    show Except.ok ((findConst decls ``Nat.rec, st), ps) = _
    rw [show findConst decls ``Nat.rec = findDecl decls ``Nat.rec from rfl, hrc], ok_bind'] at hrun
  dsimp only at hrun
  have hfx := hRrec _ _ hR
  cases k' with
  | zero => rw [visitRec] at hrun; cases hrun
  | succ k'' =>
  cases k'' with
  | zero =>
    -- at fuel 0 the η-expansion fails
    obtain ⟨_, _, _, _, hva⟩ := visitRec_natRec_runNX (fuel := 0) hG.prog hG.wf hG.sub hinj hG.irr
      hG.phase hG.bn hax hrc hnb hctx.config hm hr hblk hstay hfn hfx hok hrun
    rw [stayArgs_short hr (by omega), withAppEtaToMinArity, runPure_read_bind, runPure_read_bind,
      runPure_bind] at hva
    obtain ⟨⟨⟨T, st₁⟩, ps₁⟩, -, hva⟩ := OracleWhnf.ok_of_bind hva
    rw [withApp_eq, withAppEtaToMinArity.go] at hva
    cases hva
  | succ j =>
  exact visitRec_natRec_stepShort hG hRk hinj hax hcl hm hQfv hrc hnb hr hall hblk hstay hfx hfn
    (by omega) hmot hty (ih.expr j (by omega)) (fun a ha => ⟨hqA a ha, htyp' a ha⟩) hfA he ht
    hctx hok hR hrun

end

end EraseProof.Machine.Iface14
