import NaturalModel.Er.Gen.WalkRed

/-!
# Contradictory positions

An element of an inductive type without constructors implies every proposition by the recursor of this type (`q_empty`).
So a position with such an element is contradictory (`ab_empty`), and there every closed λ□ term is an erasure
(`ErV.absurd`). This is the case for the recursors of `False` and `Empty`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4

variable {ζ : Sigs} {E : Env ζ}

/-- At a contradictory position every closed term is an erasure. -/
theorem ErV.absurd {L : Type} {X : Sys ζ L} {m n : Nat} {C : Cx ζ L m n} (hC : C.Cover) {T : Expr ζ 0 n} {tb : LBTerm}
    (h : X.Ab C.Γ C.eqs) (hc : closedn m tb = true) : ErV E X C T tb := by
  obtain ⟨e, he⟩ := hC.lift T
  exact ⟨e, he, .absurd h hc⟩

section empty

variable {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
  {ps : Fin ι.nparams → Expr ζ 0 n}

/-- The constant motives with the value `P`. -/
def cMot (E : Env ζ) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
    (P : Expr ζ 0 n) (t : Fin ι.nsorts) : Expr ζ 0 n :=
  Ctx.lam (P.wkN (ι.nindices t + 1)) (recTele E η ls ps t)

/-- The recursor of a type without constructors proves every proposition. -/
theorem prf_empty (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h0 : ∀ t, ι.nctors t = 0)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) {P : Expr ζ 0 n} (hP : E[Γ] ⊢ P : .sort .zero)
    {s : Fin ι.nsorts} {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (his : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i) (hm : E[Γ] ⊢ maj : .ind η s ls ps is) :
    ∃ q, E[Γ] ⊢ q : P := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  have hok : ∀ t, E[Γ ++ recTele E η ls ps t] ⊢ ok := fun t => (hB.motiveTele hΓ hps).appendCtxWF hΓ
  have hb : ∀ t, E[Γ ++ recTele E η ls ps t] ⊢ P.wkN (ι.nindices t + 1) : .sort .zero := fun t => by
    simpa using hP.wkN (k := ι.nindices t + 1) (Δ := recTele E η ls ps t)
  have hms : ∀ t, E[Γ] ⊢ cMot E η ls ps P t : (E.get η).block.motiveType η ls ps .zero t := fun t =>
    Ctx.lam_congr (hok t) (hb t)
  have hr := Defeq.recrDF (mins₁ := fun t c => (Fin.cast (h0 t) c).elim0) (mins₂ := fun t c => (Fin.cast (h0 t) c).elim0)
    (.inr rfl) hps hms (fun t c => (Fin.cast (h0 t) c).elim0) his hm (Inductive.motiveResult_congr (hms s) his hm)
  have hβ := lam_apps (hok s) (hb s) (substWF_motive (SubstWF.id hΓ) (s := s) (is := is) (maj := maj)
    (fun i => by simpa only [Expr.subst_id] using his i) (by simpa only [Expr.subst_id] using hm))
  rw [Expr.subst_id, Expr.wkN_subst_append, Expr.subst_id, Expr.apps_last] at hβ
  have e1 : (fun i : Fin (ι.nindices s) => ixMaj is maj i.castSucc) = is :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => Expr ζ 0 n) _ _ i
  have e2 : ixMaj is maj (Fin.last _) = maj := Fin.snoc_last (α := fun _ => Expr ζ 0 n) _ _
  rw [e1, e2] at hβ
  exact ⟨_, TypeEq.conv (TypeEq.ofDefEq hβ) hr⟩

/-- **A position with an element of a type without constructors is contradictory.** -/
theorem ab_empty (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h0 : ∀ t, ι.nctors t = 0)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    {s : Fin ι.nsorts} {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (his : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i) (hm : E[Γ] ⊢ maj : .ind η s ls ps is)
    (G : Guards ζ n) : AbG E Γ G := by
  obtain ⟨u, hu⟩ := hm.regular
  have hF : E[Γ] ⊢ falsum : .sort .zero := by
    have hs : E[Γ] ⊢ Expr.sort .zero : .sort (.succ .zero) := .sortDF
    have hv : E[Γ.snoc (.sort .zero)] ⊢ .var (Fin.last n) : .sort .zero := CtxWF.varLast (hΓ.snoc ⟨_, hs⟩)
    have h := Defeq.forallEDF hs hv hv
    rwa [show Level.imax (.succ .zero) (.zero : Level 0) = .zero from Level.ext fun ν => by simp] at h
  obtain ⟨q, hq⟩ := prf_empty hE hΓ h0 hps hF his hm
  have hw : E[Γ.snoc (.ind η s ls ps is)] ⊢ q.wk : falsum := by
    have h := hq.wk (.ind η s ls ps is)
    rwa [show (falsum : Expr ζ 0 n).wk = falsum by simp [Expr.wk]] at h
  obtain ⟨v, hv⟩ := hw.regular
  exact ⟨maj, _, _, .lam (.ind η s ls ps is) q.wk, hm, .defeq hu, Defeq.lamDF hu hv hv hw hw⟩

end empty

/-! ## The recursor of `Eq` -/

section eq

open NaturalModel.Can

/-- **A cast is its argument**, in any context: `Eq.rec m h` may be replaced by `m`. The proof `h` identifies the index
with the parameter, so the node may be replaced by that at `rfl`, which computes. -/
theorem cvG_eqRec (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.inductive Eq.sig)}
    (hB : (E.get η).block = Eq.block) {ls : Fin 1 → Level 0} {l : Level 0} {ps : Fin 2 → Expr ζ 0 n}
    {ms : Fin 1 → Expr ζ 0 n} {mins : (s : Fin 1) → Fin 1 → Expr ζ 0 n} {is : Fin 1 → Expr ζ 0 n} {maj T : Expr ζ 0 n}
    (h : E[Γ] ⊢ .recr η 0 ls l ps ms mins is maj : T) (G : Guards ζ n) :
    CvG E Γ G (.recr η 0 ls l ps ms mins is maj) (mins 0 0) := by
  obtain ⟨hal, hps, hms, hmn, his, hmaj⟩ := Defeq.recr_typed hE h
  have hα : E[Γ] ⊢ ps 0 : .sort (ls 0) := by have := hps 0; rwa [hB, eqB_paramType0] at this
  have ha : E[Γ] ⊢ ps 1 : ps 0 := by have := hps 1; rwa [hB, eqB_paramType1] at this
  have hb : E[Γ] ⊢ is 0 : ps 0 := by have := his 0; rwa [hB, eqB_indexType] at this
  have hi' : ∀ i, E[Γ] ⊢ (![ps 1] : Fin 1 → Expr ζ 0 n) i : (E.get η).block.indexType ls 0 ps ![ps 1] i := fun i => by
    obtain rfl := Fin.eq_zero i
    rw [hB, eqB_indexType]
    exact ha
  have hind : E[Γ] ⊢ Expr.ind η 0 ls ps ![ps 1] : .sort (E.get η).block.level{ls} := Defeq.indDF hps hi'
  have hrefl : E[Γ] ⊢ eqRefl η ls ps : .ind η 0 ls ps ![ps 1] := by
    have d := Defeq.ctorDF (η := η) (s := 0) (c := 0) (fds₁ := fun i => i.elim0)
      (fds₂ := fun i => i.elim0) (recFds₁ := fun i => i.elim0) (recFds₂ := fun i => i.elim0)
      (fieldLevels := fun i => i.elim0) (recFieldLevels := fun i => i.elim0)
      hps (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0)
      (by rw [hB, eqB_targetIndex, ← hB]; exact hind)
    rw [hB, eqB_targetIndex] at d
    exact d
  have hind2 : E[Γ] ⊢ Expr.ind η 0 ls ps is : .sort (E.get η).block.level{ls} := Defeq.indDF hps his
  have hlev : ((E.get η).block.level{ls} : Level 0) = .zero := by rw [hB]; simp!
  rw [hlev] at hind hind2
  have heq : Expr.ind η 0 ls ps is = Quot.eqApp η (ls 0) (ps 0) (ps 1) (is 0) := by
    simp only [Quot.eqApp]
    congr 1
    · funext i; fin_cases i; rfl
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i; rfl
  have hres := Inductive.motiveResult_congr (hms 0) hi' hrefl
  have hr := Defeq.recrDF hal hps hms hmn hi' hrefl hres
  have hN := hmn 0 0
  have hι := Defeq.iota (η := η) (s := 0) (c := 0) (fds := fun i => i.elim0) (recFds := fun i => i.elim0)
    (by rw [hB]; exact Or.inl ⟨rfl, fun _ _ _ => Subsingleton.elim _ _, fun _ _ => rfl,
      fun _ _ => .inr ⟨rfl, rfl⟩, fun _ _ f => Fin.elim0 f⟩)
    hps hms hmn (fun f => f.elim0) (fun f => f.elim0)
    (by rw [hB, eqB_iotaType]; rw [eqB_motiveResult] at hres; exact hres)
    (by rw [hB, eqB_iotaLhs, eqB_iotaType]; rw [eqB_motiveResult] at hr; exact hr)
    (by rw [hB, eqB_iotaRhs, eqB_iotaType]; rw [hB, eqB_caseFnType] at hN; exact hN)
  rw [hB, eqB_iotaLhs, eqB_iotaRhs] at hι
  refine .trans (.recr η 0 ls l ps ms mins is ![ps 1] maj (eqRefl η ls ps) ⟨_, h⟩ ⟨_, hr⟩ (fun i => ?_)
    (.proofs hmaj hind2 hrefl hind)) (.defeq hι)
  obtain rfl := Fin.eq_zero i
  have hc : CvG E Γ G (.ind η 0 ls ps is) (Quot.eqApp η (ls 0) (ps 0) (ps 1) (is 0)) := by
    rw [← heq]; exact .defeq hind2
  exact .symm (.eqn η hB hmaj hc hα ha hb)

/-- **The emitted cast**: the fixpoint that returns the minor premise, on the index and on the erased proof, is a `let` of
the index with the minor premise as its body. -/
theorem SimE.cast {ρ : NaturalModel.SetModel.Real.RParams} (hfl : ρ.fl = defaultFlags) {m : Nat} {i : LBTerm}
    (hi : closedn (m + 1) i = true) (hcl : EvClosed ρ) :
    SimE ρ (m + 1) (.app (.app (.fix (⟨.anon, .lambda .anon (.lambda .anon (.bvar 3)), 1⟩ :: .nil) 0) i) .box)
      (.letIn .anon i (.bvar 1)) := by
  intro w hw v h
  have hσ := rl_closed hw
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_letIn] at h
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_app, LBEvalFuel.substlAt_app, LBEvalFuel.substlAt_box]
  cases h.inv with
  | atom ha => exact absurd ha Bool.false_ne_true
  | zeta h1 h2 =>
    rename_i vi
    have hci : closedn 0 (substl (rl w) i) = true :=
      TargetLift.closedn_substl _ _ 0 hσ (by rw [Nat.zero_add, length_rl]; exact hi)
    have hvi : Struct3.Val ρ vi := ⟨⟨h1.idem, fun _ h' => Ev.det h' h1.idem⟩, hcl _ _ hci h1⟩
    have hws : ∀ a : Fin 2, Struct3.Val ρ ((![vi, .box] : Fin 2 → LBTerm) a) := fun a =>
      match a with
      | 0 => hvi
      | 1 => val_box ρ
    have h2' : Ev ρ (substl (vi :: rl w) (.bvar 1)) v := by
      have e := LBEvalFuel.substl_substlAt (gs := vi :: .nil) (fun t ht => by
        rw [List.mem_singleton.1 ht]; exact hvi.2) (rl w) (.bvar 1) hσ
      rw [show vi :: rl w = (vi :: .nil) ++ rl w from rfl, ← e]
      exact h2
    have hcall := ev_fixDefs_call (ρ := ρ) hfl (Ns := 1) (k := fun _ => 2) (ra := fun _ => 1) (tb := fun _ => .bvar 3)
      hw (fun _ => by simp [closedn]) 0 (by omega) (ws := ![vi, .box]) hws (r := v) (by
        have h0 : 0 < (rl w).length := by rw [length_rl]; omega
        rw [LBEvalFuel.substl_bvar (vi :: rl w) 1 ((rl w)[0]) (fun t ht => by
          rcases List.mem_cons.1 ht with rfl | ht
          exacts [hvi.2, hσ t ht]) (List.getElem?_eq_getElem h0)] at h2'
        rw [rl_append, rl_append, LBEvalFuel.substl_bvar _ 3 ((rl w)[0]) ?_ ?_]
        · exact h2'
        · refine .append (rl_closed hws) (.append (fun t ht => ?_) hσ)
          obtain ⟨j, rfl⟩ := mem_rl.1 ht
          exact TargetLift.closedn_substl _ _ 0 hσ (by simp [closedn, closednD, fixDefs, SK.GP.lams])
        · rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
          simp only [length_rl]
          exact List.getElem?_eq_getElem h0)
    obtain ⟨wf, wa, k1, k2, k3⟩ := Ev.appSplit.1 (show Ev ρ (.app (.app _ vi) .box) v from hcall)
    obtain ⟨wg, wb, j1, j2, j3⟩ := Ev.appSplit.1 k1
    obtain rfl := hvi.1.2 _ j2
    exact Ev.appSplit.2 ⟨wf, wa, Ev.appSplit.2 ⟨wg, _, j1, h1, j3⟩, k2, k3⟩

end eq

/-! ## The steps of the walk -/

section step

open Lean Erasure
open NaturalModel.Struct3.Anon (an)
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)

variable {R : Option (Rc ζ)} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx}
  {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}
  {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

/-- **A recursor of a type without constructors.** -/
theorem empty_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name} {vs : List Lean.Level}
    {as : List Lean.Expr} {t : Metalean.Expr ζ w.lps.length n₀}
    (he : TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const c vs) as.toArray) t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    {r : RecursorVal} (hcr : findConst w.decls c = some (.recInfo r))
    (hl : as.length = r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) {tb : LBTerm}
    (hw : walkEmpty w r xs tb = true) : ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  unfold walkEmpty at hw
  split at hw
  case h_2 => cases hw
  rename_i ivs minors j hrd
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨hnm, hmin⟩, hfl⟩, hcl⟩ := hw
  have hcr' : findDecl w.decls c = some (.recInfo r) := hcr
  obtain rfl : r.name = c := (findDecl_eq_some hcr').2
  obtain ⟨ι, η, s, Is, orders, S⟩ := recData_spec W.prog W.sub hcr' hrd hnm
    (fun mi hmi => by simpa [fieldsLast] using hfl mi hmi)
  have hlen : as.length = ι.recrEnd s := by
    rw [hl]
    obtain ⟨ι', η', s', os', hB', h1⟩ := EraseProof.ProgEnv.lookup_recr W.prog (OracleWhnf.findConst_sub W.sub hcr)
    rw [S.recr] at hB'
    simp only [Option.some.injEq, MBinding.recr.injEq] at hB'
    obtain ⟨rfl, e1, e2, -⟩ := hB'
    cases e1; cases e2
    exact h1
  obtain ⟨lsR, l, mo, A₀, mins, -, -, -, rfl, -⟩ := CasesWhred.trM_recr_inv S.recr hlen he
  obtain ⟨U, htyU⟩ := h.typed ht
  obtain ⟨-, hps, -, -, his, hmaj⟩ := Defeq.recr_typed W.wf htyU
  have h0 : ∀ t, ι.nctors t = 0 := fun t => by
    have h1 := S.nmin
    rw [hmin] at h1
    exact List.sum_eq_zero_iff.1 h1.symm _ (List.mem_ofFn.mpr ⟨t, rfl⟩)
  refine ErV.absurd h.cover (ab_empty W.wf h.wfC h0 hps his hmaj _) ?_
  rw [← h.len]; exact hcl

/-- **A cast.** -/
theorem cast_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name} {vs : List Lean.Level} {as : List Lean.Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : ∀ a ∈ as, ConstsIn Old a)
    (he : TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const c vs) as.toArray) t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    {r : RecursorVal} (hcr : findConst w.decls c = some (.recInfo r))
    (hl : as.length = r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) {tb : LBTerm}
    (hw : walkCast w rec r ls xs k as tb = true) : ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  unfold walkCast at hw
  split at hw
  case h_2 => cases hw
  rename_i iv minors j a1 a2 a3 am ab ah na tm' f ti hrd
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨hnm, hEq⟩, hfl⟩, hf⟩, hwm⟩, hwi⟩ := hw
  have hcr' : findDecl w.decls c = some (.recInfo r) := hcr
  obtain rfl : r.name = c := (findDecl_eq_some hcr').2
  obtain ⟨ι, η, s, Is, orders, S⟩ := recData_spec W.prog W.sub hcr' hrd hnm
    (fun mi hmi => by simpa [fieldsLast] using hfl mi hmi)
  have hns : ι.nsorts = 1 := by have := congrArg List.length S.inds; simpa using this.symm
  have hIs : ∀ t, (Is t).name = ``Eq := fun t => by
    have : Is t ∈ iv :: List.nil := by rw [S.inds]; exact List.mem_ofFn.mpr ⟨t, rfl⟩
    rw [List.mem_singleton.1 this]; exact hEq
  have hbO : ∀ t c, (((List.ofFn fun t => List.ofFn fun c => orders t c))[t.val]?.bind (·[c.val]?)) = some (orders t c) := by
    intro t c; simp
  have hBs := S.ind s
  rw [hIs] at hBs
  obtain ⟨ηq, hBq, hq⟩ := W.eq (by rw [hBs]; simp)
  rw [hBs] at hBq
  simp only [Option.some.injEq, MBinding.ind.injEq] at hBq
  obtain ⟨rfl, e1, e2⟩ := hBq
  cases e1; cases e2
  obtain ⟨lsR, l, mo, A₀, mins, hA, hmo, hwr, rfl, -⟩ := CasesWhred.trM_recr_inv S.recr (by rfl) he
  have hmok : ∀ t c, mo t c = orders t c := fun t c => Option.some.inj ((hmo t c).symm.trans (hbO t c))
  have hmins : mins = fun t c => A₀ (Metalean.IndSig.RecrBinder.case (s := 0) t c).resolve := by
    funext t c
    have := hwr t c
    rw [hmok, S.ident, wrapCase_range] at this
    exact (Except.ok.inj this).symm
  subst hmins
  obtain ⟨-, -, -, hmn₀, his₀, -⟩ := Defeq.recr_typed W.wf ht.choose_spec
  obtain ⟨U, htyU⟩ := h.typed ht
  have hcv := cvG_eqRec W.wf hq htyU C.eqs
  refine ErV.conv cvIn_gen h.cover ?_ hcv
  have hmT := h.typed ⟨_, hmn₀ 0 0⟩
  have hiT := h.typed ⟨_, his₀ 0⟩
  obtain ⟨m', hm', htm⟩ := hA (Metalean.IndSig.RecrBinder.case (s := 0) 0 0).resolve
  obtain ⟨b', hb', htb⟩ := hA (Metalean.IndSig.RecrBinder.index (s := 0) 0).resolve
  obtain rfl : am = m' := Option.some.inj hm'
  obtain rfl : ab = b' := Option.some.inj hb'
  have h₁ := hr h (ho am (by simp)) htm ⟨_, hmn₀ 0 0⟩ hwm
  have h₂ := hr (h.skip (tm us τ (A₀ (Metalean.IndSig.RecrBinder.case (s := 0) 0 0).resolve))) (ho ab (by simp)) htb ⟨_, his₀ 0⟩ hwi
  show ErV E (genSys E ρ N A) C _ (.letIn .anon (an tm') (.app (.app (an f) (an ti)) .box))
  rw [lbEqB_sound hf]
  refine ErV.letV cvIn_gen h.cover hmT hmT h₁ ?_
  obtain ⟨i, hi, hgi⟩ := h₂
  obtain ⟨e, he, hge⟩ := ErV.letV cvIn_gen (h.cover.letv _) hiT hmT ⟨i, hi, hgi⟩
    (.var (v := (Fin.last m).castSucc) (i := 1) ((Subst.extend_castSucc ..).trans (Subst.extend_last ..))
      ((Fin.snoc_castSucc (α := fun _ => Option (Mark ζ (Lab ζ) n)) _ _ _).trans
        (Fin.snoc_last (α := fun _ => Option (Mark ζ (Lab ζ) n)) _ _)) (by simp))
  refine ⟨e, he, .run (SimE.cast hL.fl hgi.closed hL.ev) ?_ hge⟩
  simp [closedn, closednD, castFix, hgi.closed]

/-- **A recursor with all its arguments.** -/
theorem recr_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name} {vs : List Lean.Level} {as : List Lean.Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : ∀ a ∈ as, ConstsIn Old a)
    (he : TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const c vs) as.toArray) t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    {r : RecursorVal} (hcr : findConst w.decls c = some (.recInfo r))
    (hl : as.length = r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) {tb : LBTerm}
    (hw : walkRec w rec r ls xs k (mkAppN (.const c vs) as.toArray) as tb = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  unfold walkRec at hw
  rw [Bool.or_eq_true, Bool.or_eq_true] at hw
  rcases hw with (hw | hw) | hw
  · exact empty_snd W h he ht hcr hl hw
  · exact cast_snd W hL hr h ho he ht hcr hl hw
  · exact recrD_snd W hr h ho he ht hcr hl hw

end step

end NaturalModel.E4.Gen
