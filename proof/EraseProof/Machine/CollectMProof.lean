import EraseProof.Machine.RunM

/-!
# The closure facts of the `.machine` fragment test

`collectDepsMachine_spec`: the result of a successful `collectDepsMachine` is a sub-environment of
the program that contains every constant it mentions, with injective kernames and block names, under
three hypotheses on the program (`CollectMHyp`): it
declares the roots that the test adds (`natMachineDeps`), none of its `@[extern]` leaves is named
`T.casesOn`, and the type of its `Nat.add` mentions `Nat`. The proof reads the run of
`closureM` (`closureM_ok`): the closure runs at `nat := .peano`, and `preDef?` and `axiomatized` do
not read `nat`; the value of an `@[extern]` leaf, which is axiomatized, and that of a definition with a compiled body are exempt
(`DepClosedA` at `valueUnread`).
`collectMSpec'_of` adds that `MachineSrc` holds of the resulting declarations.

Counterpart: none (MetaRocq's erasure takes a closed environment).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.CollectSpec EraseProof.CollectSub EraseProof.NonRec EraseProof.Extend
open Metalean (Defeq EnvWF)

namespace EraseProof.Machine

/-- **The hypotheses on the program** of the `.machine` closure facts. -/
def CollectMHyp (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) : Prop :=
  (∀ n ∈ natMachineDeps, n ∈ P.map (·.name)) ∧
  (∀ ci ∈ P, externLeaf view { cfg with nat := .peano } ci = true →
    ∀ T, ci.name ≠ .str T "casesOn") ∧
  (∃ ci ∈ P, ci.name = ``Nat.add ∧ ∀ cs, exprConsts { cfg with nat := .peano } ci.type = .ok cs →
    ``Nat ∈ cs)

/-- An `@[extern]` leaf is axiomatized. -/
theorem leaf_axiomatized {view : EnvView} {cfg : ErasureConfig} {ci : ConstantInfo}
    (h : externLeaf view { cfg with nat := .peano } ci = true) : axiomatized view cfg ci = true := by
  cases ci with
  | defnInfo d =>
    simp only [externLeaf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
    unfold axiomatized
    rw [show (ConstantInfo.defnInfo d).name = d.name from rfl]
    simp [ConstantInfo.all, h1, h2, h3]
  | _ => simp [externLeaf] at h

theorem leaf_false_of_ax {view : EnvView} {cfg : ErasureConfig} {ci : ConstantInfo}
    (h : axiomatized view cfg ci = false) : externLeaf view { cfg with nat := .peano } ci = false := by
  cases hl : externLeaf view { cfg with nat := .peano } ci
  · rfl
  · rw [leaf_axiomatized hl] at h; cases h

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-- **The closure facts of `collectDepsMachine`.** -/
theorem collectDepsMachine_spec {P decls : List ConstantInfo} {lps : List Name} {e : Lean.Expr}
    {t : Metalean.Expr ζ lps.length 0} {view : EnvView} {cfg : ErasureConfig}
    (henv : ProgEnv P ζ E B) (hview : ViewAgrees view P) (hpre : PreDefsB E B view cfg P)
    (he : TrM E B lps .nil List.nil e t) (hH : CollectMHyp P view cfg)
    (hS : MachineSrc E B lps (evalEnvOf view cfg P))
    (h : collectDepsMachine view cfg e = .ok decls) :
    SubEnv decls P ∧ DepClosedA decls (valueUnread view cfg) ∧
    (∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      axiomatized view cfg ci = false → ConstsIn (SibIn decls) pre) ∧
    (∀ ci ∈ decls, ∀ x, ReadExpr decls ci x → (valueUnread view cfg ci = false ∨ x = ci.type) →
      ConstsIn (SibIn decls) x) ∧
    ConstsIn (SibIn decls) e ∧ KernameInj decls ∧ BlockNamesInj decls ∧ ArityTypes decls ∧
    (∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true], (findDecl decls n).isSome) := by
  obtain ⟨hroots, hnc, ⟨na, hnaP, hnan, hnaty⟩⟩ := hH
  obtain ⟨cs, cases, hcs, hcl, -, hcol, hbc⟩ := collectDepsMachine_ok h
  obtain ⟨hsubP, -, -, -, hcov, hscan⟩ := closureM_ok (cfg := { cfg with nat := .peano }) henv hview
    (hpre.names henv) hcl nofun
    (fun n hn => by
      rcases List.mem_append.1 hn with hn | hn
      · exact (TrM.namesIn henv he).exprConsts hcs n hn
      · exact hroots n hn) List.nodup_nil nofun
  have hr : RunM P view { cfg with nat := .peano } decls cases :=
    ⟨ProgEnv.names_closed henv, hview, hsubP, hscan⟩
  have covIn : ∀ n, Covered view { cfg with nat := .peano } decls n → (findDecl decls n).isSome = true :=
    fun n h => findDecl_isSome_iff.2 h.mem
  have covSib : ∀ n, Covered view { cfg with nat := .peano } decls n → SibIn decls n := by
    intro n hc
    refine ⟨findDecl_isSome_iff.2 hc.mem, fun rv hrv => ⟨fun T' hT' => ?_,
      fun T₀ Ts iv₀ _ hT₀ hnn => absurd (henv.numNested_of_mem (hsubP _ (findDecl_eq_some hT₀).1))
        hnn⟩⟩
    obtain ⟨y, hy, hyd, hck⟩ := hr.cov hc
    rw [hy] at hrv
    cases hrv
    exact findDecl_isSome_iff.2 (hr.rec_sibs hyd (hck rv rfl) T' hT').mem
  -- the reads that the semantics makes
  have hread : ∀ ci ∈ decls, ∀ x, ReadExpr decls ci x →
      (valueUnread view cfg ci = false ∨ x = ci.type ∨ ∃ T, ci.name = .str T "casesOn") →
      ∃ xs, exprConsts { cfg with nat := .peano } x = .ok xs ∧
        ∀ n ∈ xs, Covered view { cfg with nat := .peano } decls n := by
    intro ci hci x hx hl
    refine hr.read hci hx ?_
    rcases hl with hax | hty | ⟨T, hT⟩
    · obtain ⟨hax, hp⟩ := valueUnread_false hax
      refine .inl ⟨leaf_false_of_ax hax, Bool.eq_false_iff.2 fun hc => ?_⟩
      obtain ⟨d, rfl, hs, -, hn⟩ := compiledLeaf_iff.1 hc
      rcases hp with hp | hp
      · have hp' : preDef? view { cfg with nat := .peano } (.defnInfo d) = none := hp
        rw [hp'] at hs; cases hs
      · exact hn hp
    · exact .inr hty
    · refine .inl ⟨Bool.eq_false_iff.2 fun hlf => hnc ci (hsubP ci hci) hlf T hT, Bool.eq_false_iff.2 fun hc => ?_⟩
      obtain ⟨d, rfl, -, hn, -⟩ := compiledLeaf_iff.1 hc
      exact hn T hT
  -- the five names
  have hin : ∀ n ∈ [``Nat.zero, ``Nat.succ, ``Bool, ``Bool.false, ``Bool.true],
      (findDecl decls n).isSome := by
    have hind : ∀ {C T : Name} {cv : ConstructorVal}, findDecl P C = some (.ctorInfo cv) →
        cv.induct = T → Covered view { cfg with nat := .peano } decls T →
        (findDecl decls C).isSome := by
      intro C T cv hC hT hcovT
      obtain ⟨iv, hiv, hmem⟩ := SimInd.ctor_listed henv hC
      rw [hT] at hiv
      have hivP := (findDecl_eq_some hiv).1
      have hname : iv.name = T := (findDecl_eq_some hiv).2
      have hI : .inductInfo iv ∈ decls :=
        hr.ind_of_view (by rw [← hname]; exact hview _ hivP) hcovT
      exact covIn _ ((hr.ind_reads hI).1 C hmem)
    obtain ⟨hid, ⟨cf, hcf, -, hcfi, -⟩, ⟨ct, hct, -, hcti, -⟩⟩ := hS.boolDecl
    obtain ⟨⟨cz, hcz, -, hczi, -⟩, ⟨cs', hcs', -, hcsi, -⟩⟩ := hS.natDecl
    have hBool : Covered view { cfg with nat := .peano } decls ``Bool :=
      hcov _ (List.mem_append_right _ (by simp [natMachineDeps]))
    -- `Nat` through the type of `Nat.add`
    have hNat : Covered view { cfg with nat := .peano } decls ``Nat := by
      have hadd : Covered view { cfg with nat := .peano } decls ``Nat.add :=
        hcov _ (List.mem_append_right _ (by simp [natMachineDeps]))
      obtain ⟨y, hy, hyn, -⟩ := hadd
      have hyna : y = na := eq_of_name hview (hsubP y hy) hnaP (hyn.trans hnan.symm)
      subst hyna
      obtain ⟨xs, hxs, hxc⟩ := hread y hy _ (.inl rfl) (.inr (.inl rfl))
      exact hxc _ (hnaty xs hxs)
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact hind hcz hczi hNat
    · exact hind hcs' hcsi hNat
    · exact covIn _ hBool
    · exact hind hcf hcfi hBool
    · exact hind hct hcti hBool
  refine ⟨fun ci hci => findDecl_of_view hview (hsubP ci hci),
    fun ci hci => ⟨fun x hx hl => ?_, fun n hn => ?_, fun iv hiv n hn => ?_, fun cv hcv => ?_,
      fun R hR n hn => ?_⟩, fun ci hci p hp hcas hax => ?_, fun ci hci x hx hl => ?_, ?_,
    KernameInj.of_findCollision hcol, BlockNamesInj.of_findBlockCollision hbc, ?_, hin⟩
  · obtain ⟨xs, hxs, hxc⟩ := hread ci hci x hx hl
    exact ConstsIn_mono (fun c hc => covIn c (hxc c hc)) (exprConsts_ok hxs).1
  · rcases hr.scan ci hci with (⟨ns, ro, hcs', hns, -⟩ | ⟨R, rfl, -⟩) | ⟨hleaf, -⟩ | ⟨-, ns, hns, hc⟩
    · rcases (closureStep_spec hcs').2.2.1 n hn with h | h
      · exact covIn n (hns n h)
      · rw [h, hr.fd hci]; rfl
    · simp only [ConstantInfo.all, List.mem_singleton] at hn
      rw [hn, hr.fd hci]; rfl
    · cases ci with
      | defnInfo d =>
        simp only [externLeaf, Bool.and_eq_true, beq_iff_eq] at hleaf
        have hall : d.all = [d.name] := hleaf.1.2
        simp only [ConstantInfo.all, hall, List.mem_singleton] at hn
        rw [hn, show d.name = (ConstantInfo.defnInfo d).name from rfl, hr.fd hci]; rfl
      | _ => simp [externLeaf] at hleaf
    · obtain ⟨-, ty, ps, -, rfl, -⟩ := compiledReads_ok hns
      exact covIn n (hc n (List.mem_append_right _ hn))
  · subst hiv
    exact covIn n ((hr.ind_reads hci).1 n hn)
  · subst hcv
    obtain ⟨ns, ro, hcs', hns, -⟩ := hr.scanned hci nofun rfl rfl
    exact covIn _ (hns _ ((closureStep_spec hcs').2.2.2.2.2.2.1 cv rfl))
  · subst hR
    exact covIn n (hr.recr_all hci n hn)
  · obtain ⟨ps, hps, hpc⟩ := hr.readPre hci hp hcas (leaf_false_of_ax hax)
    exact ConstsIn_mono (fun c hc => covSib c (hpc c hc)) (exprConsts_ok hps).1
  · obtain ⟨xs, hxs, hxc⟩ := hread ci hci x hx (hl.elim .inl fun h => .inr (.inl h))
    exact ConstsIn_mono (fun c hc => covSib c (hxc c hc)) (exprConsts_ok hxs).1
  · exact ConstsIn_mono (fun c hc => covSib c (hcov c (List.mem_append_left _ hc)))
      (exprConsts_ok hcs).1
  · rintro iv ⟨ci, hci, rfl⟩
    obtain ⟨ns, ro, hcs', -⟩ := hr.scanned hci nofun rfl rfl
    obtain ⟨-, -, b, hb⟩ := (declExclusion_ok (closureStep_spec hcs').1).2.2.2.2.1 iv rfl
    obtain ⟨n, u, hsh, -⟩ := sortDecided_ok hb
    rw [hsh]; rfl

/-- **The closure facts of `collectDepsMachine`, with `MachineSrc` for the resulting declarations.** -/
theorem collectMSpec'_of {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {lps : List Name} {e : Lean.Expr} {view : EnvView}
    {cfg : ErasureConfig} {t : Metalean.Expr ζ lps.length 0}
    (henv : ProgEnv P ζ E B) (hview : ViewAgrees view P) (hpre : PreDefsB E B view cfg P)
    (he : TrM E B lps .nil List.nil e t) (hH : CollectMHyp P view cfg)
    (hS : MachineSrc E B lps (evalEnvOf view cfg P))
    (hcd : collectDepsMachine view cfg e = .ok decls) :
    SubEnv decls P ∧ DepClosedA decls (valueUnread view cfg) ∧
    (∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      axiomatized view cfg ci = false → ConstsIn (SibIn decls) pre) ∧
    (∀ ci ∈ decls, ∀ x, ReadExpr decls ci x → (valueUnread view cfg ci = false ∨ x = ci.type) →
      ConstsIn (SibIn decls) x) ∧
    ConstsIn (SibIn decls) e ∧ KernameInj decls ∧ BlockNamesInj decls ∧ ArityTypes decls ∧
    MachineSrc E B lps (evalEnvOf view cfg decls) := by
  obtain ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, hin⟩ :=
    collectDepsMachine_spec henv hview hpre he hH hS hcd
  exact ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, MachineSrc.restrictA hsub hcl hin hS⟩

/-- **K1, the front form, with the hypotheses on the program**: `K1_front_statement'` with
`CollectMHyp` added to the precondition. -/
def K1_front_statement'' : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    MachineSrc p.E p.B p.lps p.σ → CollectMHyp p.P p.view p.cfg → frontM p = .ok q →
      WfLB q ∧ ∀ n, LeanMNP.Eval p n → LBoxN.Eval q n

/-- `K1_front_statement''` over the compiler `frontMP` (`erasePure`, the pinned `frontM` before
the first form). It is false (`NV.not_K1_front_statement''`, at `Nat.ble 1 2`). -/
def K1_front_statementP'' : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    MachineSrc p.E p.B p.lps p.σ → CollectMHyp p.P p.view p.cfg → frontMP p = .ok q →
      WfLB q ∧ ∀ n, LeanMNP.Eval p n → LBoxN.Eval q n

/-- **K1, the front form over `frontMP`, from the simulation and the erasure statements** (no
hypothesis on the closure is left: `collectMSpec'_of`). Its hypothesis
`erasePure_erasesM_statement'` is false (`NV.not_erasePure_erasesM_statement'`); the form over
the pinned `frontM` is `K1_front_of''D` (`FrontD.lean`). -/
theorem K1_front_of'' (h1 : erases_correct_M_statement') (h2 : erasePure_erasesM_statement') :
    K1_front_statementP'' := by
  intro p q hp hnat hS hH hq
  unfold frontMP at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · cases hq
    obtain ⟨lenv', tb', hpq, her, hdeps, hlc, hwf, hL⟩ :=
      h2 hp.henv hp.hwf hp.hview hp.hpre hnat hp.he hp.hty hcd hep
    cases hpq
    obtain ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, hS'⟩ :=
      collectMSpec'_of hp.henv hp.hview hp.hpre hp.he hH hS hcd
    refine ⟨hwf, fun n ⟨v, hev, hnum⟩ => ?_⟩
    obtain ⟨hev', -⟩ := SrcEvalM.restrictA hsub hcl hpcl hscl
      (fun _ _ h => SimInd.ctor_listed hp.henv h) (res_in hsub
        (collectDepsMachine_spec hp.henv hp.hview hp.hpre hp.he hH hS hcd).2.2.2.2.2.2.2.2
        hS.boolDecl) hc hev
    have H := MachineEnv.of hS' hL
    obtain ⟨vb, hvb, hevb⟩ :=
      h1 hp.henv hp.hwf hsub hinj hbinj harity hlc hS'.boolDecl H hp.he hp.hty her hdeps hev'
    have hnum' : v = .lit (.natVal n) := hnum
    subst hnum'
    have hvv := Middle.LBoxNat.evalS_idem H.rgood hevb
    have henc := erasesM_case_lit H.table H.natNE H.add H.shl n vb hvb
    have := AsmNat.LBEvalD.deterministic henc.toD hvv.toD
    rw [← this] at hevb
    exact hevb
  · cases hq

/-- **K1 as a pass** with `pre := FrontHyp ∧ nat = .machine ∧ MachineSrc ∧ CollectMHyp`,
`post := WfLB`, no Boolean check, the value relation the identity on numbers. -/
def k1PassM'' (H : K1_front_statement'') : PassI LeanMNP LBoxN where
  Err := EraseError
  compile := frontM
  pre p := FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
    CollectMHyp p.P p.view p.cfg
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq => (H _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hq).1
  correct := fun {p q n} hp hq hv => ⟨n, (H p q hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hq).2 n hv, rfl⟩

/-- `k1PassM''` over the compiler `frontMP` (`erasePure`). -/
def k1PassMP'' (H : K1_front_statementP'') : PassI LeanMNP LBoxN where
  Err := EraseError
  compile := frontMP
  pre p := FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
    CollectMHyp p.P p.view p.cfg
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq => (H _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hq).1
  correct := fun {p q n} hp hq hv => ⟨n, (H p q hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hq).2 n hv, rfl⟩

/-- **K1 as a pass over `frontMP`, from the open cases of the simulation and the erasure
statement.** -/
def k1PassM_open
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesM E B lps σ lenv)
    (h2 : erasePure_erasesM_statement') : PassI LeanMNP LBoxN :=
  k1PassMP'' (K1_front_of'' (erases_correct_M_of hO) h2)

end EraseProof.Machine
