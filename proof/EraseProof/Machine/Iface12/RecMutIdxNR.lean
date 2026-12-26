import EraseProof.Machine.Iface10.RecMutNR
import EraseProof.Machine.Iface12.RecMutIdxSide

/-!
# The recursor step at a mutual block with indices

`visitRecNR_spec_mutIdx`: a successful run of `visitRec` on a typed spine of the recursor of a member
of a mutual block, with or without indices, whose induction hypotheses take no arguments, erases the
spine (relations `ErasesMR` and `ErasesDepsMR`, states `StateOKMX` with a state predicate `R`). The
proof uses the shapes of the minors (`rec_minors_mutIdx`), the members (`recMembers_okP`), the
closedness of the fixpoint (`recFix_closed_mutIdx`), its dependencies (`deps_recFix_mutIdxMR`) and the
side conditions (`rec_side_mutIdx`). The erased index arguments come before the major premise
(`ErasesMR.recLet` with its index list). The typing of the arguments is the premise `hargs`.

Counterpart: none in MetaRocq.
-/

open Lean Erasure EraseProof EraseProof.Steps EraseProof.RecFix EraseProof.MutFrag
open EraseProof.TravFrame AsmNat Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface12

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M StateLemmas EraseProof.StepsG EraseProof.Machine.Iface10

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- The dependencies of the fixpoint of a block with indices are erased when its inductives' are.
Counterpart: MetaRocq's `erases_deps_tFix`, `erases_deps_tCase`
(`MR E/Extract.v:334, 352`). -/
theorem deps_recFix_mutIdxMR {σ : EvalEnv} {lenv : GlobalDeclarations} {N npars : Nat}
    {direct : Bool} {members : List RecMember} {j : Nat} (hok : MembersOKI N members)
    (hind : ∀ mem ∈ members, IndIdOf σ mem.name = some mem.indid ∧ ErasesInd E B σ lenv mem.name) :
    ErasesDepsMR E B σ lenv (recFix N npars direct members j) := by
  rw [recFix_eq]
  set n := members.length
  have halt : ∀ k c, ErasesDepsMR E B σ lenv (altGM (headMI N n k) (callMI members k) c).2 := by
    rintro k ⟨gi, mi, mask⟩
    simp only [altGM, recAltSM, headMI, callMI]
    refine depsMR_mkApps_of .bvar fun a ha => ?_
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha; exact .bvar
    · obtain ⟨h, -, rfl⟩ := List.mem_map.1 ha
      refine .app (depsMR_mkApps_of .bvar fun b hb => ?_) .bvar
      rw [(List.mem_replicate.1 hb).2]
      exact .box
  have hlam : ∀ (xs : List BinderName) (b : LBTerm), ErasesDepsMR E B σ lenv b →
      ErasesDepsMR E B σ lenv (xs.foldr .lambda b) := by
    intro xs; induction xs with
    | nil => exact fun _ h => h
    | cons y ys ih => exact fun b h => .lambda (ih b h)
  refine .fix fun d hd => ?_
  obtain ⟨mem, hmem, rfl⟩ := List.mem_map.1 hd
  obtain ⟨-, hcs⟩ := hok mem hmem
  obtain ⟨hid, hi⟩ := hind mem hmem
  dsimp only
  rw [innerS_congr (fun c hc => altF_simpleMI N (mem.binders.length - 1) members (hcs c hc).1),
    ← List.foldr_map (f := binderNameOf) (g := fun x b => LBTerm.lambda x b)]
  refine hlam _ _ ?_
  unfold innerS
  split
  · rename_i c _
    rw [RecEval.foldl_app_eq_mkApps]
    refine depsMR_mkApps_of ?_ fun a ha => by rw [(List.mem_replicate.1 ha).2]; exact .box
    exact hlam _ _ (halt _ c)
  · exact .case hid hi .bvar fun br hbr => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hbr
      exact halt _ c

/-- **The recursor step of a mutual block with indices at the restricted hypothesis**: for the recursor of a member of a block whose minors' induction hypotheses take no
arguments (`hbnd`), `T ≠ Nat`, outside the cases the eraser keeps as constants (`hnsc`), with
typed arguments (`hargs`), a successful run of `visitRec` erases the spine by `ErasesMR.recLet`,
the erased indices applied to the fixpoint before the major premise. Counterpart:
none. -/
theorem visitRecNR_spec_mutIdx (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x)) {fuel : Nat}
    (ih : ∀ m ≤ fuel, ∀ e, ExprSpecNR E B view cfg decls R Q m e) {c : Name} {us : List Level} {rv : RecursorVal}
    {T : Name} {iv : InductiveVal} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hTN : T ≠ ``Nat)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hivT : findDecl decls T = some (.inductInfo iv))
    (hbnd : ∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors) → ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hnsc : recStaysConstant cfg.nat rv ivs cvs = false)
    (hlp : rv.levelParams.length ≠ iv.levelParams.length)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {e : Lean.Expr} {t : Metalean.Expr ζ lps.length n} (hfn : e.getAppFn = .const c us)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ U, E[Γ] ⊢ t : U)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hargs : ∀ a ∈ Steps.spineArgs e, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hfa : ∀ a ∈ Steps.spineArgs e, FixUs tc lps a)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (hrun : (visitRec (m := PureM) fuel rv e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hallN : rv.all ≠ [``Nat] := by
    intro h; rw [h] at hT; exact hTN (List.mem_singleton.1 hT)
  have har : (arityShape iv.type).isSome :=
    hG.arity iv ⟨_, (findDecl_eq_some hivT).1, rfl⟩
  obtain ⟨U, hU⟩ := ht
  cases fuel with
  | zero => rw [visitRec] at hrun; cases hrun
  | succ fuel =>
  rw [visitRec, runPure_bind] at hrun
  obtain ⟨⟨⟨ivs, st₁⟩, ps₁⟩, hivs0, hr1⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hivs, rfl, rfl⟩ := mapM_run_lookup (g := (evalEnvOf view cfg decls).indOf?)
    (fun x st ps b st' ps' h => by
      rw [runPure_bind] at h
      obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨hci, rfl, rfl⟩ := getConst_run h1
      cases ci <;> cases h
      refine ⟨?_, rfl, rfl⟩
      simp only [EvalEnv.indOf?, evalEnvOf]
      rw [show findDecl decls x = _ from hci]) _ hivs0
  dsimp only at hr1
  rw [runPure_bind] at hr1
  obtain ⟨⟨⟨cvs', st₂⟩, ps₂⟩, hcvs0, hr2⟩ := OracleWhnf.ok_of_bind hr1
  obtain ⟨hcvs, rfl, rfl⟩ := mapM_run_lookup (g := (evalEnvOf view cfg decls).ctorOf?)
    (fun x st ps b st' ps' h => by
      rw [runPure_bind] at h
      obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨hci, rfl, rfl⟩ := getConst_run h1
      cases ci <;> cases h
      refine ⟨?_, rfl, rfl⟩
      simp only [EvalEnv.ctorOf?, evalEnvOf]
      rw [show findDecl decls x = _ from hci]) _ hcvs0
  dsimp only at hr2
  have hblk' : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs') := by
    unfold EvalEnv.recBlock?
    rw [hivs]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hcvs]
    rfl
  rw [hblk] at hblk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
  rw [runPure_read_bind, hctx.config, hnsc] at hr2
  simp only [Bool.false_eq_true, ↓reduceIte] at hr2
  cases hsh : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
  | none => rw [hsh] at hr2; cases hr2
  | some mm =>
  obtain ⟨motives, minors⟩ := mm
  rw [hsh] at hr2
  dsimp only at hr2
  obtain ⟨hmolen, hmo1, hivlen, hminl, hmc, hmin⟩ := rec_minors_mutIdx
    (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk hsh
  have hmaj : rv.getMajorInduct = T :=
    MutFrag.major_induct_mut (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk
  obtain ⟨hivd, hcvd⟩ := MutFrag.recBlock_facts hblk
  have hirr : tc.config.remove_irrel_constr_args = false := by
    rw [hctx.config]; exact hG.irr iv ⟨_, (findDecl_eq_some hivT).1, rfl⟩
  have hph : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
      PhaseIDecl view tc.config (evalEnvOf view cfg decls).decls ci := by
    rw [hctx.config]; exact hG.phase
  -- the loop over the block's members
  rw [runPure_bind] at hr2
  obtain ⟨⟨⟨s3, st₃⟩, ps₃⟩, hloop, hr3⟩ := OracleWhnf.ok_of_bind hr2
  have hQ := forIn_run (tc := tc) (pc := ⟨decls, view⟩)
    (Q := fun (rest : List InductiveVal) (b : Array RecMember × Nat × List (List Name))
        (st' : ErasureState) (ps' : PureState) =>
      b.2.2.length = rest.length ∧
      recMembers (evalEnvOf view cfg decls) minors 0 ivs motives =
        (recMembers (evalEnvOf view cfg decls) minors b.2.1 rest b.2.2).map (b.1.toList ++ ·) ∧
      (StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st₂.gdecls st'.gdecls) ∧ ps' = ps₂ ∧
      ∃ pre, ivs = pre ++ rest ∧ ∀ iv' ∈ pre, ∃ q, st'.inductives[iv'.name]? = some q)
    ?_ ivs (#[], 0, motives) st₂ ps₂ s3 st₃ ps₃
    ⟨by simp [hmolen], by simp, ⟨hok, LenvExt.refl⟩, rfl, [], by simp, by simp⟩ hloop
  rotate_left
  · rintro x rest ⟨mem, gi, strm⟩ stx psx r stx' psx' ⟨hlen, hrm, hgr, hps, pre, hpre, hreg⟩ h
    dsimp only at hlen hrm hgr hps
    obtain ⟨xs, strm', rfl⟩ : ∃ xs strm', strm = xs :: strm' := by
      cases strm with
      | nil => simp at hlen
      | cons xs strm' => exact ⟨xs, strm', rfl⟩
    simp only [Std.Stream.next?] at h
    rw [runPure_bind] at h
    obtain ⟨⟨⟨⟨indid, masks⟩, st₅⟩, ps₅⟩, hreg0, hy⟩ := OracleWhnf.ok_of_bind h
    cases hy
    have hxd : findDecl decls x.name = some (.inductInfo x) :=
      hivd x (by rw [hpre]; exact List.mem_append_right _ (.head _))
    obtain ⟨hok₅, hext₅, hcon₅, hid, hmasks⟩ := register_inductive_okX hG.prog hG.wf hG.sub hgr.1
      rfl (hctx.config ▸ hG.irr x ⟨_, (findDecl_eq_some hxd).1, rfl⟩) (hctx.config ▸ hG.phase)
      hG.bn hxd hreg0
    have hps₅ : ps₅ = psx := KeepsPS.register_inductive x _ _ _ _ _ _ hreg0
    subst hps₅
    have hmasks' : x.ctors.mapM (fun c => (ctorFields (evalEnvOf view cfg decls) c).map fun k =>
        (Array.replicate k .keep : ConstructorArgMask)) = some masks := by
      refine mapM_of_get hmasks.1 fun ci cn hcn => ?_
      have hcm : cn ∈ ivs.flatMap (·.ctors) := by
        rw [hpre, List.flatMap_append]
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, .head _, List.mem_of_getElem? hcn⟩)
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
      obtain ⟨cv, hfd, -⟩ := hcvd k cn hk
      have hfd' : findDecl decls cn = some (.ctorInfo cv) := hfd
      rw [hmasks.2 ci cn cv hcn hfd]
      simp [ctorFields, evalEnvOf, hfd']
    refine ⟨_, rfl, by simpa using hlen, ?_, ⟨hok₅, LenvExt.trans hgr.2 hext₅⟩, hps, pre ++ [x],
      by simp [hpre], ?_⟩
    · rw [hrm]
      simp only [recMembers, hid, hmasks', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      cases recMembers (evalEnvOf view cfg decls) minors (gi + x.ctors.length) rest strm' with
      | none => rfl
      | some l => simp
    · intro iv' hiv'
      rcases List.mem_append.1 hiv' with hiv' | hiv'
      · obtain ⟨q, hq⟩ := hreg iv' hiv'
        exact register_inductive_keeps hG.prog hG.sub rfl hirr hph hxd hreg0 hq
      · obtain rfl := List.mem_singleton.1 hiv'
        exact ⟨_, register_inductive_mem (σ := evalEnvOf view cfg decls) hG.prog hG.sub rfl
          hirr hph hxd hreg0⟩
  obtain ⟨-, hrm0, hgr₅, rfl, pre, hpre, hmem₅⟩ := hQ
  simp only [List.append_nil] at hpre
  subst hpre
  have hrm : recMembers (evalEnvOf view cfg decls) minors 0 ivs motives = some s3.1.toList := by
    rw [hrm0]; simp [recMembers]
  dsimp only at hr3
  rw [runPure_bind] at hr3
  obtain ⟨⟨⟨jx, st₆⟩, ps₆⟩, hj0, hr4⟩ := OracleWhnf.ok_of_bind hr3
  obtain ⟨hj, rfl, rfl⟩ := getOrFail_run hj0
  rw [hmaj] at hj
  dsimp only at hr4
  -- the recursor's declared type is a `Π`-telescope of its arity
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hcr
  obtain ⟨ι, η, s, os, hB, harity⟩ := hG.prog.lookup_recr hcP
  obtain ⟨rv', hrv', hpk⟩ := OracleInfer.ProgEnv.recrType hG.prog hcP hB
  cases hrv'
  have hR₅ : R st₆ tc.fixvars := hRk _ _ _ hok hgr₅.1 hgr₅.2 hR
  refine (fun h => ⟨h.1, h.2.1, h.2.2.1, LenvExt.trans hgr₅.2 h.2.2.2.1, h.2.2.2.2⟩)
    (withAppEtaNR_spec
    (R := fun st fv => R st fv ∧ ∀ iv' ∈ ivs, ∃ q, st.inductives[iv'.name]? = some q)
    (ci := .recInfo rv) hG hQfv hcr
    (by simp [specialArity, evalEnvOf, hcr]) (harity ▸ hpk) ?_ hfn hctx hargs hfa hgr₅.1
    ⟨hR₅, hmem₅⟩ he ⟨U, hU⟩ hr4)
  -- the saturated spine
  intro lps' n' Γ' Δ' st₁ st₁' tc' ps₁ ps₁' r' as hctx' hargs' hfa' hlen' hok' hRI' hsp' hrun'
  beta_reduce at hrun'
  obtain ⟨t', U', he', hU'⟩ := hsp'
  obtain ⟨hR', hI'⟩ := hRI'
  obtain ⟨hss, hdir⟩ := rec_side_mutIdx (view := view) (cfg := cfg) hG.prog hG.wf hG.sub hcr hT hcT
    hblk hivT hlp har hnsc hctx'.wf hctx'.locals hctx'.nobv hlen' he' hU'
  -- the major premise
  rw [runPure_bind] at hrun'
  obtain ⟨⟨⟨mj, st₇⟩, ps₇⟩, hm0, hr6⟩ := OracleWhnf.ok_of_bind hrun'
  obtain ⟨hmj, rfl, rfl⟩ := getOrFail_run hm0
  dsimp only at hr6
  rw [runPure_read_bind, runPure_read_bind, runPure_bind, runPure_liftM, typeLevel_run] at hr6
  rcases hTL : Pure.typeLevel ⟨decls⟩ oracleFuel tc'.locals mj with err | u
  · rw [hTL] at hr6; cases hr6
  rw [hTL] at hr6
  dsimp only [Except.map] at hr6
  rw [ok_bind', ok_bind'] at hr6
  dsimp only at hr6
  -- the arguments
  have hsubQ : ∀ l : List Lean.Expr, (∀ a ∈ l, a ∈ as) → ∀ a ∈ l,
      Q a ∧ ∃ a', TrM E B lps' Γ' Δ' a a' ∧ ∃ A, E[Γ'] ⊢ a' : A :=
    fun l hl a ha => hargs' a (hl a ha)
  have hsubF : ∀ l : List Lean.Expr, (∀ a ∈ l, a ∈ as) → ∀ a ∈ l, FixUs tc' lps' a :=
    fun l hl a ha => hfa' a (hl a ha)
  -- the minor premises
  rw [runPure_bind] at hr6
  obtain ⟨⟨⟨ms, st₈⟩, ps₈⟩, hms, hr7⟩ := OracleWhnf.ok_of_bind hr6
  rw [show ((as).toArray.extract (rv.numParams + rv.numMotives)
      (rv.numParams + rv.numMotives + rv.numMinors)).toList =
      ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors by simp] at hms
  have hmsub : ∀ a ∈ ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors,
      a ∈ as := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
  obtain ⟨hlenm, hersm, hdepsm, hok₈, hx₈, hn₈⟩ := visitExpr_mapMNR hRk
    (fun e => ih fuel (by omega) e) hctx' (hsubQ _ hmsub) (hsubF _ hmsub) hok' hR' hms
  have hR₈ : R st₈ tc'.fixvars := hRk _ _ _ hok' hok₈ hx₈ hR'
  dsimp only at hr7
  rw [runPure_bind] at hr7
  obtain ⟨⟨⟨app, st₉⟩, ps₉⟩, happ, hr8⟩ := OracleWhnf.ok_of_bind hr7
  -- the shapes
  have hlenmin : minors.length = rv.numMinors := by
    rw [recShape_length hsh, List.length_map, hmc]
  have hmj' : (as)[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]? = some mj := by
    simpa using hmj
  obtain ⟨hd1, hd2⟩ := hdir mj u hmj' hTL
  -- the members of the fixpoint
  have hn : s3.1.toList.length = ivs.length :=
    MutFrag.recMembers_length ivs motives 0 _ hmolen.symm hrm
  have hMOK : MembersOKI rv.numMinors s3.1.toList := by
    intro mem hmem
    obtain ⟨h1, h2⟩ := recMembers_okGI (n := ivs.length) (cvs := cvs) hmin
      (hbnd _ _ hsh) (SimRec.recShape_ih_field_lt hsh) ivs motives 0 _ hmo1 hcvd hrm mem hmem
    refine ⟨h1, fun c hc => ?_⟩
    obtain ⟨h3, h4⟩ := h2 c hc
    exact ⟨hn ▸ h3, hlenmin ▸ h4⟩
  have hcF := recFix_closed_mutIdx (npars := rv.numParams) (direct := !u.isNeverZero)
    (j := jx) hMOK
  have hRF : RecFixOf E B (evalEnvOf view cfg decls) rv us minors
      (recFix rv.numMinors rv.numParams (!u.isNeverZero) s3.1.toList jx) :=
    ⟨ivs, cvs, motives, _, T, iv, jx, !u.isNeverZero, hblk, hsh, hlenmin, hrm, hmaj, hivT,
      hj, fun h => hd1 (by simpa using h), fun h iv' hiv' h1 => fieldsErasable_of_phaseA hG.prog hG.sub hG.deps
        (recBlock?_found hblk iv' hiv')
        (hG.phase _ (findDecl_eq_some (recBlock?_found hblk iv' hiv')).1) h1
        (hd2 (by simpa using h) iv' hiv' h1), hss,
      rfl, hcF.1, hcF.2⟩
  -- the fixpoint's dependencies
  have hdepsF : ErasesDepsMR E B (evalEnvOf view cfg decls) st₈.gdecls
      (recFix rv.numMinors rv.numParams (!u.isNeverZero) s3.1.toList jx) :=
    deps_recFix_mutIdxMR hMOK fun mem hmem => by
      obtain ⟨hid, iv', hiv', hname⟩ := MutFrag.recMembers_indid ivs motives 0 _ hrm mem hmem
      obtain ⟨q, hq⟩ := hI' iv' hiv'
      refine ⟨hid, ?_⟩
      rw [hname]
      exact StateLemmas.ErasesInd.ext hx₈ (hok'.inductives iv'.name _ hq).2.1
  cases fuel with
  | zero => rw [visitAppArgs] at happ; cases happ
  | succ j =>
  rw [show (as).toArray.extract (rv.numParams + rv.numMotives + rv.numMinors)
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) =
      (((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
        (rv.numIndices + 1)).toArray by simp; congr 1; omega] at happ
  have hisub : ∀ a ∈ ((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
      (rv.numIndices + 1), a ∈ as := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
  obtain ⟨as', rfl, hlena, hersa, hdepsa, hok₉, hx₉, hn₉⟩ := visitAppArgs_listNR hRk
    (fun b _ => ih j (by omega) b) (fun b hb => ⟨(hsubQ _ hisub b hb).1, hsubF _ hisub b hb⟩)
    (fun b hb => (hsubQ _ hisub b hb).2) (hctx'.mono hn₈) hok₈ hR₈ hdepsF happ
  have hR₉ : R st₉ tc'.fixvars := hRk _ _ _ hok₈ hok₉ hx₉ hR₈
  dsimp only at hr8
  rw [show (as).toArray.extract
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) =
      ((as).drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)).toArray
      by simp] at hr8
  have hxsub : ∀ a ∈ (as).drop (rv.numParams + rv.numMotives + rv.numMinors +
      rv.numIndices + 1), a ∈ as := fun a ha => List.mem_of_mem_drop ha
  have hlets : ∀ (zs : List (LBTerm × RecMinor)) (b : LBTerm),
      (∀ p ∈ zs, ErasesDepsMR E B (evalEnvOf view cfg decls) st₉.gdecls p.1) →
      ErasesDepsMR E B (evalEnvOf view cfg decls) st₉.gdecls b →
      ErasesDepsMR E B (evalEnvOf view cfg decls) st₉.gdecls
        (zs.foldr (fun x b => LBTerm.letIn (binderNameOf x.2.name) x.1 b) b) := by
    intro zs b hz hb
    induction zs with
    | nil => exact hb
    | cons z zs ih => exact .letIn (hz z (.head _)) (ih fun p hp => hz p (.tail _ hp))
  obtain ⟨ex', rfl, hlenx, hersx, hdepsx, hokx, hxx, hnx⟩ := visitAppArgs_listNR hRk
    (fun b _ => ih j (by omega) b) (fun b hb => ⟨(hsubQ _ hxsub b hb).1, hsubF _ hxsub b hb⟩)
    (fun b hb => (hsubQ _ hxsub b hb).2) (hctx'.mono (Nat.le_trans hn₈ hn₉)) hok₉ hR₉
    (hlets _ _ (fun p hp => ErasesDepsMR.ext hx₉ (hdepsm p.1 (List.of_mem_zip hp).1)) hdepsa) hr8
  -- the indices, the major premise and the arguments
  have hidx : ((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take (rv.numIndices + 1) =
      ((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take rv.numIndices ++ [mj] := by
    rw [List.take_add_one, List.getElem?_drop, hmj']
    rfl
  have hlenis : (((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
      rv.numIndices).length = rv.numIndices := by
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨is', a', rfl⟩ : ∃ is' a', as' = is' ++ [a'] := by
    have hl : as'.length = rv.numIndices + 1 := by
      rw [← hlena, hidx, List.length_append, hlenis, List.length_singleton]
    cases as' using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton l x _ => exact ⟨l, x, rfl⟩
  have hlenis' : is'.length = rv.numIndices := by
    have := hlena
    rw [hidx, List.length_append, List.length_append, hlenis] at this
    simp at this; omega
  have hera : ErasesMR E B lps' (evalEnvOf view cfg decls) Γ' Δ' mj a' :=
    hersa rv.numIndices mj a' (by rw [hidx, List.getElem?_append_right (by omega), hlenis]; simp)
      (by rw [List.getElem?_append_right (by omega), hlenis']; simp)
  have heris : ∀ (i : Nat) x x', (((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
      rv.numIndices)[i]? = some x → is'[i]? = some x' →
      ErasesMR E B lps' (evalEnvOf view cfg decls) Γ' Δ' x x' := fun i x x' hx hx' =>
    hersa i x x' (by rw [hidx, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx)
      (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx').1]; exact hx')
  have hdec : as = (as).take rv.numParams ++
      ((as).drop rv.numParams).take rv.numMotives ++
      ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors ++
      ((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take rv.numIndices ++ [mj] ++
      (as).drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) := by
    have h1 := List.take_append_drop (rv.numIndices + 1)
      ((as).drop (rv.numParams + rv.numMotives + rv.numMinors))
    rw [hidx, List.drop_drop] at h1
    conv_lhs => rw [← List.take_append_drop rv.numParams (as),
      ← List.take_append_drop rv.numMotives ((as).drop rv.numParams), List.drop_drop,
      ← List.take_append_drop rv.numMinors ((as).drop (rv.numParams + rv.numMotives)),
      List.drop_drop, ← h1]
    simp only [List.append_assoc, Nat.add_assoc, List.singleton_append]
  -- the closedness of the erasures
  have hclm : ∀ m ∈ ms, closedn 0 m = true := by
    intro m hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have hi' : i < (((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors).length := by
      rw [hlenm]; exact (List.getElem?_eq_some_iff.1 hi).1
    exact closedMR_of_arg hctx' hargs' (hmsub _ (List.getElem_mem hi'))
      (hersm i _ _ (List.getElem?_eq_getElem hi') hi)
  have hcla : ∀ b ∈ is' ++ [a'], closedn 0 b = true :=
    closedMR_of_args (hctx'.mono hn₈) hargs' hisub hlena hersa
  have hclx := closedMR_of_args (hctx'.mono (Nat.le_trans hn₈ hn₉)) hargs' hxsub hlenx hersx
  have hlift : (is' ++ [a']).map (lbLift rv.numMinors 0) = is' ++ [a'] := by
    conv_rhs => rw [← List.map_id (is' ++ [a'])]
    exact List.map_congr_left fun b hb => TargetLift.lbLift_closedn _ _ 0 (hcla b hb)
  have hform : List.foldr (fun x b => LBTerm.letIn (binderNameOf x.2.name) x.1 b)
      (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList jx) (is' ++ [a'])) (ms.zip minors) =
      recLets 0 (ms.zip minors) (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList jx) ((is' ++ [a']).map (lbLift rv.numMinors 0))) := by
    rw [RecLam.recLets_closed _ 0 _ fun p hp => hclm p.1 (List.of_mem_zip hp).1, hlift]
  refine ⟨?_, hdepsx, hokx, LenvExt.trans hx₈ (LenvExt.trans hx₉ hxx),
    Nat.le_trans hn₈ (Nat.le_trans hn₉ hnx), ?_⟩
  · rw [hform]
    conv_lhs => rw [hdec]
    refine ErasesMR.recLet hcr hallN hRF ?_ ?_ ?_ hlenis hlenm hersm (by rw [hlenis, hlenis']) heris
      hera hlenx hersx
    · simp; omega
    · simp; omega
    · simp; omega
  · rw [hform]
    refine RecLam.closedn_mkApps.2 ⟨?_, hclx⟩
    have := RecLam.closedn_recLets (ms.zip minors) 0 0
      (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList jx) ((is' ++ [a']).map (lbLift rv.numMinors 0)))
      (fun p hp => hclm p.1 (List.of_mem_zip hp).1) ?_
    · simpa using this
    have hz : (ms.zip minors).length = rv.numMinors := by
      rw [List.length_zip, ← hlenm, hlenmin]; simp; omega
    rw [hz]
    refine RecLam.closedn_mkApps.2 ⟨by simpa using hcF.1, fun b hb => ?_⟩
    rw [hlift] at hb
    have h1 := TargetLift.closedn_lbLift rv.numMinors b 0 0 (hcla b hb) (Nat.le_refl _)
    rw [TargetLift.lbLift_closedn _ _ 0 (hcla b hb)] at h1
    simpa using h1

end

end EraseProof.Machine.Iface12
