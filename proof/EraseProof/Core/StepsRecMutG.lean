import EraseProof.Bridge.SortLevel
import EraseProof.Core.MinorCheck

/-!
# The members of a mutual recursor with induction hypotheses at any field position

`MutFrag.recMembers_ok` shows that the members of the fixpoint emitted for a recursor are in the
simple shape, when the induction hypotheses of every minor are about the last fields of its
constructor. `recMembers_okG` proves the same with a premise on the binders of the induction
hypotheses and a bound on the fields in place of the position premise.

Counterpart: none (PCUIC has no recursors; MetaRocq's erasure of `tFix` is `erases_correct`'s
fixpoint case).
-/

open Lean Erasure EraseProof EraseProof.Steps EraseProof.RecFix EraseProof.MutFrag
open EraseProof.TravFrame
open Metalean (Defeq TypeEq EnvWF)

namespace EraseProof.StepsG

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- `MutFrag.recMembers_ok` with the binder premise and the field bound in place of the position
premise: the members that `recMembers` builds are in the simple shape (`SimpleAltM` asks no
position of the induction hypotheses). -/
theorem recMembers_okG {σ : EvalEnv} {minors : List RecMinor} {cvs : List ConstructorVal} {n : Nat}
    (hmin : ∀ (i : Nat) cv, cvs[i]? = some cv → ∃ mi, minors[i]? = some mi ∧
      mi.fields.length = cv.numFields ∧ mi.ihs.length ≤ mi.fields.length ∧
        ∀ h ∈ mi.ihs, h.member < n)
    (hbin : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hfl : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.field < mi.fields.length) :
    ∀ (ivs : List InductiveVal) (mots : List (List Name)) (gi : Nat) (ms : List RecMember),
      (∀ mo ∈ mots, mo.length = 1) →
      (∀ (k : Nat) cn, (ivs.flatMap (·.ctors))[k]? = some cn →
        ∃ cv, findDecl σ.decls cn = some (.ctorInfo cv) ∧ cvs[gi + k]? = some cv) →
      recMembers σ minors gi ivs mots = some ms →
      ∀ mem ∈ ms, mem.binders.length = 1 ∧
        ∀ c ∈ mem.minors, SimpleAltM n c ∧ c.1 < minors.length
  | [], _, _, ms, _, _, h => by simp [recMembers] at h; subst h; simp
  | _ :: _, [], _, ms, _, _, h => by simp [recMembers] at h; subst h; simp
  | iv :: ivs, xs :: mots, gi, ms, hmo, hc, h => by
    simp only [recMembers, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨indid, -, masks, hmasks, rest, hrest, rfl⟩ := h
    intro mem hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · refine ⟨hmo xs (.head _), fun c hc' => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc'
      have hk' := List.mem_range.1 hk
      simp only [List.length_take, List.length_drop] at hk'
      obtain ⟨cn, hcn⟩ : ∃ cn, iv.ctors[k]? = some cn :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨cv, hfd, hcv⟩ := hc k cn (by
        rw [List.flatMap_cons, List.getElem?_append_left (by omega)]; exact hcn)
      obtain ⟨mi, hmi, hmf, hle, hmem'⟩ := hmin _ cv hcv
      have hget : ((minors.drop gi).take iv.ctors.length).getD k default = mi := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop, hmi]
        rfl
      have hmk : masks.getD k #[] = Array.replicate cv.numFields .keep := by
        obtain ⟨-, hget'⟩ := RecWhred.mapM_get hmasks
        obtain ⟨m, hm, hm'⟩ := hget' k cn hcn
        simp only [ctorFields, hfd, Option.map_some, Option.some.injEq] at hm'
        rw [List.getD_eq_getElem?_getD, hm, ← hm']
        rfl
      dsimp only
      rw [hget, hmk]
      refine ⟨⟨by simp [hmf], fun h hh => ?_⟩, by
        have := (List.getElem?_eq_some_iff.1 hmi).1; omega⟩
      dsimp only
      exact ⟨hbin mi (List.mem_of_getElem? hmi) h hh, hmem' h hh,
        hfl mi (List.mem_of_getElem? hmi) h hh⟩
    · exact recMembers_okG hmin hbin hfl ivs mots _ rest (fun mo h => hmo mo (.tail _ h))
        (fun k cn h => by
          obtain ⟨cv, h1, h2⟩ := hc (iv.ctors.length + k) cn (by
            rw [List.flatMap_cons, List.getElem?_append_right (by omega)]
            simpa using h)
          exact ⟨cv, h1, by rw [← h2]; congr 1; omega⟩) hrest mem hmem


/-- **`Steps.visitRec_spec_mut` with induction hypotheses at any field position**: for the
recursor of a member of a block without indices whose minors' induction hypotheses take no
arguments (`hbnd`), outside the cases the eraser keeps as constants, a successful run of
`visitRec` on a spine whose arguments are translated and typed (`hargs`) erases it
(`Erases.recLet`), with erased dependencies, and grows. -/
theorem visitRec_spec_mutG (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {c : Name} {us : List Level} {rv : RecursorVal}
    {T : Name} {iv : InductiveVal} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hni : ∀ iv' ∈ ivs, iv'.numIndices = 0)
    (hivT : findDecl decls T = some (.inductInfo iv)) (hrni : rv.numIndices = 0)
    (hbnd : ∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors) → ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hnsc : recStaysConstant cfg.nat rv ivs cvs = false)
    (hlp : rv.levelParams.length ≠ iv.levelParams.length)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {e : Expr} {t : Metalean.Expr ζ lps.length n} (hfn : e.getAppFn = .const c us)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ U, E[Γ] ⊢ t : U)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ MachineFree cfg a ∧
      NatPlain cfg a ∧ RecShaped cfg decls a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (hrun : (visitRec (m := PureM) fuel rv e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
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
      cases ci <;> try cases h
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
      cases ci <;> try cases h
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
  obtain ⟨hmolen, hmo1, hivlen, hminl, hmc, hmin⟩ := MutFrag.rec_minors_mut
    (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk hni hsh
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
      Grows E B (evalEnvOf view cfg decls) S st₂ st' ps₂ ps' ∧ ps' = ps₂ ∧
      ∃ pre, ivs = pre ++ rest ∧ ∀ iv' ∈ pre, ∃ q, st'.inductives[iv'.name]? = some q)
    ?_ ivs (#[], 0, motives) st₂ ps₂ s3 st₃ ps₃
    ⟨by simp [hmolen], by simp, Grows.refl hok, rfl, [], by simp, by simp⟩ hloop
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
    obtain ⟨hok₅, hext₅, hcon₅, hid, hmasks⟩ := register_inductive_ok hG.prog hG.wf hG.sub hgr.inv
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
    refine ⟨_, rfl, by simpa using hlen, ?_, hgr.trans ⟨hok₅, hext₅, Nat.le_refl _,
      fun c kn h h' => by rw [hcon₅, h] at h'; cases h'⟩, hps, pre ++ [x], by simp [hpre], ?_⟩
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
  refine (fun h => ⟨h.1, h.2.1, hgr₅.trans h.2.2⟩) (withAppEta_spec (ci := .recInfo rv)
    (I := fun st => ∀ iv' ∈ ivs, ∃ q, st.inductives[iv'.name]? = some q) hG hcr
    (by simp [specialArity, evalEnvOf, hcr]) (harity ▸ hpk) ?_ hfn hctx hsc hargs hgr₅.inv
    hmem₅ he ⟨U, hU⟩ hr4)
  -- the saturated spine
  intro lps' n' Γ' Δ' S' st₁ st₁' tc' ps₁ ps₁' r' as hctx' hsc' hargs' hlen' hok' hI' hsp' hrun'
  beta_reduce at hrun'
  obtain ⟨t', U', he', hU'⟩ := hsp'
  obtain ⟨hss, hdir⟩ := rec_side_mut (view := view) (cfg := cfg) hG.prog hG.wf hG.sub hcr hT hcT
    hblk hni hivT hlp har hctx'.wf hctx'.locals hctx'.nobv hlen' he' hU'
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
  have hsub : ∀ l : List Expr, (∀ a ∈ l, a ∈ as) → ∀ a ∈ l,
      (∀ d ls, OccursAt d ls a → InScope tc' lps' S' d ls) ∧ MachineFree cfg a ∧ NatPlain cfg a ∧
        RecShaped cfg decls a ∧ ∃ a', TrM E B lps' Γ' Δ' a a' ∧ ∃ A, E[Γ'] ⊢ a' : A :=
    fun l hl a ha => hargs' a (hl a ha)
  -- the minor premises
  rw [runPure_bind] at hr6
  obtain ⟨⟨⟨ms, st₈⟩, ps₈⟩, hms, hr7⟩ := OracleWhnf.ok_of_bind hr6
  rw [show ((as).toArray.extract (rv.numParams + rv.numMotives)
      (rv.numParams + rv.numMotives + rv.numMinors)).toList =
      ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors by simp] at hms
  have hmsub : ∀ a ∈ ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors,
      a ∈ as := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
  obtain ⟨hlenm, hersm, hdepsm, hgrm⟩ := visitExpr_mapM (fun e => ih.expr fuel (by omega) e)
    hctx' hsc' (hsub _ hmsub) hok' hms
  dsimp only at hr7
  rw [runPure_bind] at hr7
  obtain ⟨⟨⟨app, st₉⟩, ps₉⟩, happ, hr8⟩ := OracleWhnf.ok_of_bind hr7
  cases fuel with
  | zero => rw [visitAppArgs] at happ; cases happ
  | succ j =>
  rw [show (as).toArray.extract (rv.numParams + rv.numMotives + rv.numMinors)
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) =
      (((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
        (rv.numIndices + 1)).toArray by simp; congr 1; omega] at happ
  have hisub : ∀ a ∈ ((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
      (rv.numIndices + 1), a ∈ as := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
  obtain ⟨as', rfl, hlena, hersa, hdepsa, hgra⟩ := visitAppArgs_list
    (fun e => ih.expr j (by omega) e) (hctx'.mono hgrm.next) hsc' (hsub _ hisub)
    hgrm.inv happ
  dsimp only at hr8
  rw [show (as).toArray.extract
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) =
      ((as).drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)).toArray
      by simp] at hr8
  have hxsub : ∀ a ∈ (as).drop (rv.numParams + rv.numMotives + rv.numMinors +
      rv.numIndices + 1), a ∈ as := fun a ha => List.mem_of_mem_drop ha
  obtain ⟨ex', rfl, hlenx, hersx, hdepsx, hgrx⟩ := visitAppArgs_list
    (fun e => ih.expr j (by omega) e) (hctx'.mono (hgrm.trans hgra).next) hsc'
    (hsub _ hxsub) hgra.inv hr8
  -- the shapes
  have hlenmin : minors.length = rv.numMinors := by
    rw [recShape_length hsh, List.length_map, hmc]
  have hA := hlen'
  have hmj' : (as)[rv.numParams + rv.numMotives + rv.numMinors]? = some mj := by
    simpa [hrni] using hmj
  obtain ⟨hd1, hd2⟩ := hdir mj u (by simpa [hrni] using hmj') hTL
  -- the members of the fixpoint
  have hn : s3.1.toList.length = ivs.length :=
    MutFrag.recMembers_length ivs motives 0 _ hmolen.symm hrm
  have hMOK : MutFrag.MembersOK rv.numMinors s3.1.toList := by
    intro mem hmem
    obtain ⟨h1, h2⟩ := recMembers_okG (n := ivs.length) (cvs := cvs) hmin
      (hbnd _ _ hsh) (SimRec.recShape_ih_field_lt hsh) ivs motives 0 _ hmo1 hcvd hrm mem hmem
    refine ⟨h1, fun c hc => ?_⟩
    obtain ⟨h3, h4⟩ := h2 c hc
    exact ⟨hn ▸ h3, hlenmin ▸ h4⟩
  have hcF := MutFrag.recFix_closed_mut (npars := rv.numParams) (direct := !u.isNeverZero)
    (j := jx) hMOK
  have hRF : RecFixOf E B (evalEnvOf view cfg decls) rv us minors
      (recFix rv.numMinors rv.numParams (!u.isNeverZero) s3.1.toList jx) :=
    ⟨ivs, cvs, motives, _, T, iv, jx, !u.isNeverZero, hblk, hsh, hlenmin, hrm, hmaj, hivT,
      hj, fun h => hd1 (by simpa using h), fun h iv' hiv' h1 => fieldsErasable_of_phase hG.prog hG.sub hG.deps
        (recBlock?_found hblk iv' hiv')
        (hG.phase _ (findDecl_eq_some (recBlock?_found hblk iv' hiv')).1) h1
        (hd2 (by simpa using h) iv' hiv' h1), hss,
      rfl, hcF.1, hcF.2⟩
  -- the major premise and the arguments
  have hdrop : (as).drop (rv.numParams + rv.numMotives + rv.numMinors) =
      mj :: (as).drop (rv.numParams + rv.numMotives + rv.numMinors + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at hmj'
    cases hmj'
    rfl
  obtain ⟨a', rfl⟩ : ∃ a', as' = [a'] := by
    rw [hrni, hdrop] at hlena
    simp only [List.take_succ_cons, List.take_zero, List.length_singleton] at hlena
    match as', hlena with
    | [a'], _ => exact ⟨a', rfl⟩
  have hera : Erases E B lps' (evalEnvOf view cfg decls) Γ' Δ' mj a' :=
    hersa 0 mj a' (by rw [hrni, hdrop]; rfl) rfl
  have hdec : as = (as).take rv.numParams ++
      ((as).drop rv.numParams).take rv.numMotives ++
      ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors ++ [] ++ [mj] ++
      (as).drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) := by
    rw [hrni, Nat.add_zero]
    conv_lhs => rw [← List.take_append_drop rv.numParams (as),
      ← List.take_append_drop rv.numMotives ((as).drop rv.numParams), List.drop_drop,
      ← List.take_append_drop rv.numMinors ((as).drop (rv.numParams + rv.numMotives)),
      List.drop_drop, hdrop]
    simp [List.append_assoc]
  -- the closedness of the erasures
  have hclm : ∀ m ∈ ms, closedn 0 m = true := by
    intro m hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have hi' : i < (((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors).length := by
      rw [hlenm]; exact (List.getElem?_eq_some_iff.1 hi).1
    exact closed_of_arg hctx' hargs' (hmsub _ (List.getElem_mem hi'))
      (hersm i _ _ (List.getElem?_eq_getElem hi') hi)
  have hcla : closedn 0 a' = true :=
    closed_of_arg hctx' hargs' (List.mem_of_getElem? hmj') hera
  have hclx := closed_of_args (hctx'.mono ((hgrm.trans hgra)).next) hargs' hxsub hlenx hersx
  have hform : List.foldr (fun x b => LBTerm.letIn (binderNameOf x.2.name) x.1 b)
      (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList jx) [a']) (ms.zip minors) =
      recLets 0 (ms.zip minors) (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList jx) (([] ++ [a']).map (lbLift rv.numMinors 0))) := by
    rw [RecLam.recLets_closed _ 0 _ fun p hp => hclm p.1 (List.of_mem_zip hp).1]
    simp [TargetLift.lbLift_closedn _ _ 0 hcla]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hform]
    conv_lhs => rw [hdec]
    refine Erases.recLet hcr hRF ?_ ?_ ?_ (by rw [hrni]; rfl) hlenm hersm rfl
      (fun _ _ _ h => nomatch h) hera hlenx hersx
    · simp; omega
    · simp; omega
    · simp; omega
  · 
    have hlets : ∀ (zs : List (LBTerm × RecMinor)) (b : LBTerm),
        (∀ p ∈ zs, ErasesDeps E B (evalEnvOf view cfg decls) st₁'.gdecls p.1) →
        ErasesDeps E B (evalEnvOf view cfg decls) st₁'.gdecls b →
        ErasesDeps E B (evalEnvOf view cfg decls) st₁'.gdecls
          (zs.foldr (fun x b => LBTerm.letIn (binderNameOf x.2.name) x.1 b) b) := by
      intro zs b hz hb
      induction zs with
      | nil => exact hb
      | cons z zs ih => exact .letIn (hz z (.head _)) (ih fun p hp => hz p (.tail _ hp))
    refine deps_mkApps_intro (hlets _ _ (fun p hp => ?_) ?_) hdepsx
    · exact ErasesDeps.ext (hgra.trans hgrx).ext (hdepsm p.1 (List.of_mem_zip hp).1)
    · exact deps_mkApps_intro (MutFrag.deps_recFix_mut hMOK fun mem hmem => by
          obtain ⟨hid, iv', hiv', hname⟩ := MutFrag.recMembers_indid ivs motives 0 _ hrm mem hmem
          obtain ⟨q, hq⟩ := hI' iv' hiv'
          refine ⟨hid, ?_⟩
          rw [hname]
          exact StateLemmas.ErasesInd.ext ((hgrm.trans hgra).trans hgrx).ext
            (hok'.inductives iv'.name _ hq).2.1) fun b hb => by
        obtain rfl := List.mem_singleton.1 hb
        exact ErasesDeps.ext hgrx.ext (hdepsa _ (.head _))
  · exact (hgrm.trans hgra).trans hgrx
  · rw [hform]
    refine RecLam.closedn_mkApps.2 ⟨?_, hclx⟩
    have := RecLam.closedn_recLets (ms.zip minors) 0 0
      (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList jx) (([] ++ [a']).map (lbLift rv.numMinors 0)))
      (fun p hp => hclm p.1 (List.of_mem_zip hp).1) ?_
    · simpa using this
    have hz : (ms.zip minors).length = rv.numMinors := by
      rw [List.length_zip, ← hlenm, hlenmin]; simp; omega
    rw [hz]
    refine RecLam.closedn_mkApps.2 ⟨by simpa using hcF.1, fun b hb => ?_⟩
    simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    simpa using TargetLift.closedn_lbLift rv.numMinors a' 0 0 hcla (Nat.le_refl _)

/-- **The recursor step at a block whose induction hypotheses precede a field, from the check**:
`visitApp` at a spine whose head is the recursor of a member of a block without indices whose
minors' induction hypotheses take no arguments, outside the cases the eraser keeps as constants,
erases the spine when its minors pass the check of route 5 (`hchk`), through `visitRec_spec_mutG`
with the typing of `MinorCheck.rec_args_typedC`. In place of `RecShaped` of the spine it takes
the shape of the arguments (`hrfA`) and the recursor's facts. -/
theorem visitApp_rec_mutC (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e) (hnp : NatPlain cfg e)
    {T : Name} {iv : InductiveVal} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hRn : rv.name = mkRecName T) (hT : T ∈ rv.all)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hni : ∀ iv' ∈ ivs, iv'.numIndices = 0)
    (hivT : findDecl decls T = some (.inductInfo iv)) (hrni : rv.numIndices = 0)
    (hbnd : ∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors) → ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hnsc : recStaysConstant cfg.nat rv ivs cvs = false)
    (hlp : rv.levelParams.length ≠ iv.levelParams.length)
    (hrfA : ∀ a ∈ spineArgs e, RecShaped cfg decls a) (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hchk : MinorCheck.MinorsChecked hG.wf hctx.wf B Δ rv e)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  have hQ : ∀ {Q : Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hoccA⟩ := hQ (Q := fun x => ∀ d ls, OccursAt d ls x → InScope tc lps S d ls)
    (fun f a h => ⟨fun d ls hd => h d ls (.inl hd), fun d ls hd => h d ls (.inr hd)⟩) hocc
  obtain ⟨-, hmfA⟩ := hQ (Q := MachineFree cfg) (fun _ _ h => h) hmf
  obtain ⟨-, hnpA⟩ := hQ (Q := NatPlain cfg) (fun _ _ h => h) hnp
  have hcT : c = mkRecName T := (findDecl_eq_some hrv).2.symm.trans hRn
  obtain ⟨U, hU⟩ := ht
  have htyped := MinorCheck.rec_args_typedC hG hrv hT hcT hblk hctx.wf hfn he hU hchk
  have hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ MachineFree cfg a ∧
      NatPlain cfg a ∧ RecShaped cfg decls a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hoccA a ha, hmfA a ha, hnpA a ha, hrfA a ha, htyped a ha⟩
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ f1 =>
  rw [visitApp] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  cases f1 with
  | zero => rw [visitConstApp] at hrun; cases hrun
  | succ f2 =>
  rw [visitConstApp, withApp_eq] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  rename_i c' us' hc'
  rw [hfn] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) c) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((casesInfo? decls c, st), ps) = _; rw [hci], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) c) :
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((ctorArity? decls c, st), ps) = _; rw [hca], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) c) :
      EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.recInfo rv), st), ps) by
    show Except.ok ((findConst decls c, st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hrv], ok_bind'] at hrun
  dsimp only at hrun
  exact visitRec_spec_mutG hG ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩
    hrv hT hcT hblk hni hivT hrni hbnd hnsc hlp hfn he ⟨U, hU⟩ hctx hsc hargs hok hrun

end EraseProof.StepsG
