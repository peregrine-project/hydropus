import EraseProof.Core.StepsRec
import EraseProof.Machine.Iface6.QuotNR
import EraseProof.Machine.Iface4.StateXReg

/-!
# Lemmas for the recursor step at the restricted induction hypothesis

`ExprSpecNR` is the specification of `visitExpr` restricted to the terms of a fragment `Q`.

* `visitExpr_mapMNR`: if `visitExpr` at fuel `j` satisfies `ExprSpecNR`, a run of
  `List.mapM (visitExpr j)` on typed arguments in `Q` erases each of them (used for the minor
  premises of a recursor).
* `fieldsErasable_of_phaseA`: the fields of the constructor of an inductive with exactly one
  constructor are erasable, given the phase condition `PhaseIDecl` of the eraser's checks, a
  dependency closure `DepClosedA`, and the same conclusion for the inductives whose sort is always
  zero or always positive.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface10

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **`List.mapM (visitExpr j)` at the restricted hypothesis** `ExprSpecNR`: each result erases its
argument and has erased dependencies at the end, and the run keeps `StateOKMX`. Counterpart: the
`tApp` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), argument by argument. -/
theorem visitExpr_mapMNR
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    {j : Nat} (ih : ∀ e, ExprSpecNR E B view cfg decls R Q j e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {tc : TravCtx} :
    ∀ {args : List Lean.Expr} {st st' : ErasureState} {ps ps' : PureState} {ms : List LBTerm},
    CtxOK E B lps Γ Δ cfg tc ps →
    (∀ a ∈ args, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
    (∀ a ∈ args, FixUs tc lps a) →
    StateOKMX E B (evalEnvOf view cfg decls) st → R st tc.fixvars →
    (args.mapM (visitExpr (m := PureM) j)).runPure st tc ⟨decls, view⟩ ps = .ok ((ms, st'), ps') →
    args.length = ms.length ∧
      (∀ (i : Nat) a a', args[i]? = some a → ms[i]? = some a' →
        ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ a a') ∧
      (∀ a' ∈ ms, ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls a') ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next
  | [], st, st', ps, ps', ms, _, _, _, hok, _, hrun => by
    cases hrun
    exact ⟨rfl, by simp, by simp, hok, LenvExt.refl, Nat.le_refl _⟩
  | a :: l, st, st', ps, ps', ms, hctx, hargs, hfa, hok, hR, hrun => by
    rw [List.mapM_cons, runPure_bind] at hrun
    obtain ⟨⟨⟨ta, st₁⟩, ps₁⟩, ha, hr1⟩ := OracleWhnf.ok_of_bind hrun
    rw [runPure_bind] at hr1
    obtain ⟨⟨⟨tl, st₂⟩, ps₂⟩, hl, hr2⟩ := OracleWhnf.ok_of_bind hr1
    cases hr2
    obtain ⟨hqa, a', hta, A, hA⟩ := hargs a (.head _)
    obtain ⟨hera, hdepsa, hok₁, hx₁, hn₁⟩ := ih a hqa (hfa a (.head _)) hta ⟨A, hA⟩ hctx hok hR ha
    obtain ⟨hlen, hers, hdeps, hok₂, hx₂, hn₂⟩ := visitExpr_mapMNR hRk ih (hctx.mono hn₁)
      (fun b hb => hargs b (.tail _ hb)) (fun b hb => hfa b (.tail _ hb)) hok₁
      (hRk _ _ _ hok hok₁ hx₁ hR) hl
    refine ⟨by simp [hlen], fun i b b' h1 h2 => ?_, fun b hb => ?_, hok₂, LenvExt.trans hx₁ hx₂,
      Nat.le_trans hn₁ hn₂⟩
    · cases i with
      | zero => simp at h1 h2; subst h1 h2; exact hera
      | succ i => exact hers i b b' (by simpa using h1) (by simpa using h2)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ErasesDepsMR.ext hx₂ hdepsa
      · exact hdeps b hb

/-- The fixpoint of a recursor of a single inductive in the simple shape has erased dependencies
(`ErasesDepsMR`) when its inductive's block has (the core's `deps_recFix`). Counterpart:
`erases_deps_tFix`, `erases_deps_tCase` (`MR E/Extract.v:334, 352`). -/
theorem deps_recFixMR {σ : EvalEnv} {lenv : GlobalDeclarations} {N npars : Nat} {direct : Bool}
    {nm x T : Name} {indid : InductiveId} {minors : List RecMinor}
    (hs : ∀ c ∈ SimRec.recCs minors, RecFix.SimpleAlt c) (hid : IndIdOf σ T = some indid)
    (hind : ErasesInd E B σ lenv T) :
    ErasesDepsMR E B σ lenv (recFix N npars direct ([⟨nm, [x], indid, SimRec.recCs minors⟩]) 0) := by
  rw [RecFix.recFix_eq]
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.sub_self,
    List.foldr_cons, List.foldr_nil]
  rw [RecFix.innerS_congr (fun c hc => RecFix.altF_simple N _ rfl (hs c hc))]
  have halt : ∀ c, ErasesDepsMR E B σ lenv (RecFix.altG (fun gi B => .bvar (B + 2 + (N - 1 - gi)))
      (fun B => .bvar (B + 1)) c).2 := by
    rintro ⟨gi, mi, mask⟩
    simp only [RecFix.altG, RecFix.recAltS]
    refine depsMR_mkApps_of .bvar fun a ha => ?_
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha; exact .bvar
    · obtain ⟨h, -, rfl⟩ := List.mem_map.1 ha; exact .app .bvar .bvar
  refine .fix fun d hd => ?_
  obtain rfl := List.mem_singleton.1 hd
  refine .lambda ?_
  unfold RecFix.innerS
  split
  · rename_i c _
    rw [RecEval.foldl_app_eq_mkApps]
    refine depsMR_mkApps_of ?_ fun a ha => by rw [(List.mem_replicate.1 ha).2]; exact .box
    have : ∀ (xs : List BinderName) (b : LBTerm), ErasesDepsMR E B σ lenv b →
        ErasesDepsMR E B σ lenv (xs.foldr .lambda b) := by
      intro xs; induction xs with
      | nil => exact fun _ h => h
      | cons y ys ih => exact fun b h => .lambda (ih b h)
    exact this _ _ (halt c)
  · exact .case hid hind .bvar fun br hbr => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hbr
      exact halt c

/-- The fields of the only constructor of an inductive are erasable, if the declaration satisfies the
phase condition and `hFE` gives the conclusion when the inductive's sort is always zero or always
positive. Of `DepClosedA` the proof uses only that the constructor is declared. Counterpart: none. -/
theorem fieldsErasable_of_phaseA {ax : ConstantInfo → Bool}
    (henv : ProgEnv P ζ E B) (hsub : SubEnv decls P) (hdc : DepClosedA decls ax) {iv : InductiveVal}
    (hivd : findDecl decls iv.name = some (.inductInfo iv))
    (hph : PhaseIDecl view cfg decls (.inductInfo iv)) (h1 : iv.ctors.length = 1)
    (hFE : SortZeroOrPos iv → FieldsErasable E B iv.name) : FieldsErasable E B iv.name := by
  by_cases hel : Eliminated decls iv
  · exact hFE (sortZeroOrPos_of_phase hph hel)
  obtain ⟨cn, hcs⟩ : ∃ cn, iv.ctors = [cn] := by
    match h : iv.ctors, h1 with
    | [cn], _ => exact ⟨cn, rfl⟩
  have hivP : findDecl P iv.name = some (.inductInfo iv) := hsub _ (findDecl_eq_some hivd).1
  intro ι η s hB ℓ n Γ c ls ps fds recFds _ _ _
  obtain ⟨cv, hcn, hcv, hnf, -⟩ := SimInd.ind_ctor henv hB hivP c
  rw [hcs] at hcn
  have hc0 : c.val = 0 := by
    rcases hk : c.val with _ | k
    · rfl
    · rw [hk] at hcn; simp at hcn
  rw [hc0] at hcn
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hcn
  subst hcn
  obtain ⟨ci₀, hci₀⟩ := Option.isSome_iff_exists.1
    ((hdc _ (findDecl_eq_some hivd).1).2.2.1 _ rfl _ (by rw [hcs]; exact List.mem_singleton_self _))
  have hcP := hsub _ (findDecl_eq_some hci₀).1
  rw [(findDecl_eq_some hci₀).2, hcv] at hcP
  cases hcP
  have hz : cv.numFields = 0 := by
    by_contra hpos
    exact hel (.inr ⟨cv.name, cv, hcs, hci₀, Nat.pos_of_ne_zero hpos⟩)
  rw [hz] at hnf
  exact ⟨fun f => (Fin.cast (by omega) f).elim0, fun f => (Fin.cast (by omega) f).elim0⟩

/-- The arguments of a typed recursor spine in the simple shape are translated and typed (the
core's `rec_args_typed` over `CoreEnvM`). Counterpart: none. -/
theorem rec_args_typedM (hG : CoreEnvM E B P decls view cfg) {c : Name} {us : List Level}
    {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor}
    (hcr : findDecl decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t U : Metalean.Expr ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    (hfn : e.getAppFn = .const c us) (he : TrM E B lps Γ Δ e t) (ht : E[Γ] ⊢ t : U) :
    ∀ a ∈ Steps.spineArgs e, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, -, -, hBc, hns, rfl⟩ :=
    RecWhred.rec_block (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hall hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hfn]; exact mkAppN_spine e
  rw [← hsp] at he
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hBc rfl he
  have hid : ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) mo,
      ((List.ofFn fun t => List.ofFn fun c => orders t c)[t.val]?.bind (·[c.val]?)) = some mo →
      mo = List.range ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) := by
    intro t c mo h
    simp only [List.getElem?_ofFn, t.isLt, c.isLt, ↓reduceDIte, Option.bind_some,
      Option.some.injEq] at h
    subst h
    obtain rfl : s = t := Fin.ext (by have := t.isLt; have := s.isLt; omega)
    exact RecWhred.orders_identity hIB s hns hshape hihs c
  have htyped := RecWhred.satTr_recr_typed hG.wf hΓ hsat ht hid
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
  exact ⟨a', hargs i a a' hi ha', htyped a' (List.mem_of_getElem? ha')⟩

/-- **`visitRec` at the restricted hypothesis** (the core's `visitRec_spec` with `ExprSpecNR`,
`StateOKMX` and the state predicate `R`): on a spine `c.{us} as` of the recursor `rv = T.rec` of a
single inductive `iv` other than `Nat` without indices, whose induction hypotheses take no
arguments and are about the last fields (`hihs`), which the traversal does not keep as a
constant (`hnsc`) and which eliminates into every sort (`hlp`), a successful run erases the spine
by `ErasesMR.recLet`, with erased dependencies, keeping `StateOKMX`. The block of `T` is
registered, the spine η-expanded to the arity (`withAppEtaNR_spec`, with the registration carried
in the state predicate), and the minor premises, the major premise and the extra arguments are
erased by the induction hypothesis. Counterpart: `Steps.visitRec_spec` (none in MetaRocq). -/
theorem visitRecNR_spec (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x)) {fuel : Nat}
    (ih : ∀ m ≤ fuel, ∀ e, ExprSpecNR E B view cfg decls R Q m e)
    {c : Name} {us : List Level} {rv : RecursorVal}
    {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hTN : T ≠ ``Nat)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some ([iv], cvs)) (hni : rv.numIndices = 0)
    (hihs : ∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors) → ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    (hnsc : recStaysConstant cfg.nat rv ([iv]) cvs = false)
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
  have har : (arityShape iv.type).isSome :=
    hG.arity iv ⟨_, (findDecl_eq_some (RecWhred.recBlock?_single hall hblk).1).1, rfl⟩
  have hallN : rv.all ≠ [``Nat] := by rw [hall]; intro h; exact hTN (List.singleton_inj.1 h)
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
  obtain ⟨⟨x, rfl⟩, hcl, hmc, hmin⟩ := RecWhred.rec_minors (σ := evalEnvOf view cfg decls)
    hG.prog hG.sub hcr hall hcT hblk hni hsh
  have hTn : iv.name = T := by
    have := RecWhred.rec_block (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hall hcT hblk
    obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, hrv', hiv', hT', -⟩ := this
    rw [hiv', hT']
  have hivT : findDecl decls iv.name = some (.inductInfo iv) :=
    hTn ▸ (RecWhred.recBlock?_single hall hblk).1
  rw [runPure_bind] at hr2
  obtain ⟨⟨⟨s3, st₃⟩, ps₃⟩, hloop, hr3⟩ := OracleWhnf.ok_of_bind hr2
  rw [List.forIn_cons, runPure_bind] at hloop
  obtain ⟨⟨⟨y, st₄⟩, ps₄⟩, hreg0, hloop2⟩ := OracleWhnf.ok_of_bind hloop
  simp only [Std.toStream, Std.Stream.next?] at hreg0
  rw [runPure_bind] at hreg0
  obtain ⟨⟨⟨⟨indid, masks⟩, st₅⟩, ps₅⟩, hreg, hy⟩ := OracleWhnf.ok_of_bind hreg0
  cases hy
  dsimp only at hloop2
  cases hloop2
  dsimp only at hr3
  have hirr : tc.config.remove_irrel_constr_args = false := by
    rw [hctx.config]; exact hG.irr iv ⟨_, (findDecl_eq_some hivT).1, rfl⟩
  have hph : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
      PhaseIDecl view tc.config (evalEnvOf view cfg decls).decls ci := by
    rw [hctx.config]; exact hG.phase
  obtain ⟨hok₅, hext₅, hcon₅, hid, hmasks⟩ := register_inductive_okX hG.prog hG.wf hG.sub hok rfl
    hirr hph hG.bn hivT hreg
  rw [runPure_bind] at hr3
  obtain ⟨⟨⟨j, st₆⟩, ps₆⟩, hj0, hr4⟩ := OracleWhnf.ok_of_bind hr3
  obtain ⟨hj, rfl, rfl⟩ := getOrFail_run hj0
  rw [hall, List.idxOf?_eq_some_iff] at hj
  obtain ⟨hj1, hj2, -⟩ := hj
  simp only [List.length_singleton, Nat.lt_one_iff] at hj1
  subst hj1
  have hmaj : rv.getMajorInduct = T := hj2.symm
  dsimp only at hr4
  have hps₆ : ps₆ = ps₂ := KeepsPS.register_inductive iv _ _ _ _ _ _ hreg
  subst hps₆
  have hmem₅ := register_inductive_mem (σ := evalEnvOf view cfg decls) hG.prog hG.sub rfl hirr
    hph hivT hreg
  -- the recursor's declared type is a `Π`-telescope of its arity
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hcr
  obtain ⟨ι, η, s, os, hB, harity⟩ := hG.prog.lookup_recr hcP
  obtain ⟨rv', hrv', hpk⟩ := OracleInfer.ProgEnv.recrType hG.prog hcP hB
  cases hrv'
  have hR₅ : R st₆ tc.fixvars := hRk _ _ _ hok hok₅ hext₅ hR
  refine (fun h => ⟨h.1, h.2.1, h.2.2.1, LenvExt.trans hext₅ h.2.2.2.1, h.2.2.2.2⟩)
    (withAppEtaNR_spec (R := fun st fv => R st fv ∧ ∃ q, st.inductives[iv.name]? = some q)
    (ci := .recInfo rv) hG hQfv hcr
    (by simp [specialArity, evalEnvOf, hcr]) (harity ▸ hpk) ?_ hfn hctx hargs hfa hok₅
    ⟨hR₅, _, hmem₅⟩ he ⟨U, hU⟩ hr4)
  -- the saturated spine
  intro lps' n' Γ' Δ' st₁ st₁' tc' ps₁ ps₁' r' as hctx' hargs' hfa' hlen' hok' hRI' hsp' hrun'
  beta_reduce at hrun'
  obtain ⟨t', U', he', hU'⟩ := hsp'
  obtain ⟨hR', q, hq⟩ := hRI'
  obtain ⟨hss, hdir⟩ := rec_side (view := view) (cfg := cfg) hG.prog hG.wf hG.sub hcr hall hcT hblk
    hni hlp har hctx'.wf hctx'.locals hctx'.nobv hlen' he' hU'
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
  -- the inductive's block is erased
  have hind₈ : ErasesInd E B (evalEnvOf view cfg decls) st₈.gdecls iv.name :=
    StateLemmas.ErasesInd.ext hx₈ (hok'.inductives iv.name _ hq).2.1
  have hid' : IndIdOf (evalEnvOf view cfg decls) iv.name = some indid := hid
  cases fuel with
  | zero => rw [visitAppArgs] at happ; cases happ
  | succ j =>
  rw [show (as).toArray.extract (rv.numParams + rv.numMotives + rv.numMinors)
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) =
      (((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
        (rv.numIndices + 1)).toArray by simp; congr 1; omega] at happ
  have hisub : ∀ a ∈ ((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
      (rv.numIndices + 1), a ∈ as := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
  -- the shapes
  have hlenmin : minors.length = rv.numMinors := by
    rw [recShape_length hsh, List.length_map, hmc]
  have hlenmi : minors.length = iv.ctors.length := by omega
  have hmj' : (as)[rv.numParams + rv.numMotives + rv.numMinors]? = some mj := by
    simpa [hni] using hmj
  obtain ⟨hd1, hd2⟩ := hdir mj u (by simpa [hni] using hmj') hTL
  have hmk : ∀ ci, ci < minors.length →
      masks.getD ci #[] = Array.replicate (minors.getD ci default).fields.length .keep := by
    intro ci hci
    obtain ⟨cn, hcn⟩ : ∃ cn, iv.ctors[ci]? = some cn := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hcvs₁ := (RecWhred.recBlock?_single hall hblk).2
    obtain ⟨-, hcget⟩ := RecWhred.mapM_get hcvs₁
    obtain ⟨cv, hcv, hcvd⟩ := hcget ci cn hcn
    obtain ⟨mi, hmi, hmf, -⟩ := hmin ci cv hcv
    have hfd : findDecl decls cn = some (.ctorInfo cv) := by
      unfold EvalEnv.ctorOf? at hcvd
      split at hcvd
      · rename_i cv' hcv'; cases hcvd; exact hcv'
      · cases hcvd
    rw [List.getD_eq_getElem?_getD, hmasks.2 ci cn cv hcn hfd, List.getD_eq_getElem?_getD, hmi]
    simp [hmf]
  have hcs : (List.range (List.take iv.ctors.length (List.drop 0 minors)).length).map (fun c =>
      (0 + c, (List.take iv.ctors.length (List.drop 0 minors)).getD c default, List.getD masks c #[])) =
      SimRec.recCs minors := by
    unfold SimRec.recCs
    rw [List.drop_zero, ← hlenmi, List.take_length]
    refine List.map_congr_left fun ci hci => ?_
    simp only [Nat.zero_add, Prod.mk.injEq, true_and]
    exact hmk ci (List.mem_range.1 hci)
  have hsimple : ∀ c ∈ SimRec.recCs minors, RecFix.SimpleAlt c := by
    intro c hc
    unfold SimRec.recCs at hc
    obtain ⟨ci, hci, rfl⟩ := List.mem_map.1 hc
    have hci' := List.mem_range.1 hci
    obtain ⟨cv, hcv⟩ : ∃ cv, cvs[ci]? = some cv :=
      ⟨_, List.getElem?_eq_getElem (by rw [hcl]; omega)⟩
    obtain ⟨mi, hmi, -, hle, hmem0⟩ := hmin ci cv hcv
    rw [List.getD_eq_getElem?_getD, hmi, Option.getD_some]
    simp only [RecFix.SimpleAlt]
    have hih := hihs _ _ hsh mi (List.mem_of_getElem? hmi)
    refine ⟨trivial, fun h hh => ⟨?_, hmem0 h hh, ?_⟩⟩
    · have hm : (h.field, h.binders) ∈ mi.ihs.map (fun h => (h.field, h.binders)) :=
        List.mem_map.2 ⟨h, hh, rfl⟩
      rw [hih] at hm
      obtain ⟨f, -, hf⟩ := List.mem_map.1 hm
      exact (Prod.mk.inj hf).2.symm
    · have hm : (h.field, h.binders) ∈ mi.ihs.map (fun h => (h.field, h.binders)) :=
        List.mem_map.2 ⟨h, hh, rfl⟩
      rw [hih] at hm
      obtain ⟨f, hf, hf'⟩ := List.mem_map.1 hm
      rw [List.mem_range'_1] at hf
      have := (Prod.mk.inj hf').1
      omega
  have hmasks' : iv.ctors.mapM (fun c => (ctorFields (evalEnvOf view cfg decls) c).map fun k =>
      (Array.replicate k .keep : ConstructorArgMask)) = some masks := by
    refine mapM_of_get hmasks.1 fun ci cn hcn => ?_
    have hcvs₁ := (RecWhred.recBlock?_single hall hblk).2
    obtain ⟨-, hcget⟩ := RecWhred.mapM_get hcvs₁
    obtain ⟨cv, hcv, hcvd⟩ := hcget ci cn hcn
    have hfd : findDecl decls cn = some (.ctorInfo cv) := by
      unfold EvalEnv.ctorOf? at hcvd
      split at hcvd
      · rename_i cv' hcv'; cases hcvd; exact hcv'
      · cases hcvd
    rw [hmasks.2 ci cn cv hcn hfd]
    simp [ctorFields, evalEnvOf, hfd]
  have hrm : recMembers (evalEnvOf view cfg decls) minors 0 ([iv]) ([[x]]) = some
      ([⟨iv.name, [x], indid, SimRec.recCs minors⟩]) := by
    rw [← hcs]
    simp [recMembers, hid, hmasks']
  rw [hcs] at happ
  have hmemb : Array.toList (Array.push #[]
      (⟨iv.name, [x], indid, SimRec.recCs minors⟩ : RecMember)) =
      ([⟨iv.name, [x], indid, SimRec.recCs minors⟩]) := rfl
  rw [hmemb] at happ
  -- the fixpoint
  have hcF := recFix_closed (npars := rv.numParams) (direct := !u.isNeverZero) (nm := iv.name)
    (x := x) (indid := indid) hlenmin hsimple
  have hRF : RecFixOf E B (evalEnvOf view cfg decls) rv us minors
      (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        ([⟨iv.name, [x], indid, SimRec.recCs minors⟩]) 0) :=
    ⟨[iv], cvs, ([[x]]), _, T, iv, 0, !u.isNeverZero, hblk, hsh, hlenmin, hrm, hmaj, hTn ▸ hivT,
      by rw [hall]; simp [List.idxOf?, List.findIdx?, List.findIdx?.go],
      fun h => hd1 (by simpa using h),
      fun h iv' hiv' h1 => by
        obtain rfl := List.mem_singleton.1 hiv'
        exact fieldsErasable_of_phaseA hG.prog hG.sub hG.deps hivT
          (hG.phase _ (findDecl_eq_some hivT).1) h1 (hd2 (by simpa using h) h1),
      fun t ht => by rw [hall] at ht; obtain rfl := List.mem_singleton.1 ht; exact hss,
      rfl, hcF.1, hcF.2⟩
  -- the major premise
  obtain ⟨as', rfl, hlena, hersa, hdepsa, hok₉, hx₉, hn₉⟩ := visitAppArgs_listNR hRk
    (fun b _ => ih j (by omega) b) (fun b hb => ⟨(hsubQ _ hisub b hb).1, hsubF _ hisub b hb⟩)
    (fun b hb => (hsubQ _ hisub b hb).2) (hctx'.mono hn₈) hok₈ hR₈
    (deps_recFixMR hsimple hid' hind₈) happ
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
  have hdrop : (as).drop (rv.numParams + rv.numMotives + rv.numMinors) =
      mj :: (as).drop (rv.numParams + rv.numMotives + rv.numMinors + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at hmj'
    cases hmj'
    rfl
  obtain ⟨a', rfl⟩ : ∃ a', as' = [a'] := by
    rw [hni, hdrop] at hlena
    simp only [List.take_succ_cons, List.take_zero, List.length_singleton] at hlena
    match as', hlena with
    | [a'], _ => exact ⟨a', rfl⟩
  have hera : ErasesMR E B lps' (evalEnvOf view cfg decls) Γ' Δ' mj a' :=
    hersa 0 mj a' (by rw [hni, hdrop]; rfl) rfl
  have hdec : as = (as).take rv.numParams ++
      ((as).drop rv.numParams).take rv.numMotives ++
      ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors ++ [] ++ [mj] ++
      (as).drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) := by
    rw [hni, Nat.add_zero]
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
    exact closedMR_of_arg hctx' hargs' (hmsub _ (List.getElem_mem hi'))
      (hersm i _ _ (List.getElem?_eq_getElem hi') hi)
  have hcla : closedn 0 a' = true :=
    closedMR_of_arg hctx' hargs' (List.mem_of_getElem? hmj') hera
  have hclx := closedMR_of_args (hctx'.mono (Nat.le_trans hn₈ hn₉)) hargs' hxsub hlenx hersx
  have hform : List.foldr (fun x b => LBTerm.letIn (binderNameOf x.2.name) x.1 b)
      (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        ([⟨iv.name, [x], indid, SimRec.recCs minors⟩]) 0) ([a'])) (ms.zip minors) =
      recLets 0 (ms.zip minors) (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        ([⟨iv.name, [x], indid, SimRec.recCs minors⟩]) 0) (([] ++ [a']).map (lbLift rv.numMinors 0))) := by
    rw [RecLam.recLets_closed _ 0 _ fun p hp => hclm p.1 (List.of_mem_zip hp).1]
    simp [TargetLift.lbLift_closedn _ _ 0 hcla]
  refine ⟨?_, hdepsx, hokx, LenvExt.trans hx₈ (LenvExt.trans hx₉ hxx),
    Nat.le_trans hn₈ (Nat.le_trans hn₉ hnx), ?_⟩
  · rw [hform]
    conv_lhs => rw [hdec]
    refine ErasesMR.recLet hcr hallN hRF ?_ ?_ ?_ (by rw [hni]; rfl) hlenm hersm rfl
      (fun _ _ _ h => nomatch h) hera hlenx hersx
    · simp; omega
    · simp; omega
    · simp; omega
  · rw [hform]
    refine RecLam.closedn_mkApps.2 ⟨?_, hclx⟩
    have := RecLam.closedn_recLets (ms.zip minors) 0 0
      (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        ([⟨iv.name, [x], indid, SimRec.recCs minors⟩]) 0) (([] ++ [a']).map (lbLift rv.numMinors 0)))
      (fun p hp => hclm p.1 (List.of_mem_zip hp).1) ?_
    · simpa using this
    have hz : (ms.zip minors).length = rv.numMinors := by
      rw [List.length_zip, ← hlenm, hlenmin]; simp; omega
    rw [hz]
    refine RecLam.closedn_mkApps.2 ⟨by simpa using hcF.1, fun b hb => ?_⟩
    simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    simpa using TargetLift.closedn_lbLift rv.numMinors a' 0 0 hcla (Nat.le_refl _)

end

end EraseProof.Machine.Iface10
