import EraseProof.Machine.Iface6.StepsN
import EraseProof.Machine.Iface4.ProjN

/-!
# The projection step and the `let` step

The steps for a projection and a `let`, from the induction hypothesis `ExprSpecNR`
(`Iface6/StepsN.lean`) at the subterms. `R` is the state predicate of `ExprSpecNR`.

* `exprSpecNR_proj`: `register_inductive` keeps the constants, so a
  state predicate that reads only the constants is kept (`hRc`).
* `exprSpecNR_letE`: the body is erased from the state after the
  value's run, so the state predicate is asked to be kept between states with `StateOKMX` whose
  environments extend (`hRk`; `NatDepsReg.keepX` is that property for `NatDepsReg`).

Counterpart: the `tProj` and `tLetIn` cases of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **The `proj` step at the restricted hypothesis**, for a fragment `Q` that passes to the
projected term. The state predicate is kept by `register_inductive`, which keeps the constants
(`hRc`). Counterpart: the `tProj` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem exprSpecNR_proj {k : Nat} {s : Name} {i : Nat} {b : Lean.Expr}
    (hG : CoreEnvM E B P decls view cfg) (hQ : ∀ {s i b}, Q (.proj s i b) → Q b)
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hRc : ∀ st st' fv, st'.constants = st.constants → R st fv → R st' fv)
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q k e) :
    ExprSpecNR E B view cfg decls R Q (k + 2) (.proj s i b) := by
  intro lps n Γ Δ tc t hq hfx he ht st₀ ps₀ r st' ps' hctx hok hR hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  rw [visitProj, runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hci, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfc, h1, h2⟩ := getConst_run hci
  subst st₁ ps₁
  cases ci with
  | inductInfo iv =>
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨rr, st₁⟩, ps₁⟩, hreg, hrun⟩ := OracleWhnf.ok_of_bind hrun
    dsimp only at hrun
    have h1 : ps₁ = ps₀ := KeepsPS.register_inductive iv _ _ _ _ _ _ hreg
    subst ps₁
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨mask, st₂⟩, ps₂⟩, hmask, hrun⟩ := OracleWhnf.ok_of_bind hrun
    obtain ⟨hmk, h1, h2⟩ := getOrFail_run hmask
    subst st₂ ps₂
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨rb, st₃⟩, ps₃⟩, hb, hrun⟩ := OracleWhnf.ok_of_bind hrun
    cases hrun
    have hfd : findDecl decls s = some (.inductInfo iv) := hfc
    have hname : iv.name = s := (findDecl_eq_some hfd).2
    have hmem : ConstantInfo.inductInfo iv ∈ decls := (findDecl_eq_some hfd).1
    have hirr : tc.config.remove_irrel_constr_args = false := by
      rw [hctx.config]; exact hG.irr iv ⟨_, hmem, rfl⟩
    have hph : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
        PhaseIDecl (⟨decls, view⟩ : PureCtx).view tc.config (evalEnvOf view cfg decls).decls ci := by
      rw [hctx.config]; exact hG.phase
    have hiv : findDecl (evalEnvOf view cfg decls).decls iv.name = some (.inductInfo iv) := by
      rw [hname]; exact hfd
    obtain ⟨hok₁, hext₁, hcst₁, hiid, hkm⟩ :=
      register_inductive_okX hG.prog hG.wf hG.sub hok rfl hirr hph hG.bn hiv hreg
    have hreg₁ := register_inductive_mem hG.prog hG.sub rfl hirr hph hiv hreg
    have hfdP : findDecl P s = some (.inductInfo iv) := OracleWhnf.findConst_sub hG.sub hfc
    generalize hx : Lean.Expr.proj s i b = x at he
    cases he with
    | projProof hi0 hBS hs hc hnr _ hnst =>
      cases hx
      exfalso
      rcases OracleSound.isErasable_cases hor with ⟨c, us, v, hsp, -⟩ | ⟨T, ba, hT, -⟩
      · cases hsp
      · rw [show oracleFuel = 1048575 + 1 from rfl] at hT
        exact OracleSound.infer_projProof_ne hG.prog hG.wf hG.sub hBS hs hc hi0 hnr hnst hT
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | projStruct hst hi hBS hb' hty =>
      cases hx
      rename_i ι η s' c ls₀ ps₀' is₀ e'
      obtain ⟨T, hT⟩ := ht
      have hmaj := recr_major (by rw [← hst.projTerm_eq_recr]; exact hT)
      obtain ⟨her, hdeps, hok₂, hx₂, hn₂⟩ :=
        ih b (hQ hq) (fun d us y ho hy => hfx d us y ho hy) hb' ⟨_, hmaj⟩
        hctx hok₁ (hRc _ _ _ hcst₁ hR) hb
      -- the block of `s`: its only constructor and that constructor's fields
      obtain ⟨lps', Is, Cs, Rs, orders, ⟨_, _, _, _, hIB⟩, -, hfind, -, hindB, -⟩ :=
        CasesWhred.ProgEnv.block hG.prog η
      have hsI : s = (Is s').name := hindB s s' hBS
      have hivI : iv = Is s' := by
        have h1 : findDecl P (Is s').name = some (.inductInfo (Is s')) :=
          hfind (.inductInfo (Is s')) (by simp [IndBlock.decls, List.mem_ofFn])
        rw [← hsI, hfdP] at h1
        cases h1; rfl
      have hctorsI : iv.ctors = List.ofFn (fun d => (Cs s' d).name) := by
        rw [hivI]; exact (hIB.ind s').2.2.2.2.2.1
      have hn1 : ι.nctors s' = 1 := by
        have h0 := c.isLt
        by_contra hne
        have ha := hst.ctor_unique ⟨0, by omega⟩
        have hb := hst.ctor_unique ⟨1, by omega⟩
        rw [Fin.ext_iff] at ha hb
        simp at ha hb
        omega
      have hc0 : (⟨0, by omega⟩ : Fin (ι.nctors s')) = c := hst.ctor_unique _
      have hget0 : iv.ctors[0]? = some (Cs s' c).name := by
        rw [hctorsI, List.getElem?_ofFn]
        simp only [show 0 < ι.nctors s' by omega, dite_true]
        rw [hc0]
      have hlen1 : iv.ctors.length = 1 := by rw [hctorsI, List.length_ofFn, hn1]
      have hctors1 : iv.ctors = [(Cs s' c).name] := by
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
        rw [ha] at hget0 ⊢
        simp at hget0
        rw [hget0]
      have hcP : findDecl P (Cs s' c).name = some (.ctorInfo (Cs s' c)) :=
        hfind (.ctorInfo (Cs s' c)) (by
          simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
          exact .inl (.inr ⟨_, ⟨s', rfl⟩, List.mem_ofFn.mpr ⟨c, rfl⟩⟩))
      have hcd : findDecl decls (Cs s' c).name = some (.ctorInfo (Cs s' c)) := by
        obtain ⟨-, -, hcl, -⟩ := hG.deps _ hmem
        obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.mp
          (hcl iv rfl _ (by rw [hctors1]; exact List.mem_singleton_self _))
        have h1 := OracleWhnf.findConst_sub hG.sub hci'
        rw [hcP] at h1
        cases h1
        exact hci'
      have hnf : (Cs s' c).numFields = (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields :=
        (hIB.ctor s' c).2.2.2.2.2.1
      have hmask' : mask = Array.replicate (Cs s' c).numFields .keep := by
        have := hkm.2 0 _ _ hget0 hcd
        rw [hmk] at this
        cases this; rfl
      have hcount : Array.count ConstructorArgRelevance.keep (mask.extract 0 i) = i := by
        rw [hmask']; exact count_keep_extract (by omega)
      -- the sort of `s`
      have hdisj : PropInductive E B s ∨
          ∃ n u, arityShape iv.type = some (n, u) ∧ u.isNeverZero = true := by
        obtain ⟨-, -, ⟨nn, u, har, hu⟩, -⟩ := hG.phase _ hmem
        rcases hu with rfl | hnz | ⟨-, hnel⟩
        · exact .inl ((RegisterInd.propInductive_iff hG.prog hG.wf hfdP har (.inl rfl)).2 rfl)
        · exact .inr ⟨nn, u, har, hnz⟩
        · exact absurd ⟨.inr ⟨_, hctors1⟩, _, by rw [hctors1]; exact List.mem_singleton_self _, _, hcd,
            by omega⟩ hnel
      have hind : ErasesInd E B (evalEnvOf view cfg decls) st₃.gdecls s :=
        StateLemmas.ErasesInd.ext hx₂ (hok₁.inductives s rr (hname ▸ hreg₁)).2.1
      dsimp only
      rw [hcount]
      exact ⟨.proj (subsingleton_of_structure hG.wf hBS hst) (hname ▸ hiid) hfd hdisj her,
        .proj (hname ▸ hiid) hind hdeps, hok₂, LenvExt.trans hext₁ hx₂, hn₂⟩
    | _ => cases hx
  | _ =>
    dsimp only at hrun
    cases hrun

/-- **The `let` step at the restricted hypothesis**. The body is
erased from the state after the value's run, so the state predicate is asked to be kept
between states with `StateOKMX` whose environments extend (`hRk`). The statement: for a
fragment `Q` that passes to the value and to the opened body, and whose values
do not mention `Int.casesOn` (`MachineFreeM`, the frame lemma's premise), from the specification at
fuel `k` of the terms of `Q`, the specification at `k + 2` of a `let`. Counterpart: the `tLetIn`
case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem exprSpecNR_letE (hG : CoreEnvM E B P decls view cfg)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hQv : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
      Q v ∧ FrameM.MachineFreeM cfg v)
    (hQb : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
      Q (b.instantiate1' (.fvar y)))
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    {k : Nat} (ih : ∀ e, ExprSpecNR E B view cfg decls R Q k e) {x : Name} {T v b : Lean.Expr}
    {nd : Bool} :
    ExprSpecNR E B view cfg decls R Q (k + 2) (.letE x T v b nd) := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  rw [visitLet] at hrun
  simp only [letMonocular, withLocalDef] at hrun
  rw [runPure_bind, fresh_run, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_withReader, runPure_bind] at hrun
  obtain ⟨⟨⟨tv, st₁⟩, ps₁⟩, hval, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨tb, st₂⟩, ps₂⟩, hbody, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hrun
  rw [mkLetIn_run (l := ⟨pureFVar ps.next, x, T, some v⟩) rfl rfl] at hrun
  cases hrun
  have hfv := TrM.fvarsIn he
  obtain ⟨T', v', b', rfl, hT, hv, hb⟩ := trM_letE_inv he
  obtain ⟨U, hU⟩ := ht
  obtain ⟨R₀, -, hvT, hbR, -⟩ := Metalean.Defeq.letE_inv hU
  rw [Metalean.Expr.inst_wk] at hbR
  have hxΔ := hctx.freshNext
  have hfx : ∀ {e : Lean.Expr}, FVarsIn (fun y => (Δ.findF y).isSome) e →
      FVarsIn (· ≠ pureFVar ps.next) e :=
    fun h => fvarsIn_mono (fun y hy hyx => by subst hyx; simp [hxΔ] at hy) h
  have hne : ∀ y, y ≠ pureFVar ps.next → (pureFVar ps.next == y) = false := fun y hy =>
    Bool.eq_false_iff.mpr fun h => hy ((fvarId_beq_iff _ _).mp h).symm
  obtain ⟨hqv, hmfv⟩ := hQv hq
  -- the value, under the `let`'s own local, is visited as under the caller's locals
  have hval' : (visitExpr (m := PureM) k v).runPure st
      { tc with lctx := tc.lctx.mkLetDecl (pureFVar ps.next) x T v nd } ⟨decls, view⟩
        ⟨ps.next + 1⟩ = .ok ((tv, st₁), ps₁) := by
    rw [← hval]
    refine (((FrameM.trav hD k).expr ⟨hfx hfv.2.1, hmfv⟩ st ⟨ps.next + 1⟩
      { tc with lctx := tc.lctx.mkLetDecl (pureFVar ps.next) x T v nd }
      (⟨pureFVar ps.next, x, T, some v⟩ :: tc.locals) tc.locals hctx.config ?_ ?_).1).symm
    · intro y hy l hl
      simp only [Pure.findLocal, List.find?_cons, hne y hy] at hl
      obtain ⟨A, a, hA, -, -, hav⟩ := hctx.locals l (List.mem_of_find?_eq_some hl)
      exact ⟨hfx (TrM.fvarsIn hA), fun w hw => hfx (TrM.fvarsIn (hav w hw))⟩
    · intro y hy
      simp [Pure.findLocal, hne y hy]
  obtain ⟨herv, hdepsv, hokv, hxv, hnv⟩ :=
    (fun h => ih v hqv h hv ⟨_, hvT⟩
      ((hctx.setLctx (tc.lctx.mkLetDecl (pureFVar ps.next) x T v nd)).mono (Nat.le_succ _)) hok hR
      hval') (fun d us y ho hy => hfu d us y (.inl ho) hy)
  have hctx' := (hctx.pushLet (nm := x) hT hv hvT
    (tc.lctx.mkLetDecl (pureFVar ps.next) x T v nd)).mono hnv
  have hbody' : TrM E B lps Γ ((some (pureFVar ps.next), .vlet v') :: Δ)
      (b.instantiate1' (.fvar (pureFVar ps.next))) b' :=
    TrM.instN_fvar hb (InstFV.zeroLet hxΔ _)
  obtain ⟨herb, hdepsb, hokb, hxb, hnb⟩ :=
    (fun h => ih _ (hQb hq) h hbody' ⟨_, hbR⟩ hctx' hokv (hRk _ _ _ hok hokv hxv hR) hbody)
      (fun d us y ho hy => hfu d us y (.inr ((occursAt_inst_fvar b 0).1 ho)) hy)
  have hcl : closedn 0 tb = true := by
    have := ErasesM.closed hbody' herb.toM
    rwa [countP_none hctx'.nobv] at this
  have hfb : FVarsIn (· ≠ pureFVar ps.next) b := hfx (by simpa [MLCtx.findF] using hfv.2.2)
  exact ⟨.letE hv ⟨_, hvT⟩ herv (ErasesMR.abstract_let hG.prog hG.sub hxΔ rfl hfb hcl herb),
    .letIn (ErasesDepsMR.ext hxb hdepsv) (ErasesDepsMR.toBvar hdepsb 0), hokb, LenvExt.trans hxv hxb,
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans hnv hnb)⟩

end

end EraseProof.Machine.Iface6
