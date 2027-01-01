import Hydropus.Univ.PartialCases

/-!
# The fundamental theorem over a set of judgements

* `compJ_cas`: a `case`.
* `erJ_fundamental`: **an erasure with the judgements of `J` (`ErJ`) realises the term at each type that `J` gives to it**, by induction on `ErJ`.
  Soundness is used for members of `J` alone. No case uses injectivity of `Π` in the bound, or regularity in the bound.
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Metalean EraseProof
open NaturalModel.Struct3 (Val ν0 kleene CompR compR_mono compR_val compR_fwd OracleOK)
open NaturalModel.SetModel.Real (RParams Ev substl_closed)

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3 Pm.NaturalModel.E4 Pm.NaturalModel.Struct3.SK
open _root_.NaturalModel.E4.Gen (Cx CxWF Sys AllowG Typed forall2_ofFn' ev_mkApps_congr rl rl_snoc rl_closed rl_append length_rl fieldNode fieldIndex fieldArg indexGuards
  wkF cxWF_ext cxWF_letv cxWF_over cxWF_bind cxWF_guard cxWF_guards fixBody_subst branch_subst wkN_var getD_two ev_case_ctor substl_ctorTerm)
open _root_.NaturalModel.E4 (subst_extend_eq Names zpat)
open _root_.NaturalModel.LBEvalFuel (substlAt)

variable {ζ : Sigs} {L : Type} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)} {J : Judg ζ}
  {R : Measure M L}

/-- **A `case`**, over `J`. `hb` is the conclusion of the theorem for the branches. -/
theorem compJ_cas (hE : EnvWF E) (HJ : JSound E H J) {N : Names ζ} {A : AllowG ζ} (HL : HeadJ E H S J N A) {m n : ℕ} {C : Cx ζ L m n}
    (hC : CxWF E C) {γ : Fin n → M.Obj} {w : Fin m → LBTerm} (hσ : RSubJ E H S R C γ w) {e maj T : Expr ζ 0 n} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
    (is : Fin (ι.nindices si) → Expr ζ 0 n) (iid : InductiveId) (np : ℕ) (tmaj : LBTerm) (brs : List (List BinderName × LBTerm))
    (nms : Fin (ι.nctors si) → List BinderName) (tb : Fin (ι.nctors si) → LBTerm) (l : Level 0)
    (Tb : (c : Fin (ι.nctors si)) → Expr ζ 0 (n + (ι.ctors si c).nfields + (ι.ctors si c).nrecFields))
    (hA : A.cas η (zpat ls)) (ht : J C.Γ e e T) (hm : E[C.Γ] ⊢ maj : .ind η si ls ps is)
    (hl : J C.Γ (.ind η si ls ps is) (.ind η si ls ps is) (.sort l)) (hl0 : l.eval ν0 ≠ 0)
    (hid : ∀ c : Fin (ι.nctors si), (N.ctor η si.val c.val).ind = iid ∧ (N.ctor η si.val c.val).npars = np)
    (hbr : ∀ c, brs[(N.ctor η si.val c.val).tag]? = some (nms c, tb c))
    (hlen : ∀ c, (nms c).length = (N.ctor η si.val c.val).order.length)
    (hord : ∀ c, ∀ j ∈ (N.ctor η si.val c.val).order, j < (ι.ctors si c).nfields + (ι.ctors si c).nrecFields)
    (hmaj : Comp S (M.decode (den E M H ν0 C.Γ (.ind η si ls ps is) γ)) (den E M H ν0 C.Γ maj γ) (substl (rl w) tmaj))
    (hb : ∀ c, CxWF E (C.branch E η si c ls ps is maj (N.ctor η si.val c.val).order) →
      RealP E H S (PJ E H S R (C.branch E η si c ls ps is maj (N.ctor η si.val c.val).order))
        (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (wkF si c e) (Tb c) (tb c)) :
    Comp S (M.decode (den E M H ν0 C.Γ T γ)) (den E M H ν0 C.Γ e γ) (substl (rl w) (.case (iid, np) tmaj brs)) := by
  have hΓ := hC.ctx
  have hw : ∀ v, Val ρ (w v) := fun v => (hσ.2.2 v).1
  have hle := HJ.defeq hl
  have hps := (Defeq.ind_typed hE hle).1
  have hI : InductiveWF E (E.get η).block := (hE.entryWF η).block
  -- the value of the scrutinee is a constructor
  obtain ⟨d, hd⟩ := hmaj.1
  obtain ⟨hvd, hrd⟩ := hmaj.2 d hd
  obtain ⟨c, tps, ws, rs, fv, rv, htl, rfl, hγ', ho, hix, hws, hrs⟩ := HL.caseInv hΓ hσ.1 η si ls ps is l hA hl hl0 _ d hvd hrd
  have hok : E[C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢ ok :=
    TeleWF.appendCtxWF ((hI.ctors si c).fieldTele rfl hΓ hps) hΓ
  have hwk : ∀ e T, E[C.Γ] ⊢ e : T → (E[C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢ wkF si c e : wkF si c T) ∧
      den E M H ν0 (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (wkF si c e) (Fin.append (Fin.append γ fv) rv) =
        den E M H ν0 C.Γ e γ := fun e T h => ⟨(wk2 (M := M) (H := H) hE hok h).1, (wk2 hE hok h).2 γ fv rv⟩
  have hfo := fun f => (hI.ctors si c).fieldOrdinary (η := η) (Γ := C.Γ) (ls := ls) f hps
  have hfr := fun f => (hI.ctors si c).fieldRecursive (η := η) (ls := ls) f hΓ hps
  have hnt := Defeq.ctor_congr hI (fun p => CtorWF.fieldParams ((E.get η).block.ctors si c) p hps) hfo hfr
  have hnode : Typed E (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (fieldNode η si c ls ps) := ⟨_, hnt⟩
  -- the fields in the emitted order
  let nm := N.ctor η si.val c.val
  have hfa : ∀ a : Fin nm.order.length, Typed E (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (fieldArg si c nm.order a) ∧
      Val ρ ((List.ofFn ws ++ List.ofFn rs).getD (nm.order.get a) .box) ∧ ∃ A,
        S.RelO A (den E M H ν0 (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (fieldArg si c nm.order a)
          (Fin.append (Fin.append γ fv) rv)) ((List.ofFn ws ++ List.ofFn rs).getD (nm.order.get a) .box) := by
    intro a
    unfold fieldArg
    rcases getD_two (ι.ctors si c).nfields (ι.ctors si c).nrecFields (nm.order.get a) with ⟨f, hf⟩ | ⟨f, hf⟩ | hf
    · rw [hf, hf]
      refine ⟨⟨_, hfo f⟩, ?_⟩
      rw [CtorSig.fieldOrdinary, wkN_var, den_var, Fin.append_left, Fin.append_right]; exact hws f
    · rw [hf, hf]
      refine ⟨⟨_, hfr f⟩, ?_⟩
      rw [CtorSig.fieldRecursive, den_var, Fin.append_right]; exact hrs f
    · -- the position is that of a field
      have h1 := hf Bool (fun _ => true) (fun _ => true) false
      have hj : nm.order.get a < (List.ofFn (fun _ : Fin (ι.ctors si c).nfields => true) ++
          List.ofFn fun _ : Fin (ι.ctors si c).nrecFields => true).length := by simpa using hord c _ (List.get_mem nm.order a)
      grind
  have his := (Defeq.ind_typed hE hle).2
  have hnx : ∀ i, Typed E (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (fieldIndex E η si c ls ps i) := fun i => by
    obtain ⟨_, h⟩ := hnt.regular
    exact ⟨_, (Defeq.ind_typed hE h).2 i⟩
  have hCb : CxWF E (C.branch E η si c ls ps is maj nm.order) := by
    refine cxWF_bind (cxWF_guard (cxWF_guards (cxWF_over hC hok fun e ⟨T, h⟩ => ⟨_, (hwk e T h).1⟩) fun p hp => ?_)
      ⟨_, (hwk _ _ hm).1⟩ hnode) fun a => (hfa a).1
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨⟨_, (hwk _ _ (his i)).1⟩, hnx i⟩
  have hSb : RSubJ E H S R (C.branch E η si c ls ps is maj nm.order) (Fin.append (Fin.append γ fv) rv)
      (Fin.append w fun a => (List.ofFn ws ++ List.ofFn rs).getD (nm.order.get a) .box) := by
    have h0 := rsubJ_over hC (fun e ⟨T, h⟩ => (hwk e T h).2) hγ' hσ
    refine rsubJ_bind (C := ((C.over (((E.get η).block.ctors si c).fieldTele η ls ps) (wkF si c)).guards (indexGuards E η si c ls ps is)).guard
      (wkF si c maj) (fieldNode η si c ls ps)) ⟨h0.1, fun p hp => ?_, h0.2.2⟩ fun a => (hfa a).2
    rcases List.mem_cons.1 hp with rfl | hp
    · exact (hwk _ _ hm).2.trans ho
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact (hwk _ _ (his i)).2.trans (hix i)
      · exact h0.2.1 p hp
  have h1 := hb c hCb _ _ ⟨_, rfl, hSb⟩
  rw [(hwk _ _ (HJ.defeq ht)).2] at h1
  refine HJ.retype hΓ hσ.1 ht (compR_fwd (fun r hr => ?_) h1)
  -- evaluation
  obtain ⟨b, cd, hdc, hn, hbf⟩ := HL.decl.ctor η si c (zpat ls) (.inr hA)
  obtain rfl := hbf hA
  rw [_root_.NaturalModel.LBEvalFuel.substl_eq_substlAt, _root_.NaturalModel.LBEvalFuel.substlAt_case, ← (hid c).1, ← (hid c).2]
  refine ev_case_ctor HL.decl.fl hdc hn htl hd (ns := nms c) (tb := substlAt nm.order.length (rl w) (tb c)) ?_ (hlen c) ?_
  · rw [List.getElem?_map, hbr c]
    simp [hlen c, nm]
  · have hrl : (nm.order.map fun i => (List.ofFn ws ++ List.ofFn rs).getD i .box).reverse =
        rl fun a : Fin nm.order.length => (List.ofFn ws ++ List.ofFn rs).getD (nm.order.get a) .box := by
      unfold rl
      congr 1
      conv_lhs => rw [← List.ofFn_get nm.order, List.map_ofFn]
      rfl
    rw [hrl]
    have hW := rl_closed (ρ := ρ) fun a => (hfa a).2.1
    have := _root_.NaturalModel.LBEvalFuel.substl_substlAt hW (rl w) (tb c) (rl_closed hw)
    rw [length_rl] at this
    rw [this, ← rl_append]
    exact hr

/-- **The fundamental theorem of the erasure relation over a set of judgements.** -/
theorem erJ_fundamental (hE : EnvWF E) (HJ : JSound E H J) {X : Sys ζ L} (hX : SysJ E H ρ R X) (HL : HeadJ E H S J X.N X.A) {m n : ℕ}
    {C : Cx ζ L m n} {e : Expr ζ 0 m} {tb : LBTerm} (h : ErJ E X J C e tb) (hC : CxWF E C) {T : Expr ζ 0 n}
    (ht : J C.Γ (e.subst C.s) (e.subst C.s) T) : RealP E H S (PJ E H S R C) C.Γ (e.subst C.s) T tb := by
  have pos : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {e T : Expr ζ 0 n} {l : Level 0}, E[Γ] ⊢ ok → X.pf Γ e = false → E[Γ] ⊢ e : T →
      E[Γ] ⊢ T : .sort l → l.eval ν0 ≠ 0 := fun hΓ hp he hT h0 => Bool.false_ne_true (hp.symm.trans ((hX.pf _ _ _ _ hΓ he hT).2 h0))
  induction h with
  | @proof m n C e T' l hp he hT =>
    refine realJ_zero HJ (envOK_PJ C) hC.ctx he hT ((hX.pf _ _ _ _ hC.ctx (HJ.defeq he) (HJ.defeq hT)).1 hp) ht fun γ σ _ => ?_
    rw [_root_.NaturalModel.SetModel.Real.substl_box]
    exact compR_val ρ (_root_.NaturalModel.Struct3.val_box ρ) trivial
  | @arity m n k C e Δ v _ he hΔ =>
    exact fun γ σ hσ => HJ.retype hC.ctx ((envOK_PJ C).val γ σ hσ) ht (realJ_arity hE HJ (envOK_PJ C) hC.ctx Δ v hΔ he γ σ hσ)
  | @conv m n C e e' T' tb hcv he' _ ih =>
    rintro γ _ ⟨w, rfl, hσ⟩
    refine HJ.retype hC.ctx hσ.1 (A := M.decode (den E M H ν0 C.Γ T' γ)) ht ?_
    rw [hX.cv hC.ctx hcv γ hσ.1 hσ.2.1]
    exact ih hC he' γ _ ⟨w, rfl, hσ⟩
  | @absurd m n C e tb hab _ =>
    rintro γ _ ⟨w, rfl, hσ⟩
    exact absurd hσ.2.1 (hX.ab hC.ctx hab γ hσ.1)
  | @run m n C e tb tb' hsim _ _ ih =>
    rintro γ _ ⟨w, rfl, hσ⟩
    exact compR_fwd (hX.sim hsim w fun v => (hσ.2.2 v).1) (ih hC ht γ _ ⟨w, rfl, hσ⟩)
  | @var m n C v hv =>
    rintro γ _ ⟨w, rfl, hσ⟩
    obtain ⟨hvv, A, hA, hok⟩ := hσ.2.2 v
    rw [hv] at hok
    rw [substl_rl_var fun v => (hσ.2.2 v).1]
    exact HJ.retype hC.ctx hσ.1 ht (compR_val ρ hvv hok)
  | @app m n C f a t t' tf ta hp hf ha _ _ ihf iha =>
    obtain ⟨_, hπ⟩ := (HJ.defeq hf).regular
    obtain ⟨l₁, l₂, hd, hcod, _⟩ := hπ.forallE_ty_inv
    exact realJ_app hE HJ (envOK_PJ C) hC.ctx hd hcod ht
      (pos hC.ctx hp (Defeq.app (HJ.defeq hf) (HJ.defeq ha)) (hcod.inst_congr (HJ.defeq ha))) (ihf hC hf) (iha hC ha)
  | @lam m n C t b t' l tb hp ht' hb he ih =>
    have ht₀ : E[C.Γ] ⊢ .lam (t.subst C.s) (b.subst C.s.lift) : T := HJ.defeq ht
    obtain ⟨_, ⟨l₁, hd⟩, _, _⟩ := ht₀.lam_inv
    have hcod := HJ.defeq ht'
    have hl : l.eval ν0 ≠ 0 := fun h0 => pos hC.ctx hp (.lamDF hd hcod hcod (HJ.defeq hb) (HJ.defeq hb)) (.forallEDF hd hcod hcod)
      (by rw [Level.eval_imax, h0, Nat.imax_zero_right])
    refine realJ_lam (P' := PJ E H S R (C.ext (t.subst C.s))) HJ (envOK_PJ C) hC.ctx hE ?_ ht hd ht' hb hl ?_
      (ih (cxWF_ext hC ⟨_, hd⟩) hb)
    · rintro γ _ x w ⟨v, rfl, hσ⟩ hw hr
      exact ⟨_, (rl_snoc v w).symm, rsubJ_ext hE hC ⟨_, hd⟩ hσ hw hr⟩
    · rintro γ _ ⟨w, rfl, hσ⟩
      rw [length_rl]
      exact (he.toErG HJ.defeq).closed
  | @lamP m n C t b T' l tb hp hcl he hT =>
    refine realJ_zero HJ (envOK_PJ C) hC.ctx he hT ((hX.pf _ _ _ _ hC.ctx (HJ.defeq he) (HJ.defeq hT)).1 hp) ht ?_
    rintro γ _ ⟨w, rfl, hσ⟩
    have hc : closedn 0 (substl (rl w) (.lambda .anon tb)) = true :=
      TargetLift.closedn_substl _ _ 0 (rl_closed fun v => (hσ.2.2 v).1) (by rw [Nat.zero_add, length_rl]; exact hcl)
    rw [_root_.NaturalModel.SetModel.Real.substl_lambda] at hc ⊢
    exact compR_val ρ ⟨_root_.NaturalModel.SetModel.Real.final_lambda ρ _ _, hc⟩ trivial
  | @letE m n C t v b Tv r va tb hv hb _ _ ihv ihb =>
    refine realJ_let (P' := PJ E H S R (C.letv (v.subst C.s))) HJ (envOK_PJ C) hC.ctx ?_ ht (ihv hC hv)
      ((subst_extend_eq C.s (v.subst C.s) b).symm ▸ ihb (cxWF_letv hC ⟨_, HJ.defeq hv⟩) hb)
    rintro γ _ w ⟨z, rfl, hσ⟩ hw hr
    exact ⟨_, (rl_snoc z w).symm, rsubJ_letv hσ hw hr⟩
  | @const m n C kind nl η ls _ hA =>
    rintro γ _ ⟨w, rfl, hσ⟩
    rw [substl_closed _ (.const _) rfl]
    exact HL.const hC.ctx hσ.1 η ls T hA ht
  | @ctor m n C ι η si c ls ps fds recFds tf tr qs Qs tq Tf Tr hA hq hf hr _ _ _ ihq ihf ihr =>
    rintro γ _ ⟨w, rfl, hσ⟩
    rw [substl_ctorTerm, List.map_append, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    exact compJ_ctor HL hC.ctx hσ.1 η si c ls _ _ _ T _ _ _ hA ht (fun p => ⟨_, _, ihq p hC (hq p) γ _ ⟨w, rfl, hσ⟩⟩)
      (fun f => ⟨_, ihf f hC (hf f) γ _ ⟨w, rfl, hσ⟩⟩) fun f => ⟨_, ihr f hC (hr f) γ _ ⟨w, rfl, hσ⟩⟩
  | @quotMk m n C η l α r a ta hA ha _ ih => exact HL.quotMk (envOK_PJ C) hC.ctx η l _ _ _ T ta hA ht (ih hC ha)
  | @quotLift m n C η l₁ l₂ α r β f h a Tf Ta tf ta hp hA hf ha _ _ ihf iha =>
    have ht₀ : E[C.Γ] ⊢ .quotLift η l₁ l₂ (α.subst C.s) (r.subst C.s) (β.subst C.s) (f.subst C.s) (h.subst C.s) (a.subst C.s) : T :=
      HJ.defeq ht
    have hl : l₂.eval ν0 ≠ 0 := by
      cases ht₀.generation with
      | quotLift hT _ _ hβ => exact pos hC.ctx hp (hT.conv ht₀) hβ.left
    exact HL.quotLift (envOK_PJ C) hC.ctx η l₁ l₂ _ _ _ _ _ _ T Tf Ta tf ta hA hl ht hf ha (ihf hC hf) (iha hC ha)
  | @cas m n C e maj ι η si ls ps is iid np tmaj brs nms tb l Tb hA _ hpm hm hl hTb hid hbr _ hlen hord _ _ ihm ihb =>
    rintro γ _ ⟨w, rfl, hσ⟩
    refine compJ_cas hE HJ HL hC hσ η si ls ps is iid np tmaj brs nms tb l Tb hA ht (HJ.defeq hm) hl
      (pos hC.ctx hpm (HJ.defeq hm) (HJ.defeq hl)) hid hbr hlen hord (ihm hC hm γ _ ⟨w, rfl, hσ⟩) fun c hCb => ?_
    have hsub := branch_subst (E := E) C η si c ls ps is (maj.subst C.s) (X.N.ctor η si.val c.val).order e
    have := ihb c hCb (T := Tb c) (by rw [hsub]; exact hTb c)
    rwa [hsub] at this
  | @fix m n C Ns i₀ f k ra Δ B l lab prm tb hf hΔ hB hfb hpf hprm hra hb ih =>
    rintro γ _ ⟨w, rfl, hσ⟩
    have hok : ∀ i, E[C.Γ ++ Δ i] ⊢ ok := fun i => HJ.tele_ok hC.ctx (hf i)
    refine HJ.retype hC.ctx hσ.1 ht (compJ_fix hE HJ HL.decl.fl hC hσ f k ra Δ B l lab prm tb hf hΔ hB
      (fun i => pos (hok i) (hpf i) (HJ.defeq (hfb i)) (HJ.defeq (hB i))) hprm hra
      (fun i => ((hb i).toErG HJ.defeq).closed) (hX.wf _ _) (fun i hCi => ?_) i₀)
    have hsub := fixBody_subst C lab prm f k Δ i
    have := ih i hCi (T := B i) (by rw [hsub]; exact hfb i)
    rwa [hsub] at this
  | @recCall m n C v μ as tas T' hμ hp hdc hs _ iha =>
    rintro γ _ ⟨w, rfl, hσ⟩
    refine HJ.retype hC.ctx hσ.1 (A := M.decode (den E M H ν0 C.Γ T' γ)) ht ?_
    rw [show ((Expr.var v).apps as).subst C.s = (C.s v).apps fun a => (as a).subst C.s by rw [Expr.subst_apps]; rfl] at hp ⊢
    obtain ⟨_, A, hA, hok⟩ := hσ.2.2 v
    simp only [hμ, VarJ] at hok
    obtain ⟨vs, hvs, hQ⟩ := apLJ_use hE HJ hX.pf hC.ctx hσ.1 hA hs hp hok fun a T' h => iha a hC h γ _ ⟨w, rfl, hσ⟩
    rw [AsmNat.substl_mkApps, substl_rl_var fun v => (hσ.2.2 v).1, List.map_ofFn]
    exact compR_fwd (fun r hr => (ev_mkApps_congr (fun _ => Iff.rfl) (forall2_ofFn' hvs) r).2 hr)
      (hQ (by simpa only [List.map_ofFn, Function.comp_def] using hX.dc hC.ctx hdc γ hσ.1 hσ.2.1))

end Pm.NaturalModel.E4.Gen
