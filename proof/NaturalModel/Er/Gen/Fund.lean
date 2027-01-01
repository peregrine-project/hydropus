import NaturalModel.Er.Gen.Cases

/-!
# The fundamental theorem for the general erasure relation

`erG_fundamental`: if `tb` is an erasure of `e` in a typed context `C` (relation `ErG`), then `tb`
realises `e`, at every valuation of the typing context that satisfies the guards of `C` and for all
realizers of its scope. The premises are the laws of the heads (`HeadLaws`: constants, constructors,
case inversion, quotients) and the correctness of the oracles (`SysOK`). By induction on `ErG`.

`erG_closed` is the case of a closed term.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  (S : AsmStruct M (kleene.{u} ρ)) {L : Type} {R : Measure M L}

/-- **The fundamental theorem for the general erasure relation.** -/
theorem erG_fundamental (hE : EnvWF E) (HS : HeadSound E M H ν0) {X : Sys ζ L}
    (hX : SysOK E H ρ R X) (HL : HeadLaws E H S X.N X.A) {m n : Nat} {C : Cx ζ L m n}
    {e : Expr ζ 0 m} {tb : LBTerm} (h : ErG E X C e tb) (hC : CxWF E C) {T : Expr ζ 0 n}
    (ht : E[C.Γ] ⊢ e.subst C.s : T) : RealP E H S (PG E H S R C) C.Γ (e.subst C.s) T tb := by
  induction h with
  | @box m n C e hb =>
    rcases Bool.or_eq_true_iff.1 hb with hp | hy
    · obtain ⟨l, hT⟩ := ht.regular
      exact realP_proof hE HS (envOK_PG R C) hC.ctx ht hT ((hX.pf _ _ _ _ hC.ctx ht hT).1 hp)
    · exact realP_arity S hE HS (envOK_PG R C) hC.ctx ht (hX.ty _ _ _ hy ht)
  | @conv m n C e e' tb hcv _ ih =>
    obtain ⟨⟨T', hb⟩, heq⟩ := hX.cv hC.ctx hcv ht
    rintro γ _ ⟨w, rfl, hσ⟩
    have h2 := heq γ hσ.1 hσ.2.1
    have ha := (snd hE HS hC.ctx ht hσ.1).2
    rw [h2] at ha ⊢
    rw [ty_unique ha (snd hE HS hC.ctx hb hσ.1).2]
    exact ih hC hb γ _ ⟨w, rfl, hσ⟩
  | @absurd m n C e tb hab _ =>
    rintro γ _ ⟨w, rfl, hσ⟩
    exact absurd hσ.2.1 (hX.ab hC.ctx hab γ hσ.1)
  | @run m n C e tb tb' hsim _ _ ih =>
    rintro γ _ ⟨w, rfl, hσ⟩
    exact compR_fwd (hX.sim hsim w fun v => (hσ.2.2 v).1) (ih hC ht γ _ ⟨w, rfl, hσ⟩)
  | @var m n C v hv =>
    rintro γ _ ⟨w, rfl, hσ⟩
    obtain ⟨hvv, T', hT', hok⟩ := hσ.2.2 v
    rw [hv] at hok
    have hlt : m - 1 - v.val < (rl w).length := by have := v.isLt; rw [length_rl]; omega
    rw [NaturalModel.SetModel.Real.substl_bvar _ _ (rl_closed fun v => (hσ.2.2 v).1) hlt, rl_get]
    have ht' : E[C.Γ] ⊢ C.s v : T := ht
    rw [den_types_eq hE HS hC.ctx ht' hT' hσ.1]
    exact compR_val ρ hvv hok
  | @app m n C f a tf ta hp _ _ ihf iha =>
    have ht₀ : E[C.Γ] ⊢ .app (f.subst C.s) (a.subst C.s) : T := ht
    obtain ⟨t₁, t', hf, ha, hT⟩ := ht₀.app_inv
    obtain ⟨_, hπ⟩ := hf.regular
    obtain ⟨l₁, l₂, hd, hcod, _⟩ := hπ.forallE_ty_inv
    have hl : l₂.eval ν0 ≠ 0 := fun h0 => by
      have := (hX.pf _ _ _ _ hC.ctx (Defeq.app hf ha) (hcod.inst_congr ha)).2 h0
      exact Bool.false_ne_true (hp.symm.trans this)
    exact realP_typeEq S hE HS (envOK_PG R C) hC.ctx hT.symm
      (realP_app hE HS (envOK_PG R C) hC.ctx hd hcod ha hl (ihf hC hf) (iha hC ha))
  | @lam m n C t b tb hp hb ih =>
    have ht₀ : E[C.Γ] ⊢ .lam (t.subst C.s) (b.subst C.s.lift) : T := ht
    obtain ⟨t', hdt, hbt, hT⟩ := ht₀.lam_inv
    obtain ⟨l₁, hd⟩ := hdt
    obtain ⟨l₂, hcod⟩ := hbt.regular
    have hπ : E[C.Γ] ⊢ .forallE (t.subst C.s) t' : .sort (l₁.imax l₂) := .forallEDF hd hcod hcod
    have hl : l₂.eval ν0 ≠ 0 := fun h0 => by
      have := (hX.pf _ _ _ _ hC.ctx (hT.conv ht₀) hπ).2
        (by rw [Level.eval_imax, h0, Nat.imax_zero_right])
      exact Bool.false_ne_true (hp.symm.trans this)
    refine realP_typeEq S hE HS (envOK_PG R C) hC.ctx hT.symm
      (realP_lam (P' := PG E H S R (C.ext (t.subst C.s))) hE HS (envOK_PG R C) hC.ctx
        ?_ hd hcod hbt hl ?_ (ih (cxWF_ext hC ⟨_, hd⟩) hbt))
    · rintro γ _ x w ⟨v, rfl, hσ⟩ hw hr
      exact ⟨_, (rl_snoc v w).symm, rsubG_ext hE hC ⟨_, hd⟩ hσ hw hr⟩
    · rintro γ _ ⟨w, rfl, hσ⟩
      rw [length_rl]
      exact hb.closed
  | @lamP m n C t b tb hp hcl =>
    obtain ⟨l, hT⟩ := ht.regular
    refine realP_lamP hE HS (envOK_PG R C) hC.ctx ht hT ((hX.pf _ _ _ _ hC.ctx ht hT).1 hp) ?_
    rintro γ _ ⟨w, rfl, hσ⟩
    rw [length_rl]
    exact hcl
  | @letE m n C t v b va tb _ _ ihv ihb =>
    have ht₀ : E[C.Γ] ⊢ .letE (t.subst C.s) (v.subst C.s) (b.subst C.s.lift) : T := ht
    obtain ⟨r, _, hv, hb, hT⟩ := ht₀.letE_inv
    rw [subst_extend_eq] at hb
    refine realP_typeEq S hE HS (envOK_PG R C) hC.ctx hT.symm ?_
    refine realP_let (P' := PG E H S R (C.letv (v.subst C.s))) (envOK_PG R C) ?_ (ihv hC hv)
      ((subst_extend_eq C.s (v.subst C.s) b).symm ▸ ihb (cxWF_letv hC ⟨_, hv⟩) hb)
    rintro γ _ w ⟨z, rfl, hσ⟩ hw hr
    exact ⟨_, (rl_snoc z w).symm, rsubG_letv hv hσ hw hr⟩
  | @const m n C kind nl η ls _ hA =>
    rintro γ _ ⟨w, rfl, hσ⟩
    rw [NaturalModel.SetModel.Real.substl_closed _ (.const _) rfl]
    exact HL.const hC.ctx hσ.1 η ls T hA ht
  | @ctor m n C ι η si c ls ps fds recFds tf tr qs Qs tq hA hqt _ _ _ ihq ihf ihr =>
    rintro γ _ ⟨w, rfl, hσ⟩
    rw [substl_ctorTerm, List.map_append, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    exact comp_ctor HL hC.ctx hσ.1 η si c ls _ _ _ T _ _ _ hA ht
      (fun p => ⟨_, _, ihq p hC (hqt p) γ _ ⟨w, rfl, hσ⟩⟩)
      (fun f T' h => ihf f hC h γ _ ⟨w, rfl, hσ⟩) fun f T' h => ihr f hC h γ _ ⟨w, rfl, hσ⟩
  | @quotMk m n C η l α r a ta hA _ ih =>
    exact HL.quotMk (envOK_PG R C) hC.ctx η l _ _ _ T ta hA ht fun _ h => ih hC h
  | @quotLift m n C η l₁ l₂ α r β f h a tf ta hp hA _ _ ihf iha =>
    have ht₀ : E[C.Γ] ⊢ .quotLift η l₁ l₂ (α.subst C.s) (r.subst C.s) (β.subst C.s) (f.subst C.s)
      (h.subst C.s) (a.subst C.s) : T := ht
    have hl : l₂.eval ν0 ≠ 0 := fun h0 => by
      cases ht₀.generation with
      | quotLift hT _ _ hβ =>
        exact Bool.false_ne_true
          (hp.symm.trans ((hX.pf _ _ _ _ hC.ctx (hT.conv ht₀) hβ.left).2 h0))
    exact HL.quotLift (envOK_PG R C) hC.ctx η l₁ l₂ _ _ _ _ _ _ T tf ta hA hl ht₀
      (fun _ h => ihf hC h) fun _ h => iha hC h
  | @cas m n C e maj ι η si ls ps is iid np tmaj brs nms tb hA hpe hpm hm hid hbr _ hlen _ _ ihm ihb =>
    rintro γ _ ⟨w, rfl, hσ⟩
    refine comp_cas hE HS HL hC hσ η si ls ps is iid np tmaj brs nms tb hA ht hm
      (fun l hl h0 => Bool.false_ne_true (hpm.symm.trans ((hX.pf _ _ _ _ hC.ctx hm hl).2 h0)))
      hid hbr hlen (ihm hC hm γ _ ⟨w, rfl, hσ⟩) fun c hCb htb => ?_
    have hsub := branch_subst (E := E) C η si c ls ps is (maj.subst C.s)
      (X.N.ctor η si.val c.val).order e
    have := ihb c hCb (T := wkF si c T) (by rw [hsub]; exact htb)
    rw [hsub] at this
    exact this
  | @fix m n C Ns i₀ f k ra Δ B lab prm tb hf hpf hprm hra hb ih =>
    rintro γ _ ⟨w, rfl, hσ⟩
    rw [den_types_eq hE HS hC.ctx ht (hf i₀) hσ.1]
    refine comp_fix hE HS HL.decl.fl hC hσ f k ra Δ B lab prm tb hf (fun i l hok hl h0 => ?_) hprm hra
      (fun i => (hb i).closed) (hX.wf _ _) (fun i hCi => ?_) i₀
    · exact Bool.false_ne_true ((hpf i).symm.trans
        ((hX.pf _ _ _ _ hok (Ctx.pi_applyBound hok (hf i)) hl).2 h0))
    · have hsub := fixBody_subst C lab prm f k Δ i
      have := ih i hCi (T := B i) (by rw [hsub]; exact Ctx.pi_applyBound hCi.ctx (hf i))
      rw [hsub] at this
      exact this
  | @recCall m n C v μ as tas hμ hp hdc _ iha =>
    rintro γ _ ⟨w, rfl, hσ⟩
    obtain ⟨l, hT⟩ := ht.regular
    exact comp_recCall hE HS hC hσ v μ hμ ht hT
      (fun h0 => Bool.false_ne_true (hp.symm.trans ((hX.pf _ _ _ _ hC.ctx ht hT).2 h0)))
      (hX.dc hC.ctx hdc γ hσ.1 hσ.2.1) fun a T' h => iha a hC h γ _ ⟨w, rfl, hσ⟩

theorem cxWF_nil : CxWF E (Cx.nil : Cx ζ L 0 0) :=
  ⟨.nil, fun v => Fin.elim0 v, fun _ hp => (List.not_mem_nil hp).elim, fun v => Fin.elim0 v⟩

/-- **The case of a closed term.** -/
theorem erG_closed (hE : EnvWF E) (HS : HeadSound E M H ν0) {X : Sys ζ L} (hX : SysOK E H ρ R X)
    (HL : HeadLaws E H S X.N X.A) {e T : Expr ζ 0 0} {tb : LBTerm} (h : ErG E X Cx.nil e tb)
    (ht : E[.nil] ⊢ e : T) :
    Comp S (M.decode (den E M H ν0 .nil T Fin.elim0)) (den E M H ν0 .nil e Fin.elim0) tb := by
  have hsub : e.subst (Cx.nil : Cx ζ L 0 0).s = e := Expr.subst_id e
  have h1 := erG_fundamental S hE HS hX HL h cxWF_nil (T := T) (hsub.symm ▸ ht)
  rw [hsub] at h1
  exact h1 Fin.elim0 List.nil ⟨Fin.elim0, rfl, trivial,
    fun _ hp => (List.not_mem_nil hp).elim, fun v => Fin.elim0 v⟩

end NaturalModel.E4.Gen
