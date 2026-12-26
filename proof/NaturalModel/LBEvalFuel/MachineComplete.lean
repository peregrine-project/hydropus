import NaturalModel.LBEvalFuel.MachineCompleteBase

/-!
# Completeness of the environment machine for `LBEval defaultFlags`

`lbEvalEnv_complete : closedn 0 t → bodiesClosedB lenv → LBEval defaultFlags lenv t v →
∃ n, lbEvalEnv n lenv t = some v`.

By strong induction on the size `N` of a derivation (`LBEvalN`, `EraseSim2/StepEval.lean`) of
three statements, proved in this order at each `N`:
* `AStmt N` (application): a derivation of size `N` of `s a ⇓ v`, where `s` and `a` evaluate to
  the read-backs of `wf` and `wa`, is found by `mapp wf wa` (uses `CStmt`, `FStmt` below `N`);
* `CStmt N` (evaluation in an environment): a derivation of size `N` of
  `substl (rbL env) t ⇓ v` is found by `mev env t` (uses `AStmt N` and `CStmt` below `N`);
* `FStmt N` (application spine): a derivation of size `N` of
  `mkApps (substl (rbL env) t) (rbL ws) ⇓ v` is found by `mev env t` followed by the
  applications to `ws` (uses `CStmt N`, `AStmt N`, `FStmt` below `N`); this is the premise of the
  rule `fix`, the unfolded body applied to the arguments of the fixpoint.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2

namespace NaturalModel.LBEvalFuel

def AStmt (lenv : GlobalDeclarations) (N : Nat) : Prop :=
  ∀ (wf wa : Val) (s a v : LBTerm), OK lenv wf → OK lenv wa →
    LBEval defaultFlags lenv s (rb wf) → LBEval defaultFlags lenv a (rb wa) →
    LBEvalN defaultFlags lenv (.app s a) v N → ∃ n w, mapp n lenv wf wa = some w ∧ rb w = v

def CStmt (lenv : GlobalDeclarations) (N : Nat) : Prop :=
  ∀ (env : List Val) (t v : LBTerm), (∀ w ∈ env, OK lenv w) → closedn env.length t = true →
    LBEvalN defaultFlags lenv (substl (rbL env) t) v N →
    ∃ n w, mev n lenv env t = some w ∧ rb w = v

def FStmt (lenv : GlobalDeclarations) (N : Nat) : Prop :=
  ∀ (ws env : List Val) (t v : LBTerm), (∀ w ∈ ws, OK lenv w) → (∀ w ∈ env, OK lenv w) →
    closedn env.length t = true →
    LBEvalN defaultFlags lenv (mkApps (substl (rbL env) t) (rbL ws)) v N →
    ∃ n w0 w, mev n lenv env t = some w0 ∧
      ws.foldlM (fun v w => mapp n lenv v w) w0 = some w ∧ rb w = v

theorem det {lenv : GlobalDeclarations} {t v1 v2 : LBTerm} (h1 : LBEval defaultFlags lenv t v1)
    (h2 : LBEval defaultFlags lenv t v2) : v1 = v2 :=
  EraseProof.Test.LBEval.deterministic h1 h2

theorem A_step {lenv : GlobalDeclarations} {N : Nat} (hC : ∀ M < N, CStmt lenv M)
    (hF : ∀ M < N, FStmt lenv M) : AStmt lenv N := by
  intro wf wa s a v hwf hwa hs ha h
  cases h with
  | box h1 h2 =>
    have e1 := det h1.toEval hs
    obtain rfl := rb_eq_box e1.symm
    exact ⟨1, .box, rfl, rfl⟩
  | beta h1 h2 h3 =>
    have e1 := det h1.toEval hs
    obtain ⟨b0, env', rfl, hb⟩ := rb_eq_lambda e1.symm
    have e2 := det h2.toEval ha
    subst e2 hb
    cases hwf with
    | lam hb0 henv =>
    have hts := allClosed_rbL henv
    have hva1 : AllClosed [rb wa] := by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hwa.closed
    have hsub := substl_substlAt hva1 (rbL env') b0 hts
    simp only [List.length_singleton] at hsub
    have eq : csubst (rb wa) 0 (substlAt 1 (rbL env') b0) = substl (rbL (wa :: env')) b0 := hsub
    rw [eq] at h3
    have h3' := h3
    obtain ⟨n, w, hw, rfl⟩ := hC _ (by omega) (wa :: env') b0 v (mem_ok_cons hwa henv)
      (by simpa using hb0) h3'
    exact ⟨n + 1, w, hw, rfl⟩
  | fix _ h1 h2 h4 h5 =>
    have e1 := det h1.toEval hs
    obtain ⟨defs, env', args, rfl, hm, hargs⟩ := rb_eq_fixApp e1.symm
    subst hm hargs
    have e2 := det h2.toEval ha
    subst e2
    obtain ⟨d, hd, hp, hfn⟩ := cunfoldFix_substlAtD h4
    subst hfn
    have hfe := fixEnv_ok hwf
    rw [fix_unfold_eq hwf] at h5
    obtain ⟨hD, hargsOK⟩ : closednD (env'.length + defs.length) defs = true ∧
        ∀ w ∈ args, OK lenv w := by
      cases hwf with
      | fix hD _ hargs _ _ => exact ⟨hD, hargs⟩
    have hbc : closedn (fixEnv defs env').length d.body = true := by
      have := closednD_get hD hd
      simpa [fixEnv, Nat.add_comm] using this
    have hws : ∀ w ∈ args ++ [wa], OK lenv w := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hargsOK w hw
      · simp only [List.mem_singleton] at hw; subst hw; exact hwa
    rw [← mkApps_append_single, ← rbL_snoc] at h5
    have h5' := h5
    obtain ⟨n, w0, w, hw0, hw, rfl⟩ := hF _ (by omega) (args ++ [wa]) _ _ v hws hfe hbc h5'
    refine ⟨n + 1, w, ?_, rfl⟩
    have hp' : d.principalArgIdx = args.length := by simpa [length_rbL] using hp
    simp only [mapp, hd, hp', ↓reduceIte, hw0]
    exact hw
  | fixValue _ h1 h2 h4 h5 =>
    have e1 := det h1.toEval hs
    obtain ⟨defs, env', args, rfl, hm, hargs⟩ := rb_eq_fixApp e1.symm
    subst hm hargs
    have e2 := det h2.toEval ha
    subst e2
    obtain ⟨d, hd, hp, -⟩ := cunfoldFix_substlAtD h4
    subst hp
    refine ⟨1, .fix defs _ env' (args ++ [wa]), ?_, rb_fix_snoc _ _ _ _ _⟩
    have hlt : args.length < d.principalArgIdx := by simpa [length_rbL] using h5
    have hne : d.principalArgIdx ≠ args.length := by omega
    simp [mapp, hd, hne, hlt]
  | fix' hg => simp [defaultFlags] at hg
  | construct _ hl h1 h4 h2 =>
    have e1 := det h1.toEval hs
    obtain ⟨args', rfl, hargs⟩ := rb_eq_ctorApp e1.symm
    subst hargs
    have e2 := det h2.toEval ha
    subst e2
    refine ⟨1, .ctor _ _ (args' ++ [wa]), ?_, rb_ctor_snoc _ _ _ _⟩
    have hlt := h4
    rw [length_rbL] at hlt
    simp [mapp, hl, hlt]
  | appCong h1 hc h2 =>
    have e1 := det h1.toEval hs
    subst e1
    have := rb_classify wf
    simp only [defaultFlags, ↓reduceIte] at hc
    rw [this] at hc
    cases hc
  | atom h => simp [lbAtom] at h

theorem C_step {lenv : GlobalDeclarations} (hcl : BodiesClosed lenv) {N : Nat}
    (hA : AStmt lenv N) (hC : ∀ M < N, CStmt lenv M) : CStmt lenv N := by
  intro env t v henv ht h
  have hts := allClosed_rbL henv
  cases t with
  | box =>
    rw [substl_eq_substlAt, substlAt_box] at h
    cases h with
    | atom _ => exact ⟨1, .box, rfl, rfl⟩
  | prim p =>
    rw [substl_eq_substlAt, substlAt_prim] at h
    cases h with
    | prim => exact ⟨1, .prim p, rfl, rfl⟩
    | atom ha => simp [lbAtom] at ha
  | bvar i =>
    have hi : i < env.length := by simpa [closedn] using ht
    cases hw : env[i]? with
    | none => simp at hw; omega
    | some w =>
      rw [substl_bvar _ i (rb w) hts (by simp [rbL_eq_map, hw])] at h
      have := (henv w (List.mem_of_getElem? hw)).final h.toEval
      exact ⟨1, w, by simp [mev, hw], this.symm⟩
  | fvar x =>
    rw [substl_eq_substlAt, substlAt_fvar] at h
    cases h with
    | atom ha => simp [lbAtom] at ha
  | lambda na b =>
    rw [substl_eq_substlAt, substlAt_lambda] at h
    cases h with
    | atom _ =>
      refine ⟨1, .lam na b env, rfl, ?_⟩
      rw [rb_lam, substl_eq_substlAt, substlAt_lambda]
  | fix defs idx =>
    rw [substl_eq_substlAt, substlAt_fix] at h
    cases h with
    | atom _ =>
      refine ⟨1, .fix defs idx env [], rfl, ?_⟩
      rw [rb_fix_nil, substl_eq_substlAt, substlAt_fix]
  | construct ind c args =>
    cases args with
    | nil =>
      rw [substl_eq_substlAt, substlAt_construct_nil] at h
      cases h with
      | atom ha =>
        simp only [lbAtom, defaultFlags, Bool.not_false, Bool.true_and] at ha
        exact ⟨1, .ctor ind c [], by simp [mev, ha], rfl⟩
    | cons x xs =>
      rw [substl_eq_substlAt, substlAt_construct] at h
      cases h with
      | atom ha => simp [lbAtom] at ha
  | const kn =>
    rw [substl_eq_substlAt, substlAt_const] at h
    cases h with
    | delta hl hb h1 =>
      obtain ⟨n, w, hw, rfl⟩ := hC _ (by omega) [] _ _ (by simp) (hcl _ _ _ hl hb) h1
      exact ⟨n + 1, w, by simp [mev, hl, hb, hw], rfl⟩
    | atom ha => simp [lbAtom] at ha
  | letIn na b0 b1 =>
    rw [substl_eq_substlAt, substlAt_letIn] at h
    simp only [closedn, Bool.and_eq_true] at ht
    cases h with
    | zeta h1 h2 =>
      obtain ⟨n1, w0, hw0, e0⟩ := hC _ (by omega) env b0 _ henv ht.1 h1
      subst e0
      have ok0 := ((mev_sound_all hcl n1).1 env b0 w0 henv ht.1 hw0).2
      have hv0 : AllClosed [rb w0] := by
        intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact ok0.closed
      have hsub := substl_substlAt hv0 (rbL env) b1 hts
      simp only [List.length_singleton] at hsub
      have eq : csubst (rb w0) 0 (substlAt (0 + 1) (rbL env) b1) = substl (rbL (w0 :: env)) b1 :=
        hsub
      rw [eq] at h2
      have h2' := h2
      obtain ⟨n2, w, hw, rfl⟩ := hC _ (by omega) (w0 :: env) b1 v (mem_ok_cons ok0 henv)
        (by simpa using ht.2) h2'
      refine ⟨n1 + n2 + 1, w, ?_, rfl⟩
      simp only [mev, mev_mono (by omega : n1 ≤ n1 + n2) hw0]
      exact mev_mono (by omega) hw
    | atom ha => simp [lbAtom] at ha
  | app f a =>
    rw [substl_eq_substlAt, substlAt_app] at h
    simp only [closedn, Bool.and_eq_true] at ht
    obtain ⟨F, n1, A, n2, hn1, hn2, h1, h2⟩ := evN_app_inv h
    obtain ⟨m1, wf, hwf, rfl⟩ := hC n1 hn1 env f _ henv ht.1 h1
    obtain ⟨m2, wa, hwa, rfl⟩ := hC n2 hn2 env a _ henv ht.2 h2
    have sf := (mev_sound_all hcl m1).1 env f wf henv ht.1 hwf
    have sa := (mev_sound_all hcl m2).1 env a wa henv ht.2 hwa
    obtain ⟨m3, w, hw, rfl⟩ := hA wf wa _ _ v sf.2 sa.2 sf.1 sa.1 h
    refine ⟨m1 + m2 + m3 + 1, w, ?_, rfl⟩
    simp only [mev, mev_mono (by omega : m1 ≤ m1 + m2 + m3) hwf,
      mev_mono (by omega : m2 ≤ m1 + m2 + m3) hwa]
    exact mapp_mono (by omega) hw
  | case ip discr brs =>
    obtain ⟨ind, pars⟩ := ip
    rw [substl_eq_substlAt, substlAt_case] at h
    simp only [closedn, Bool.and_eq_true] at ht
    cases h with
    | iota _ hd hc hb hl hl' hr =>
      obtain ⟨m1, wd, hwd, e⟩ := hC _ (by omega) env discr _ henv ht.1 hd
      obtain ⟨args', rfl, rfl⟩ := rb_eq_ctorApp e
      have okd := ((mev_sound_all hcl m1).1 env discr _ henv ht.1 hwd).2
      cases okd with
      | ctor hargs _ _ =>
      rw [List.getElem?_map] at hb
      obtain ⟨br0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      have hl'' : (args'.drop pars).length = br0.1.length := by simpa [length_rbL] using hl'
      have henv' : ∀ w ∈ (args'.drop pars).reverse ++ env, OK lenv w := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hargs w (List.mem_of_mem_drop (List.mem_reverse.mp hw))
        · exact henv w hw
      have hbc : closedn ((args'.drop pars).reverse ++ env).length br0.2 = true := by
        have := closednB_get' ht.2 hb0
        simp only [List.length_append, List.length_reverse]
        rw [hl'']
        simpa [Nat.add_comm] using this
      have hgs : AllClosed ((rbL args').drop pars).reverse := by
        intro x hx
        have hx' := List.mem_of_mem_drop (List.mem_reverse.mp hx)
        rw [rbL_eq_map] at hx'
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx'
        exact (hargs w hw).closed
      have hsub := substl_substlAt hgs (rbL env) br0.2 hts
      have hlen : ((rbL args').drop pars).reverse.length = br0.1.length := by
        simpa [length_rbL] using hl'
      rw [hlen] at hsub
      have this : rbL ((args'.drop pars).reverse ++ env) = ((rbL args').drop pars).reverse ++ rbL env := by
        simp [rbL_eq_map, List.map_reverse, List.map_drop]
      have eq : iotaRed pars (rbL args') (br0.1, substlAt (0 + br0.1.length) (rbL env) br0.2) =
          substl (rbL ((args'.drop pars).reverse ++ env)) br0.2 := by
        rw [this, ← hsub]
        simp [iotaRed]
      rw [eq] at hr
      have hr' := hr
      obtain ⟨m2, w, hw, rfl⟩ := hC _ (by omega) _ br0.2 v henv' hbc hr'
      refine ⟨m1 + m2 + 1, w, ?_, rfl⟩
      rw [length_rbL] at hl
      simp only [mev, mev_mono (by omega : m1 ≤ m1 + m2) hwd, ↓reduceIte, hc, hb0, hl, hl'',
        and_self]
      exact mev_mono (by omega) hw
    | iotaSing _ hd hi hbrs hr =>
      obtain ⟨m1, wd, hwd, e⟩ := hC _ (by omega) env discr _ henv ht.1 hd
      obtain rfl := rb_eq_box e
      cases brs with
      | nil => simp at hbrs
      | cons br brs' =>
        cases brs' with
        | cons => simp at hbrs
        | nil =>
          obtain ⟨ns, f⟩ := br
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hbrs
          obtain ⟨rfl, rfl⟩ := hbrs
          have hrep : ∀ w ∈ List.replicate ns.length Val.box ++ env, OK lenv w := by
            intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · rw [List.eq_of_mem_replicate hw]; exact OK.box
            · exact henv w hw
          have hfc : closedn (List.replicate ns.length Val.box ++ env).length f = true := by
            have := ht.2
            simp only [closednB, Bool.and_eq_true] at this
            simpa [Nat.add_comm] using this.1
          have hboxes : AllClosed (List.replicate ns.length LBTerm.box) := by
            intro x hx
            rw [List.eq_of_mem_replicate hx]
            rfl
          have hsub := substl_substlAt hboxes (rbL env) f hts
          simp only [List.length_replicate] at hsub
          have this : rbL (List.replicate ns.length Val.box ++ env) =
              List.replicate ns.length LBTerm.box ++ rbL env := by
            simp [rbL_eq_map, List.map_replicate, rb]
          have eq : substl (List.replicate ns.length LBTerm.box)
              (substlAt (0 + ns.length) (rbL env) f) =
              substl (rbL (List.replicate ns.length Val.box ++ env)) f := by
            rw [this, ← hsub, Nat.zero_add]
          rw [eq] at hr
          have hr' := hr
          obtain ⟨m2, w, hw, rfl⟩ := hC _ (by omega) _ f v hrep hfc hr'
          refine ⟨m1 + m2 + 1, w, ?_, rfl⟩
          simp only [mev, mev_mono (by omega : m1 ≤ m1 + m2) hwd, hi, ↓reduceIte]
          exact mev_mono (by omega) hw
    | atom ha => simp [lbAtom] at ha
  | proj p discr =>
    rw [substl_eq_substlAt, substlAt_proj] at h
    simp only [closedn] at ht
    cases h with
    | proj _ hd hc hl ha hr =>
      obtain ⟨m1, wd, hwd, e⟩ := hC _ (by omega) env discr _ henv ht hd
      obtain ⟨args', rfl, rfl⟩ := rb_eq_ctorApp e
      have okd := ((mev_sound_all hcl m1).1 env discr _ henv ht hwd).2
      cases okd with
      | ctor hargs _ _ =>
      rw [rbL_eq_map, List.getElem?_map] at ha
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp ha
      have hok : OK lenv w := hargs w (List.mem_of_getElem? hw)
      have := hok.final hr.toEval
      subst this
      refine ⟨m1 + 1, w, ?_, rfl⟩
      rw [length_rbL] at hl
      simp [mev, hwd, hc, hl, hw]
    | projProp _ hd hi =>
      obtain ⟨m1, wd, hwd, e⟩ := hC _ (by omega) env discr _ henv ht hd
      obtain rfl := rb_eq_box e
      exact ⟨m1 + 1, .box, by simp [mev, hwd, hi], rfl⟩
    | atom ha => simp [lbAtom] at ha

theorem F_step {lenv : GlobalDeclarations} (hcl : BodiesClosed lenv) {N : Nat}
    (hC : CStmt lenv N) (hA : AStmt lenv N) (hF : ∀ M < N, FStmt lenv M) : FStmt lenv N := by
  intro ws
  induction ws using List.reverseRecOn with
  | nil =>
    intro env t v _ henv ht h
    obtain ⟨n, w, hw, rfl⟩ := hC env t v henv ht (by simpa [rbL, mkApps] using h)
    exact ⟨n, w, w, hw, rfl, rfl⟩
  | append_singleton ws' w' _ =>
    intro env t v hws henv ht h
    rw [rbL_snoc, mkApps_append_single] at h
    obtain ⟨F, n1, A, n2, hn1, hn2, h1, h2⟩ := evN_app_inv h
    obtain ⟨m1, w0, wF, hw0, hfold, rfl⟩ :=
      hF n1 hn1 ws' env t F (fun x hx => hws x (List.mem_append_left _ hx)) henv ht h1
    have hw' : OK lenv w' := hws w' (by simp)
    have s0 := (mev_sound_all hcl m1).1 env t w0 henv ht hw0
    have hts := allClosed_rbL henv
    have hs0c : closedn 0 (substl (rbL env) t) = true :=
      closedn_substl _ _ 0 hts (by simpa [length_rbL] using ht)
    obtain ⟨eF, okF⟩ := foldl_sound (mev_sound_all hcl m1).2 ws' w0 _ wF s0.2 hs0c s0.1
      (fun x hx => hws x (List.mem_append_left _ hx)) hfold
    obtain ⟨m2, w, hw, rfl⟩ := hA wF w' _ _ v okF hw' eF hw'.self h
    refine ⟨m1 + m2, w0, w, mev_mono (by omega) hw0, ?_, rfl⟩
    rw [List.foldlM_append, foldl_mono_le (by omega) _ _ _ hfold]
    simp [mapp_mono (by omega : m2 ≤ m1 + m2) hw]

theorem machine_complete_all {lenv : GlobalDeclarations} (hcl : BodiesClosed lenv) :
    ∀ N, AStmt lenv N ∧ CStmt lenv N ∧ FStmt lenv N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hA : AStmt lenv N := A_step (fun M hM => (ih M hM).2.1) (fun M hM => (ih M hM).2.2)
    have hC : CStmt lenv N := C_step hcl hA (fun M hM => (ih M hM).2.1)
    exact ⟨hA, hC, F_step hcl hC hA (fun M hM => (ih M hM).2.2)⟩

/-- Completeness of the environment machine for `LBEval defaultFlags`, on closed terms in an
environment of closed bodies. -/
theorem lbEvalEnv_complete {lenv : GlobalDeclarations} {t v : LBTerm} (ht : closedn 0 t = true)
    (hb : bodiesClosedB lenv = true) (h : LBEval defaultFlags lenv t v) :
    ∃ n, lbEvalEnv n lenv t = some v := by
  obtain ⟨N, hN⟩ := lbevalN_of_lbeval rfl h
  obtain ⟨n, w, hw, rfl⟩ :=
    (machine_complete_all (bodiesClosed_of_B hb) N).2.1 [] t _ (by simp) ht hN
  exact ⟨n, by simp [lbEvalEnv, ht, hb, lbEvalM, hw]⟩

end NaturalModel.LBEvalFuel
