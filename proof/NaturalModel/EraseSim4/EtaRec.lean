import NaturalModel.EraseSim4.EtaCtorM

/-!
# η-expanded recursor spines at the λ□ level

A recursor spine with only the major missing (`Nat.rec z s` as a function): the pipeline's
`λ x. recLets minors (F x)` against the erasure (`erG`) of Metalean's recursor term (`lams` over parameters,
motives, minors and major around `recApps` over the minor variables) applied to the arguments.
`crt_recEtaR`: they are related at `pi (ind I pks) Bm`, from the relation of the left minors to the
right minor arguments and the typed fixpoint condition. The minors are related at the index of the
λ clause through `ots_recSpine` at the capped substitution relation `capS`.
-/

namespace NaturalModel.EraseSim4

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- The empty substitutions at indices up to `K`. -/
def capS (K : Nat) (k : Nat) (σl σr : List LBTerm) : Prop := k ≤ K ∧ σl = List.nil ∧ σr = List.nil

theorem capS_ok (K : Nat) : SubOK fl lenv (capS K) 0 0 where
  mono := fun ⟨h₁, h₂, h₃⟩ hk => ⟨by omega, h₂, h₃⟩
  left := fun ⟨_, h₂, _⟩ => by subst h₂; exact ⟨rfl, fun t ht => by simp at ht⟩
  right := fun ⟨_, _, h₃⟩ => by subst h₃; exact ⟨rfl, fun t ht => by simp at ht⟩

theorem substlK_bvar_add : ∀ (σ : List LBTerm) (K q : Nat), (∀ u ∈ σ, closedn 0 u = true) →
    q < σ.length → substlK K σ (.bvar (K + q)) = σ[q]!
  | [], _, _, _, h => by simp at h
  | u :: σ, K, 0, hσ, _ => by
    show substlK K σ (csubst u K (.bvar (K + 0))) = _
    simp only [Nat.add_zero, csubst, ite_true]
    rw [substlK_closed K σ u (TargetLift.closedn_mono u 0 K (hσ u List.mem_cons_self) (Nat.zero_le _))]
    rfl
  | u :: σ, K, q + 1, hσ, hq => by
    show substlK K σ (csubst u K (.bvar (K + (q + 1)))) = _
    have : csubst u K (LBTerm.bvar (K + (q + 1))) = .bvar (K + q) := by
      simp only [csubst]; rw [if_neg (by omega), if_pos (by omega)]; congr 1
    rw [this, substlK_bvar_add σ K q (fun x hx => hσ x (List.mem_cons_of_mem _ hx)) (by simp at hq; omega)]
    simp

theorem substlK_recApps0 (K : Nat) : ∀ (σ : List LBTerm) (es : List LBTerm) (b : LBTerm),
    (∀ u ∈ σ, closedn 0 u = true) →
    substlK K σ (recApps 0 es b) = recApps 0 (es.map (substlK K σ)) (substlK (K + es.length) σ b)
  | [], es, b, _ => by
    show recApps 0 es b = recApps 0 (es.map (fun x => x)) b
    rw [List.map_id']
  | u :: σ, es, b, hσ => by
    show substlK K σ (csubst u K (recApps 0 es b)) = _
    have hc := csubst_recApps (hσ u List.mem_cons_self) es 0 K b
    simp only [Nat.add_zero] at hc
    rw [hc, substlK_recApps0 K σ _ _ (fun x hx => hσ x (List.mem_cons_of_mem _ hx)), List.map_map,
      List.length_map]
    rfl

theorem csubst_appF_bvar {u F : LBTerm} {m : Nat} (hF : closedn m F = true) :
    csubst u m (LBTerm.app F (.bvar m)) = .app F u := by
  simp only [csubst, ite_true]
  rw [TargetSubst.csubst_closedn u F m m hF (Nat.le_refl _)]

/-- **An η-expanded recursor spine (major missing) against the applied recursor term** (closed,
λ□ level). -/
theorem crt_recEtaR (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {I : InductiveId} {pks : List TyC} {Bm : TyC} {F : LBTerm}
    (L : List (LBTerm × Erasure.RecMinor)) (As : List TyC) (hLA : L.length = As.length)
    (hn0 : 0 < L.length) (hF : closedn L.length F = true)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I pks) Bm) F F)
    (hLc : ∀ p ∈ L, closedn 0 p.1 = true)
    (d : Nat) (pargs margs : List LBTerm) (hd : pargs.length = d) (hm : margs.length = L.length)
    (hargs : ∀ a ∈ pargs ++ margs, closedn 0 a = true) (k0 : Nat)
    (hfld : ∀ (q : Nat) (a : LBTerm) (mi : Erasure.RecMinor) (b : LBTerm) (A : TyC),
      L[q]? = some (a, mi) → margs[q]? = some b → As[q]? = some A → CRT fl lenv T k0 A a b) :
    CRT fl lenv T k0 (.pi (.ind I pks) Bm)
      (.lambda .anon (recLets 0 L (.app F (.bvar L.length))))
      (mkApps (lams (d + (L.length + 1))
        (recApps 0 ((List.range L.length).map fun c => .bvar (L.length - c))
          (.app F (lbLift L.length 0 (.bvar 0))))) (pargs ++ margs)) := by
  intro i hi w hw
  set m := L.length with hmd
  set es : List LBTerm := (List.range m).map fun c => .bvar (m - c) with hes
  have hb : lbLift m 0 (LBTerm.bvar 0) = .bvar m := by simp [lbLift]
  rw [hb] at hw
  set Y := recApps 0 es (LBTerm.app F (.bvar m)) with hYd
  have hY : closedn (m + 1) Y = true := by
    have := closedn_recApps (m + 1) es 0 (LBTerm.app F (.bvar m))
      (fun e he => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
        have := List.mem_range.mp hc
        simp [closedn])
      (by
        simp only [closedn, Bool.and_eq_true, hes, List.length_map, List.length_range]
        exact ⟨TargetLift.closedn_mono F m _ hF (by omega), by simp⟩)
    simpa using this
  obtain ⟨i1, hi1, h1⟩ := lbevalN_dummyTele_app hcl hfl d (pargs ++ margs) (m + 1) Y w i hargs hY
    (by simp; omega) (by simp; omega) hw
  rw [List.drop_left' hd] at h1
  rw [lams_add Y m 1] at h1
  have hmc : ∀ a ∈ margs, closedn 0 a = true := fun a ha => hargs a (List.mem_append_right _ ha)
  rw [← hm] at h1
  obtain ⟨vs, i', hvl, hvs, hlast⟩ := lbevalN_mkApps_lams_argsN hcl hfl margs (lams 1 Y) w i1 hmc
    (by rw [hm, closedn_lams]; exact hY) (by intro h; rw [h] at hm; simp at hm; omega) h1
  have hvc : ∀ v ∈ vs, closedn 0 v = true := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨b, hb'⟩ : ∃ b, margs[q]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨v', n, hv', hev, -⟩ := hvs q b hb'
    rw [List.getElem?_eq_getElem hq] at hv'; cases hv'
    exact LBEval.closed hcl hfl hev.toEval (hmc b (List.mem_of_getElem? hb'))
  have hrevc : ∀ v ∈ vs.reverse, closedn 0 v = true := fun v hv => hvc v (List.mem_reverse.mp hv)
  rw [substl_lams', lams_lam_succ] at hlast
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda hlast
  have hsub : substlK 1 vs.reverse Y = recApps 0 vs (.app F (.bvar m)) := by
    rw [hYd, substlK_recApps0 1 vs.reverse es _ hrevc, substlK_app,
      substlK_closed _ vs.reverse F (TargetLift.closedn_mono F m _ hF (by simp [hes])),
      substlK_closed _ vs.reverse (.bvar m) (by simp [closedn, hes])]
    congr 1
    apply List.ext_getElem (by simp [hes, hvl, hm])
    intro c h1 h2
    simp only [hes, List.getElem_map, List.getElem_range]
    have hc : c < m := by simpa [hes] using h1
    rw [show m - c = 1 + (m - c - 1) by omega,
      substlK_bvar_add vs.reverse 1 (m - c - 1) hrevc (by simp [hvl, hm]; omega)]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_reverse (by simp [hvl, hm]; omega)]
    simp only [hvl, hm]
    rw [show m - 1 - (m - c - 1) = c by omega, List.getElem?_eq_getElem h2]
    rfl
  have hl0 : ∀ X : LBTerm, lams 0 X = X := fun X => rfl
  rw [hl0, hsub]
  refine ⟨_, lbeval_lambda_self _ _, ?_⟩
  have hcl1 : closedn 0 (LBTerm.lambda .anon (recLets 0 L (.app F (.bvar m)))) = true := by
    have := closedn_recLets 1 L 0 (LBTerm.app F (.bvar m))
      (fun p hp => TargetLift.closedn_mono _ 0 1 (hLc p hp) (by omega))
      (by simp only [closedn, Bool.and_eq_true]
          exact ⟨TargetLift.closedn_mono F m _ hF (by omega), by simp; omega⟩)
    simpa [closedn] using this
  have hcl2 : closedn 0 (LBTerm.lambda .anon (recApps 0 vs (.app F (.bvar m)))) = true := by
    have := closedn_recApps 1 vs 0 (LBTerm.app F (.bvar m))
      (fun e he => TargetLift.closedn_mono _ 0 1 (hvc e he) (by omega))
      (by simp only [closedn, Bool.and_eq_true]
          exact ⟨TargetLift.closedn_mono F m _ hF (by omega), by simp [hvl, hm]⟩)
    simpa [closedn] using this
  refine vrt_pi_intro ⟨hcl1, hcl2, .atom rfl, .atom rfl⟩ (hrz _ _)
    fun j hj va wa hcv hr i'' hi'' r hk => ?_
  have hk' := appK_lambda hk
  have hcR := csubst_recApps hcv.2.1 vs 0 0 (LBTerm.app F (.bvar m))
  simp only [Nat.add_zero, Nat.zero_add] at hcR
  rw [hcR, List.map_congr_left (fun x hx => TargetSubst.csubst_closedn wa x 0 0 (hvc x hx)
    (Nat.le_refl _)), List.map_id', hvl, hm, csubst_appF_bvar hF] at hk'
  have hS := capS_ok (fl := fl) (lenv := lenv) j
  have hrec := ots_recSpine (T := T) hcl hfl hS L vs As (by omega) (by omega)
    (fun q a mi e A hq he hA => by
      have hqv : q < vs.length := (List.getElem?_eq_some_iff.mp he).1
      obtain ⟨b, hb'⟩ : ∃ b, margs[q]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨v', n, hv', hev, hn⟩ := hvs q b hb'
      rw [he] at hv'; cases hv'
      have haC : closedn 0 a = true := hLc (a, mi) (List.mem_of_getElem? hq)
      refine ⟨haC, hvc e (List.mem_of_getElem? he), fun k σl σr ⟨hk, h₁, h₂⟩ => ?_⟩
      subst h₁ h₂
      show CRT fl lenv T k A a e
      exact crt_mono (crt_of_eval_right (hfld q a mi b A hq hb' hA) hev hev.toEval.idem (by omega))
        (by omega))
    (F := F) (F' := F) (maj := va) (m := wa)
    ⟨hcv.1, hcv.2.1, fun k σl σr ⟨hk, h₁, h₂⟩ => by
      subst h₁ h₂
      exact crt_of_vrt hcv.2.2.1 hcv.2.2.2 (vrt_mono hr hk)⟩ hfix
  have hc := hrec.2.2 j List.nil List.nil ⟨Nat.le_refl _, rfl, rfl⟩
  simp only [substl, List.foldl_nil] at hc
  rw [TargetLift.lbLift_closedn _ va 0 hcv.1, TargetLift.lbLift_closedn _ wa 0 hcv.2.1] at hc
  obtain ⟨u, hu, hru⟩ := hc i'' hi'' r hk'
  refine ⟨u, .beta (.atom rfl) hcv.2.2.1 ?_, hru⟩
  rw [csubst_recLets hcv.1 L 0 _ hLc, Nat.zero_add, csubst_appF_bvar hF]
  exact hu

variable {ζ : Metalean.Sigs}

theorem fin_mapM_some_inv_dep : ∀ {k : Nat} {α : Fin k → Type} (f : (i : Fin k) → Option (α i))
    (g : (i : Fin k) → α i), Fin.mapM (m := Option) f = some g → ∀ i, f i = some (g i)
  | 0, _, _, _, _, i => i.elim0
  | k + 1, α, f, g, h, i => by
    simp only [Fin.mapM] at h
    cases hf0 : f 0 with
    | none => rw [hf0] at h; cases h
    | some a =>
      rw [hf0] at h
      cases hr : Fin.mapM (m := Option) (fun i : Fin k => f i.succ) with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        have hg := Option.some.inj h
        have ih := fin_mapM_some_inv_dep (fun i : Fin k => f i.succ) r hr
        match i with
        | ⟨0, _⟩ => rw [← hg]; exact hf0
        | ⟨j + 1, hj⟩ =>
          rw [← hg]
          exact ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- `er` of Metalean's recursor term at one sort, no indices and identity field orders: `lams` over
parameters, motive, minors and major around `recApps` over the minor variables. -/
theorem erG_recrTerm (Ep₀ : ErParams ζ)
    (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm)
    {ℓ : Nat} {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Metalean.Level ℓ)
    (l : Metalean.Level ℓ) (mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = 0)
    (hid : ∀ t c, Metalean.Frontend.isIdentityOrder (mo t c)
      ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) = true)
    {t₀ : Metalean.Expr ζ ℓ 0} (h : Metalean.Frontend.recrTerm I η s ls l mo = .ok t₀) :
    erG (recEnc Ep₀ Fr) t₀ = lams (ι.nparams + 1 + Fin.sum ι.nctors + 1)
      (recApps 0 ((List.range (Fin.sum ι.nctors)).map fun c => .bvar (Fin.sum ι.nctors - c))
        (.app (recBody (Fin.sum ι.nctors) (Fr η s.val)) (lbLift (Fin.sum ι.nctors) 0 (.bvar 0)))) := by
  unfold Metalean.Frontend.recrTerm at h
  dsimp only at h
  generalize hc : Metalean.Frontend.leanCaseBinders I η ls mo (Fin.sum ι.nctors) _ = r at h
  rcases r with e | cs
  · cases h
  · simp only [bind, Except.bind] at h
    split at h
    · rename_i minsB hmins
      cases h
      have hmc : ∀ t c, minsB t c = Metalean.Expr.var (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve := by
        intro t c
        have h1 := fin_mapM_some_inv_dep _ minsB hmins t
        have h2 := fin_mapM_some_inv _ (minsB t) h1 c
        unfold Metalean.Frontend.wrapCase at h2
        simp only [hid t c, ite_true] at h2
        exact (Option.some.inj h2).symm
      rw [erG_ctxLam, Nat.sub_zero]
      show lams _ (recApps 0 (List.ofFn fun t => List.ofFn fun c => erG (recEnc Ep₀ Fr) (minsB t c)).flatten
        (.app (recBody (List.ofFn fun t => List.ofFn fun c => erG (recEnc Ep₀ Fr) (minsB t c)).flatten.length
          (Fr η s.val)) (lbLift (List.ofFn fun t => List.ofFn fun c => erG (recEnc Ep₀ Fr) (minsB t c)).flatten.length 0
            (erG (recEnc Ep₀ Fr) (Metalean.Expr.var (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve))))) = _
      have hflat : (List.ofFn fun t => List.ofFn fun c => erG (recEnc Ep₀ Fr) (minsB t c)).flatten =
          (List.range (Fin.sum ι.nctors)).map fun c => LBTerm.bvar (Fin.sum ι.nctors - c) := by
        rw [flatten_ofFn_one _ hns]
        apply List.ext_getElem (by
          simp only [List.length_ofFn, List.length_map, List.length_range]; exact (sum_one _ hns).symm)
        intro c h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        rw [hmc]
        show LBTerm.bvar _ = _
        have hres : ((Metalean.IndSig.RecrBinder.case (s := s) (⟨0, by omega⟩ : Fin ι.nsorts)
            ⟨c, by simpa using h1⟩).resolve).val = ι.nparams + ι.nsorts + c := by
          simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd,
            Fin.val_natAdd, Metalean.IndSig.motivesEnd]
          rw [encodeSigma_zero _ _ _ rfl]
        rw [hres]
        have hc : c < Fin.sum ι.nctors := by simpa using h2
        simp only [Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd, Metalean.IndSig.motivesEnd,
          hni, hns]
        congr 1; omega
      have hmaj : erG (recEnc Ep₀ Fr) (Metalean.Expr.var (ζ := ζ) (ℓ := ℓ)
          (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve) = .bvar 0 := by
        show LBTerm.bvar _ = _
        simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_last, Metalean.IndSig.recrEnd]
        congr 1; omega
      rw [hflat, hmaj, List.length_map, List.length_range]
      congr 1
      simp only [Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd, Metalean.IndSig.motivesEnd,
        hni, hns]
    · cases h

theorem csubst_recLets_open {u : LBTerm} (hu : closedn 0 u = true) :
    ∀ (L : List (LBTerm × Erasure.RecMinor)) (d K : Nat) (b : LBTerm),
      csubst u (K + d) (recLets d L b) =
        recLets d (L.map fun p => (csubst u K p.1, p.2)) (csubst u (K + d + L.length) b)
  | [], d, K, b => by simp [recLets]
  | (a, mi) :: L, d, K, b => by
    simp only [recLets, csubst, List.map_cons, List.length_cons]
    rw [TargetLift.csubst_lbLift hu d a K 0 (Nat.zero_le _),
      show K + d + 1 = K + (d + 1) by omega, csubst_recLets_open hu L (d + 1) K b,
      show K + (d + 1) + L.length = K + d + (L.length + 1) by omega]

theorem substlK_recLets_open (K : Nat) : ∀ (σ : List LBTerm) (L : List (LBTerm × Erasure.RecMinor))
    (b : LBTerm), (∀ u ∈ σ, closedn 0 u = true) →
    substlK K σ (recLets 0 L b) =
      recLets 0 (L.map fun p => (substlK K σ p.1, p.2)) (substlK (K + L.length) σ b)
  | [], L, b, _ => by
    show recLets 0 L b = recLets 0 (L.map fun p => (p.1, p.2)) b
    congr 1; simp
  | u :: σ, L, b, hσ => by
    show substlK K σ (csubst u K (recLets 0 L b)) = _
    have hc := csubst_recLets_open (hσ u List.mem_cons_self) L 0 K b
    simp only [Nat.add_zero] at hc
    rw [hc, substlK_recLets_open K σ _ _ (fun x hx => hσ x (List.mem_cons_of_mem _ hx)), List.map_map,
      List.length_map]
    rfl

variable {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}

theorem trM_recr_inv_eta {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {C : Name} {us : List Level} {as : List Expr} {t : Metalean.Expr ζ lps.length n}
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B C = some (.recr η s orders))
    (hlen : as.length < ι.recrEnd s)
    (h : TrM E B lps Γ Δ (mkAppN (.const C us) as.toArray) t) :
    ∃ (ls : Fin ι.nlevels → Metalean.Level lps.length) (l : Metalean.Level lps.length)
      (mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat) (t₀ : Metalean.Expr ζ lps.length 0)
      (as' : List (Metalean.Expr ζ lps.length n)),
      (∀ t c, (orders[t.val]?.bind (·[c.val]?)) = some (mo t c)) ∧
      Metalean.Frontend.recrTerm (E.get η).block η s ls l mo = .ok t₀ ∧
      t = t₀.wkClosed.appList as' ∧ as.length = as'.length ∧
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → TrM E B lps Γ Δ a a') := by
  rw [mkAppN_eq_foldl] at h
  generalize hm : as.foldl Expr.app (Expr.const C us) = m at h
  have hfn : m.getAppFn = .const C us := by rw [← hm, foldl_app_getAppFn]; rfl
  cases h with
  | bvar | fvar | sort | lam | forallE | letE | mdata | lit | projStruct | projProof =>
    cases hfn
  | const hc =>
    cases hfn
    rw [hB] at hc
    cases hc
  | app hns =>
    exact absurd ⟨C, us, _, hfn, hB, rfl⟩ hns
  | @special c us' _ _ _ as₂ as' b _ hb _ hl hargs hsat =>
    rw [mkAppN_eq_foldl] at hm
    obtain ⟨rfl, rfl, rfl⟩ := foldl_app_const_inj hm
    rw [hB] at hb
    cases hb
    cases hsat with
    | recrEta mo _ _ hmo _ hrt => exact ⟨_, _, mo, _, as', hmo, hrt, rfl, hl, hargs⟩
    | recrSat mo A rest minsT _ _ _ _ =>
      exfalso
      simp only [List.length_append, List.length_ofFn] at hl
      omega

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- **The η rule of the erasure on a recursor with only the major missing**, typed, over `Sb` (one sort, no
indices, identity field orders, at least one minor). -/
theorem ortSM_recEta (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {Ep₀ : ErParams ζ}
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    (hE : EpLift (recEnc Ep₀ Fr)) (hc : (recEnc Ep₀ Fr).Closed)
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
    {c : Name} {us : List Level} {ps ms mins : List Expr} {mins' : List LBTerm} {F : LBTerm}
    {minors : List Erasure.RecMinor}
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B c = some (.recr η s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = 0)
    (hps : ps.length = ι.nparams) (hms : ms.length = 1) (hmins : mins.length = Fin.sum ι.nctors)
    (hlen' : mins.length = mins'.length) (hlenm : minors.length = mins'.length) (hn0 : 0 < mins'.length)
    {I : InductiveId} {pks : List TyC} {Bm : TyC} {As : List TyC} (hAs : As.length = mins'.length)
    (ihm : ∀ (i : Nat) a a' (A : TyC), mins[i]? = some a → mins'[i]? = some a' → As[i]? = some A →
      ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta → OTS fl lenv T Sb nl n A a' (erG (recEnc Ep₀ Fr) ta))
    (hFr : Fr η s.val = F) (hF : closedn mins'.length F = true)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I pks) Bm) F F) {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (ps ++ ms ++ mins).toArray) t) :
    OTS fl lenv T Sb nl n (.pi (.ind I pks) Bm)
      (lams 1 (recLets 0 ((mins'.map (lbLift 1 0)).zip minors) (.app F (.bvar mins'.length))))
      (erG (recEnc Ep₀ Fr) t) := by
  set m := mins'.length with hmd
  have hsum : Fin.sum ι.nctors = m := by omega
  have hlt : (ps ++ ms ++ mins).length < ι.recrEnd s := by
    simp only [List.length_append, hps, hms, hmins, Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd,
      Metalean.IndSig.motivesEnd, hni, hns]; omega
  obtain ⟨ls, l, mo, t₀, asM, hmo, hct, rfl, hl, hargs⟩ := trM_recr_inv_eta hB hlt ht
  have he0 := erG_recrTerm Ep₀ Fr _ η s ls l mo hns hni (fun t c' => hord t c' _ (hmo t c')) hct
  rw [hFr, recBody, if_pos (by rw [hsum]; exact hF), hsum] at he0
  have hr : erG (recEnc Ep₀ Fr) (t₀.wkClosed.appList asM) =
      mkApps (lams ((ι.nparams + 1) + (m + 1))
        (recApps 0 ((List.range m).map fun c => .bvar (m - c)) (.app F (lbLift m 0 (.bvar 0)))))
        (asM.map (erG (recEnc Ep₀ Fr))) := by
    rw [erG_appList, erG_wkClosed hE hc, he0]
    congr 2
  have hY0 : closedn 0 (lams ((ι.nparams + 1) + (m + 1))
      (recApps 0 ((List.range m).map fun c => .bvar (m - c)) (.app F (lbLift m 0 (.bvar 0))))) = true := by
    rw [closedn_lams, Nat.zero_add]
    have := closedn_recApps (ι.nparams + 1 + (m + 1)) ((List.range m).map fun c => .bvar (m - c)) 0
      (.app F (lbLift m 0 (.bvar 0)))
      (fun e he => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        have := List.mem_range.mp hq
        simp [closedn]; omega)
      (by simp only [closedn, Bool.and_eq_true, List.length_map, List.length_range]
          exact ⟨TargetLift.closedn_mono F m _ hF (by omega), by simp [lbLift, closedn]⟩)
    simpa using this
  have hasl : asM.length = ι.nparams + 1 + m := by
    rw [← hl]; simp only [List.length_append, hps, hms]; omega
  have hO : ∀ (i : Nat) (a' : LBTerm) (A : TyC), mins'[i]? = some a' → As[i]? = some A →
      ∃ y, asM[ι.nparams + 1 + i]? = some y ∧ OTS fl lenv T Sb nl n A a' (erG (recEnc Ep₀ Fr) y) := by
    intro i a' A ha' hA
    have hi : i < mins.length := by rw [hlen']; exact (List.getElem?_eq_some_iff.mp ha').1
    obtain ⟨a, ha⟩ : ∃ a, mins[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
    have hpa : (ps ++ ms ++ mins)[ι.nparams + 1 + i]? = some a := by
      rw [List.getElem?_append_right (by simp [hps, hms])]
      simpa [hps, hms] using ha
    obtain ⟨y, hy⟩ : ∃ y, asM[ι.nparams + 1 + i]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨y, hy, ihm i a a' A ha ha' hA _ _ (hargs _ a y hpa hy)⟩
  have hcla : ∀ a' ∈ mins', closedn nl a' = true := by
    intro a' ha'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
    obtain ⟨A, hA⟩ : ∃ A, As[i]? = some A := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y, -, hOy⟩ := hO i _ A (List.getElem?_eq_getElem hi) hA
    exact hOy.1
  have hzl : ((mins'.map (lbLift 1 0)).zip minors).length = m := by simp [hlenm]; exact le_rfl
  refine ⟨?_, erG_closed hc _, fun k0 σl σr hσ => ?_⟩
  · rw [closedn_lams]
    have := closedn_recLets (nl + 1) ((mins'.map (lbLift 1 0)).zip minors) 0 (.app F (.bvar m))
      (fun p hp => by
        obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.of_mem_zip hp).1
        rw [← he]
        simpa [Nat.add_comm] using TargetLift.closedn_lbLift 1 a nl 0 (hcla a ha) (Nat.zero_le _))
      (by rw [hzl]; simp only [closedn, Bool.and_eq_true]
          exact ⟨TargetLift.closedn_mono F m _ hF (by omega), by simp⟩)
    simpa using this
  have cl := hS.closedL hσ
  have cr := hS.closedR hσ
  rw [hr, EraseSim2.substl_mkApps, substl_closed _ _ hY0, List.map_map, substl_lams',
    substlK_recLets_open 1 σl _ _ cl, hzl, substlK_closed _ σl (.app F (.bvar m))
      (by simp only [closedn, Bool.and_eq_true]; exact ⟨TargetLift.closedn_mono F m _ hF (by omega), by simp⟩)]
  have hLm : ((mins'.map (lbLift 1 0)).zip minors).map (fun p => (substlK 1 σl p.1, p.2)) =
      (mins'.map (substl σl)).zip minors := by
    rw [List.zip_map_left, List.zip_map_left, List.map_map]
    apply List.map_congr_left
    intro p hp
    have ha := (List.of_mem_zip hp).1
    simp only [Function.comp_apply, Prod.map]
    rw [substlK_lift 1 σl p.1 cl, TargetLift.lbLift_closedn 1 _ 0
      (inst_closed cl (hS.left hσ).1 (hcla p.1 ha))]
  rw [hLm]
  set L' := (mins'.map (substl σl)).zip minors with hL'
  have hL'l : L'.length = m := by simp [hL', hlenm]; exact le_rfl
  have hsplit : asM.map (substl σr ∘ erG (recEnc Ep₀ Fr)) =
      (asM.take (ι.nparams + 1)).map (substl σr ∘ erG (recEnc Ep₀ Fr)) ++
        (asM.drop (ι.nparams + 1)).map (substl σr ∘ erG (recEnc Ep₀ Fr)) := by
    rw [← List.map_append, List.take_append_drop]
  rw [hsplit]
  have := crt_recEtaR (fl := fl) (lenv := lenv) (T := T) hcl hfl hrz L' As (by omega) (by omega)
    (by rw [hL'l]; exact hF) (by exact hfix)
    (fun p hp => by
      obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      rw [← he]; exact inst_closed cl (hS.left hσ).1 (hcla a ha))
    (ι.nparams + 1) ((asM.take (ι.nparams + 1)).map (substl σr ∘ erG (recEnc Ep₀ Fr)))
      ((asM.drop (ι.nparams + 1)).map (substl σr ∘ erG (recEnc Ep₀ Fr)))
      (by rw [List.length_map, List.length_take]; omega) (by rw [List.length_map, List.length_drop, hL'l]; omega)
    (fun x hx => by
      rw [← List.map_append, List.take_append_drop] at hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact inst_closed cr (hS.right hσ).1 (erG_closed hc y)) k0
    (fun q a mi b A hq hb hA => by
      rw [hL', List.getElem?_zip_eq_some] at hq
      obtain ⟨ha, -⟩ := hq
      rw [List.getElem?_map] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.mp ha
      rw [List.getElem?_map, List.getElem?_drop] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨y, hy, hOy⟩ := hO q a₀ A ha₀ hA
      rw [hy] at hb₀; cases hb₀
      exact hOy.2.2 k0 σl σr hσ)
  rw [hL'l] at this
  simpa [lams_lam_succ, lams] using this

/-- **n-ary η** (λ□ level; first step of the `casesOn` η plan, C3): `λ⃗. F #⃗` against `λ⃗. W #⃗` at
`piN Ds B`, from `F` related to `W` there (both closed; the realizability overlay total). -/
theorem crt_etaAppN (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {B : TyC} :
    ∀ (Ds : List TyC) (F W : LBTerm) (k0 : Nat), closedn 0 F = true → closedn 0 W = true →
      CRT fl lenv T k0 (piN Ds B) F W →
      CRT fl lenv T k0 (piN Ds B) (lams Ds.length (mkApps F (boundVarsR Ds.length)))
        (lams Ds.length (mkApps W (boundVarsR Ds.length)))
  | List.nil, F, W, k0, _, _, h => by simpa [lams, boundVarsR, mkApps] using h
  | D :: Ds, F, W, k0, hF, hW, h => by
    have hsub : ∀ (X w : LBTerm), closedn 0 X = true →
        csubst w 0 (lams Ds.length (mkApps X (boundVarsR (Ds.length + 1)))) =
          lams Ds.length (mkApps (.app X w) (boundVarsR Ds.length)) := by
      intro X w hX
      rw [csubst_lams, Nat.zero_add, csubst_mkApps', csubst_boundVarsR,
        TargetSubst.csubst_closedn w X 0 Ds.length hX (Nat.zero_le _)]
      rfl
    have hclam : ∀ X : LBTerm, closedn 0 X = true →
        closedn 0 (lams (Ds.length + 1) (mkApps X (boundVarsR (Ds.length + 1)))) = true := by
      intro X hX
      rw [closedn_lams]
      refine cl_mkApps.mpr ⟨TargetLift.closedn_mono _ 0 _ hX (Nat.zero_le _), fun x hx => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hq
      simp [closedn]; try omega
    show CRT fl lenv T k0 (.pi D (piN Ds B)) (lams (Ds.length + 1) _) (lams (Ds.length + 1) _)
    refine crt_of_vrt (.atom rfl) (.atom rfl) (vrt_pi_intro ⟨hclam F hF, hclam W hW,
      .atom rfl, .atom rfl⟩ (hrz _ _) fun j hj va wa hcv hr i hi r' hk => ?_)
    have hk' := appK_lambda hk
    change LBEvalN fl lenv (csubst wa 0 (lams Ds.length (mkApps W (boundVarsR (Ds.length + 1))))) r' i at hk'
    rw [hsub W wa hW] at hk'
    have hca := crt_app hcl hfl hcv.1 hcv.2.1 (crt_mono h (show j ≤ k0 by omega))
      (crt_of_vrt hcv.2.2.1 hcv.2.2.2 hr)
    have hIH := crt_etaAppN hcl hfl hrz Ds (.app F va) (.app W wa) j
      (by simp [closedn, hF, hcv.1]) (by simp [closedn, hW, hcv.2.1]) hca
    obtain ⟨u, hu, hru⟩ := hIH i hi r' hk'
    refine ⟨u, .beta (.atom rfl) hcv.2.2.1 ?_, hru⟩
    change LBEval fl lenv (csubst va 0 (lams Ds.length (mkApps F (boundVarsR (Ds.length + 1))))) u
    rw [hsub F va hF]; exact hu

/-- **η on the left only** (values): `λ⃗. F #⃗` against `w` at `piN Ds B`, for `F` evaluating to a
value related to `w` (`F` closed; the realizability overlay total). The left side may take more
steps; the right side is unchanged, so the step index is preserved. -/
theorem vrt_etaL (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {B : TyC} :
    ∀ (Ds : List TyC) (ns : List BinderName) (F v w : LBTerm) (k : Nat), ns.length = Ds.length →
      closedn 0 F = true → LBEval fl lenv F v → VRT fl lenv T k (piN Ds B) v w →
      ∃ u, LBEval fl lenv (lamsN ns (mkApps F (boundVarsR ns.length))) u ∧
        VRT fl lenv T k (piN Ds B) u w
  | List.nil, List.nil, F, v, w, k, _, _, hv, h =>
    ⟨v, by simpa [lamsN, boundVarsR, mkApps] using hv, h⟩
  | List.nil, _ :: _, _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, List.nil, _, _, _, _, hl, _, _, _ => by simp at hl
  | D :: Ds, na :: ns, F, v, w, k, hl, hF, hv, h => by
    have hl' : ns.length = Ds.length := by simpa using hl
    have hsub : ∀ (wa : LBTerm), csubst wa 0 (lamsN ns (mkApps F (boundVarsR (ns.length + 1)))) =
          lamsN ns (mkApps (.app F wa) (boundVarsR ns.length)) := by
      intro wa
      rw [csubst_lamsN, Nat.zero_add, csubst_mkApps', csubst_boundVarsR,
        TargetSubst.csubst_closedn wa F 0 ns.length hF (Nat.zero_le _)]
      rfl
    have hclam : closedn 0 (lamsN (na :: ns) (mkApps F (boundVarsR (ns.length + 1)))) = true := by
      rw [closedn_lamsN]
      refine cl_mkApps.mpr ⟨TargetLift.closedn_mono _ 0 _ hF (Nat.zero_le _), fun x hx => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hq
      simp [closedn]; try omega
    obtain ⟨hcvw, H0⟩ := vrt_pi_inv (show VRT fl lenv T k (.pi D (piN Ds B)) v w from h)
    refine ⟨_, lbeval_lambda_self _ _, ?_⟩
    show VRT fl lenv T k (.pi D (piN Ds B)) (lamsN (na :: ns) _) w
    refine vrt_pi_intro ⟨hclam, hcvw.2.1, .atom rfl, hcvw.2.2.2⟩ (hrz _ _)
      fun j hj va wa hcv hr i hi r hk => ?_
    obtain ⟨u0, hu0, hr0⟩ := H0 j hj va wa hcv hr i hi r hk
    have hFa : LBEval fl lenv (.app F va) u0 :=
      lbeval_app_of_vals hv hcv.2.2.1 hcvw.2.2.1 hcv.2.2.1 hu0
    obtain ⟨u1, hu1, hr1⟩ := vrt_etaL hcl hfl hrz Ds ns (.app F va) u0 r (j - i) hl'
      (by simp [closedn, hF, hcv.1]) hFa hr0
    refine ⟨u1, .beta (.atom rfl) hcv.2.2.1 ?_, hr1⟩
    change LBEval fl lenv (csubst va 0 (lamsN ns (mkApps F (boundVarsR (ns.length + 1))))) u1
    rw [hsub va]; exact hu1

/-- `vrt_etaL` as terms: the left η-expansion of a term related to `W` is related to `W`. -/
theorem crt_etaL (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {B : TyC} (Ds : List TyC) (ns : List BinderName) {F W : LBTerm} {k : Nat}
    (hl : ns.length = Ds.length) (hF : closedn 0 F = true) (h : CRT fl lenv T k (piN Ds B) F W) :
    CRT fl lenv T k (piN Ds B) (lamsN ns (mkApps F (boundVarsR ns.length))) W := by
  intro i hi w hw
  obtain ⟨v, hv, hr⟩ := h i hi w hw
  exact vrt_etaL hcl hfl hrz Ds ns F v w (k - i) hl hF hv hr

theorem substlK_mkApps' (K : Nat) (σ : List LBTerm) :
    ∀ (f : LBTerm) (xs : List LBTerm), substlK K σ (mkApps f xs) = mkApps (substlK K σ f) (xs.map (substlK K σ))
  | _, List.nil => rfl
  | f, x :: xs => by
    show substlK K σ (mkApps (.app f x) xs) = _
    rw [substlK_mkApps' K σ (.app f x) xs, substlK_app]; rfl

/-- `crt_etaL` over an arbitrary substitution relation: an open term related at `piN Ds B` stays
related after the η-introduction of `Ds.length` binders on the left (the form of an alternative
that the erasure of a `casesOn` alternative η-introduces). -/
theorem ots_etaL (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat}
    (hS : SubOK fl lenv S nl nr) {B : TyC} (Ds : List TyC) (ns : List BinderName) {a b : LBTerm}
    (hl : ns.length = Ds.length) (h : OTS fl lenv T S nl nr (piN Ds B) a b) :
    OTS fl lenv T S nl nr (piN Ds B)
      (lamsN ns (mkApps (lbLift ns.length 0 a) (boundVarsR ns.length))) b := by
  refine ⟨?_, h.2.1, fun k σl σr hσ => ?_⟩
  · rw [closedn_lamsN]
    refine cl_mkApps.mpr ⟨?_, fun x hx => ?_⟩
    · simpa [Nat.add_comm] using TargetLift.closedn_lbLift ns.length a nl 0 h.1 (Nat.zero_le _)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hq
      simp [closedn]; omega
  have cl := hS.closedL hσ
  have hca : closedn 0 (substl σl a) = true := inst_closed cl (hS.left hσ).1 h.1
  rw [substl_lamsN, substlK_mkApps', substlK_lift _ σl a cl,
    substlK_boundVarsR ns.length (Nat.le_refl _) σl, TargetLift.lbLift_closedn ns.length _ 0 hca]
  exact crt_etaL hcl hfl hrz Ds ns hl hca (h.2.2 k σl σr hσ)

/-- The value part of `crt_recEtaR`: `λ. recLets L (F #m)` against `λ. recApps vs (F #m)` for
minor values `vs` related to the left minors at index `k`. -/
theorem vrt_recEtaV (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {I : InductiveId} {pks : List TyC} {Bm : TyC} {F : LBTerm}
    (L : List (LBTerm × Erasure.RecMinor)) (vs : List LBTerm) (As : List TyC)
    (hLA : L.length = As.length) (hvl : vs.length = L.length)
    (hn0 : 0 < L.length) (hF : closedn L.length F = true)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I pks) Bm) F F)
    (hLc : ∀ p ∈ L, closedn 0 p.1 = true) (hvc : ∀ v ∈ vs, closedn 0 v = true) (k : Nat)
    (hfld : ∀ (q : Nat) (a : LBTerm) (mi : Erasure.RecMinor) (e : LBTerm) (A : TyC),
      L[q]? = some (a, mi) → vs[q]? = some e → As[q]? = some A → CRT fl lenv T k A a e) :
    VRT fl lenv T k (.pi (.ind I pks) Bm)
      (.lambda .anon (recLets 0 L (.app F (.bvar L.length))))
      (.lambda .anon (recApps 0 vs (.app F (.bvar L.length)))) := by
  set m := L.length with hmd
  have hcl1 : closedn 0 (LBTerm.lambda .anon (recLets 0 L (.app F (.bvar m)))) = true := by
    have := closedn_recLets 1 L 0 (LBTerm.app F (.bvar m))
      (fun p hp => TargetLift.closedn_mono _ 0 1 (hLc p hp) (by omega))
      (by simp only [closedn, Bool.and_eq_true]
          exact ⟨TargetLift.closedn_mono F m _ hF (by omega), by simp [hmd]⟩)
    simpa [closedn] using this
  have hcl2 : closedn 0 (LBTerm.lambda .anon (recApps 0 vs (.app F (.bvar m)))) = true := by
    have := closedn_recApps 1 vs 0 (LBTerm.app F (.bvar m))
      (fun e he => TargetLift.closedn_mono _ 0 1 (hvc e he) (by omega))
      (by simp only [closedn, Bool.and_eq_true]
          exact ⟨TargetLift.closedn_mono F m _ hF (by omega), by simp [hvl]⟩)
    simpa [closedn] using this
  refine vrt_pi_intro ⟨hcl1, hcl2, .atom rfl, .atom rfl⟩ (hrz _ _)
    fun j hj va wa hcv hr i'' hi'' r hk => ?_
  have hk' := appK_lambda hk
  have hcR := csubst_recApps hcv.2.1 vs 0 0 (LBTerm.app F (.bvar m))
  simp only [Nat.add_zero, Nat.zero_add] at hcR
  rw [hcR, List.map_congr_left (fun x hx => TargetSubst.csubst_closedn wa x 0 0 (hvc x hx)
    (Nat.le_refl _)), List.map_id', hvl, csubst_appF_bvar hF] at hk'
  have hS := capS_ok (fl := fl) (lenv := lenv) j
  have hrec := ots_recSpine (T := T) hcl hfl hS L vs As (by omega) (by omega)
    (fun q a mi e A hq he hA => by
      have haC : closedn 0 a = true := hLc (a, mi) (List.mem_of_getElem? hq)
      refine ⟨haC, hvc e (List.mem_of_getElem? he), fun k' σl σr ⟨hk, h₁, h₂⟩ => ?_⟩
      subst h₁ h₂
      show CRT fl lenv T k' A a e
      exact crt_mono (hfld q a mi e A hq he hA) (by omega))
    (F := F) (F' := F) (maj := va) (m := wa)
    ⟨hcv.1, hcv.2.1, fun k σl σr ⟨hk, h₁, h₂⟩ => by
      subst h₁ h₂
      exact crt_of_vrt hcv.2.2.1 hcv.2.2.2 (vrt_mono hr hk)⟩ hfix
  have hc := hrec.2.2 j List.nil List.nil ⟨Nat.le_refl _, rfl, rfl⟩
  simp only [substl, List.foldl_nil] at hc
  rw [TargetLift.lbLift_closedn _ va 0 hcv.1, TargetLift.lbLift_closedn _ wa 0 hcv.2.1] at hc
  obtain ⟨u, hu, hru⟩ := hc i'' hi'' r hk'
  refine ⟨u, .beta (.atom rfl) hcv.2.2.1 ?_, hru⟩
  rw [csubst_recLets hcv.1 L 0 _ hLc, Nat.zero_add, csubst_appF_bvar hF]
  exact hu

/-- The bound variables `#r … #1` (missing minors under the major's binder). -/
def bvarsD (r : Nat) : List LBTerm := (List.range r).map fun q => .bvar (r - q)

theorem csubst_bvarsD (w : LBTerm) (r : Nat) :
    (bvarsD (r + 1)).map (csubst w (r + 1)) = w :: bvarsD r := by
  simp only [bvarsD, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [csubst]
  · apply List.map_congr_left
    intro q hq
    have := List.mem_range.mp hq
    simp only [Function.comp_apply, csubst]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1; omega

theorem csubst_appF_bvar_lt {u F : LBTerm} {M K : Nat} (hF : closedn M F = true) (h : M < K) :
    csubst u K (LBTerm.app F (.bvar M)) = .app F (.bvar M) := by
  simp only [csubst]
  rw [TargetSubst.csubst_closedn u F M K hF (by omega), if_neg (by omega), if_neg (by omega)]

theorem zip_bvarsD_csubst (w : LBTerm) (r : Nat) (mi : Erasure.RecMinor) (Mi : List Erasure.RecMinor) :
    ((bvarsD (r + 1)).zip (mi :: Mi)).map (fun p => (csubst w (r + 1) p.1, p.2)) =
      (w, mi) :: (bvarsD r).zip Mi := by
  have h : ((bvarsD (r + 1)).zip (mi :: Mi)).map (fun p => (csubst w (r + 1) p.1, p.2)) =
      ((bvarsD (r + 1)).map (csubst w (r + 1))).zip (mi :: Mi) := by
    rw [List.zip_map_left]; rfl
  rw [h, csubst_bvarsD]; rfl

/-- **η-expanded recursor spine with trailing minors and the major missing** (λ□ level, values):
the left `λ^(r+1). recLets (L ++ #⃗) (F #M)` against the right `λ^(r+1). recApps (vs ++ #⃗) (F #M)`,
at `piN Ds (.pi (.ind I pks) Bm)` for the skeletons `Ds` of the missing minors. -/
theorem vrt_recEtaN (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {I : InductiveId} {pks : List TyC} {Bm : TyC} {F : LBTerm}
    (As : List TyC) (hfix : ORT fl lenv T As.reverse (.pi (.ind I pks) Bm) F F)
    (hn0 : 0 < As.length) (hF : closedn As.length F = true) :
    ∀ (Ds : List TyC) (Mi : List Erasure.RecMinor) (L : List (LBTerm × Erasure.RecMinor))
      (vs : List LBTerm) (k : Nat), Mi.length = Ds.length → As.drop L.length = Ds →
      L.length + Ds.length = As.length → vs.length = L.length →
      (∀ p ∈ L, closedn 0 p.1 = true) → (∀ v ∈ vs, closedn 0 v = true) →
      (∀ (q : Nat) (a : LBTerm) (mi : Erasure.RecMinor) (e : LBTerm) (A : TyC),
        L[q]? = some (a, mi) → vs[q]? = some e → As[q]? = some A → CRT fl lenv T k A a e) →
      VRT fl lenv T k (piN Ds (.pi (.ind I pks) Bm))
        (lams (Ds.length + 1) (recLets 0 (L ++ (bvarsD Ds.length).zip Mi) (.app F (.bvar As.length))))
        (lams (Ds.length + 1) (recApps 0 (vs ++ bvarsD Ds.length) (.app F (.bvar As.length))))
  | List.nil, Mi, L, vs, k, hMi, _, hLD, hvl, hLc, hvc, hfld => by
    have hMi' : Mi = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hMi)
    subst hMi'
    have hLA : L.length = As.length := by simpa using hLD
    have h := vrt_recEtaV hcl hfl hrz L vs As hLA hvl (by omega) (by rw [hLA]; exact hF) hfix hLc hvc k hfld
    rw [hLA] at h
    simpa [bvarsD, piN, lams] using h
  | D :: Ds, List.nil, _, _, _, hMi, _, _, _, _, _, _ => by simp at hMi
  | D :: Ds, mi :: Mi, L, vs, k, hMi, hdrop, hLD, hvl, hLc, hvc, hfld => by
    simp only [List.length_cons]
    set r := Ds.length with hr
    set M := As.length with hM
    have hMi' : Mi.length = Ds.length := by simpa using hMi
    have hLD' : L.length + 1 + Ds.length = As.length := by simp at hLD; omega
    have hbd : ∀ e ∈ bvarsD (r + 1), closedn (r + 2) e = true := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      have := List.mem_range.mp hq
      simp [closedn]; omega
    have hbody : closedn (r + 2 + 0 + M) (LBTerm.app F (.bvar M)) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨TargetLift.closedn_mono F M _ hF (by omega), by simp⟩
    have hclL : closedn 0 (lams (r + 1 + 1) (recLets 0 (L ++ (bvarsD (r + 1)).zip (mi :: Mi))
        (.app F (.bvar M)))) = true := by
      rw [closedn_lams, Nat.zero_add]
      refine closedn_recLets (r + 2) _ 0 _ (fun p hp => ?_) ?_
      · rcases List.mem_append.mp hp with hp | hp
        · exact TargetLift.closedn_mono _ 0 _ (hLc p hp) (Nat.zero_le _)
        · exact hbd p.1 (List.of_mem_zip hp).1
      · have : (L ++ (bvarsD (r + 1)).zip (mi :: Mi)).length = M := by
          simp [bvarsD, hMi']; omega
        rw [this]; exact hbody
    have hclR : closedn 0 (lams (r + 1 + 1) (recApps 0 (vs ++ bvarsD (r + 1))
        (.app F (.bvar M)))) = true := by
      rw [closedn_lams, Nat.zero_add]
      refine closedn_recApps (r + 2) _ 0 _ (fun e he => ?_) ?_
      · rcases List.mem_append.mp he with he | he
        · exact TargetLift.closedn_mono _ 0 _ (hvc e he) (Nat.zero_le _)
        · exact hbd e he
      · have : (vs ++ bvarsD (r + 1)).length = M := by simp [bvarsD]; omega
        rw [this]; exact hbody
    show VRT fl lenv T k (.pi D (piN Ds (.pi (.ind I pks) Bm))) (lams (r + 1 + 1) _) (lams (r + 1 + 1) _)
    refine vrt_pi_intro ⟨hclL, hclR, .atom rfl, .atom rfl⟩ (hrz _ _)
      fun j hj va wa hcv hrel i hi r' hk => ?_
    rw [lams_succ] at hk
    have hk' := appK_lambda hk
    rw [csubst_lams, Nat.zero_add] at hk'
    have hcR := csubst_recApps hcv.2.1 (vs ++ bvarsD (r + 1)) 0 (r + 1) (LBTerm.app F (.bvar M))
    simp only [Nat.add_zero] at hcR
    rw [hcR, List.map_append, csubst_bvarsD,
      List.map_congr_left (fun x hx => TargetSubst.csubst_closedn wa x 0 (r + 1) (hvc x hx)
        (Nat.zero_le _)), List.map_id',
      csubst_appF_bvar_lt hF (by simp [bvarsD]; omega), List.append_cons, lams_succ] at hk'
    obtain ⟨rfl, rfl⟩ := lbevalN_lambda hk'
    have hdrop' : As.drop (L ++ [(va, mi)]).length = Ds := by
      rw [List.length_append, List.length_singleton, ← List.drop_drop, hdrop]; rfl
    have hAD : As[L.length]? = some D := by
      have := congrArg (·[0]?) hdrop
      simpa [List.getElem?_drop] using this
    have hIH := vrt_recEtaN hcl hfl hrz As hfix hn0 hF Ds Mi (L ++ [(va, mi)]) (vs ++ [wa]) j hMi'
      hdrop' (by simp; omega) (by simp [hvl])
      (fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · exact hLc p hp
        · simp at hp; subst hp; exact hcv.1)
      (fun v hv => by
        rcases List.mem_append.mp hv with hv | hv
        · exact hvc v hv
        · simp at hv; subst hv; exact hcv.2.1)
      (fun q a mi' e A hq he hA => by
        by_cases hql : q < L.length
        · rw [List.getElem?_append_left hql] at hq
          rw [List.getElem?_append_left (by omega)] at he
          exact crt_mono (hfld q a mi' e A hq he hA) (by omega)
        · have hq1 : q = L.length := by
            have := (List.getElem?_eq_some_iff.mp hq).1; simp at this; omega
          subst hq1
          simp at hq; rw [← hvl] at he; simp at he
          obtain ⟨rfl, -⟩ := hq
          subst he
          rw [hAD] at hA; cases hA
          exact crt_of_vrt hcv.2.2.1 hcv.2.2.2 hrel)
    refine ⟨_, .beta (.atom rfl) hcv.2.2.1 ?_, by rw [← lams_succ]; simpa [hr, hM] using hIH⟩
    have hcL := csubst_recLets_open hcv.1 (L ++ (bvarsD (r + 1)).zip (mi :: Mi)) 0 (r + 1)
      (LBTerm.app F (.bvar M))
    simp only [Nat.add_zero] at hcL
    change LBEval fl lenv (csubst va 0 (lams (r + 1) _)) _
    rw [csubst_lams, Nat.zero_add, hcL, List.map_append, zip_bvarsD_csubst,
      List.map_congr_left (fun p hp => by
        rw [TargetSubst.csubst_closedn va p.1 0 (r + 1) (hLc p hp) (Nat.zero_le _)]),
      List.map_id', csubst_appF_bvar_lt hF (by simp [bvarsD, hMi']; omega), List.append_cons,
      lams_succ]
    exact lbeval_lambda_self _ _

/-- **η-expanded recursor spine with trailing minors and the major missing against the applied
recursor term** (closed, λ□ level): the given minors `L` (possibly none), the missing ones bound by
the outer λs. -/
theorem crt_recEtaRN (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {I : InductiveId} {pks : List TyC} {Bm : TyC} {F : LBTerm}
    (L : List (LBTerm × Erasure.RecMinor)) (Mi : List Erasure.RecMinor) (As : List TyC)
    (hLA : L.length + Mi.length = As.length) (hn0 : 0 < As.length) (hF : closedn As.length F = true)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I pks) Bm) F F)
    (hLc : ∀ p ∈ L, closedn 0 p.1 = true)
    (d : Nat) (pargs margs : List LBTerm) (hd : pargs.length = d) (hm : margs.length = L.length)
    (hargs : ∀ a ∈ pargs ++ margs, closedn 0 a = true) (k0 : Nat)
    (hfld : ∀ (q : Nat) (a : LBTerm) (mi : Erasure.RecMinor) (b : LBTerm) (A : TyC),
      L[q]? = some (a, mi) → margs[q]? = some b → As[q]? = some A → CRT fl lenv T k0 A a b) :
    CRT fl lenv T k0 (piN (As.drop L.length) (.pi (.ind I pks) Bm))
      (lams (Mi.length + 1) (recLets 0 (L ++ (bvarsD Mi.length).zip Mi) (.app F (.bvar As.length))))
      (mkApps (lams (d + (As.length + 1))
        (recApps 0 ((List.range As.length).map fun c => .bvar (As.length - c))
          (.app F (lbLift As.length 0 (.bvar 0))))) (pargs ++ margs)) := by
  intro i hi w hw
  set M := As.length with hMd
  set m := L.length with hmd
  set r := Mi.length with hrd
  set es : List LBTerm := (List.range M).map fun c => .bvar (M - c) with hes
  have hb : lbLift M 0 (LBTerm.bvar 0) = .bvar M := by simp [lbLift]
  rw [hb] at hw
  set Y := recApps 0 es (LBTerm.app F (.bvar M)) with hYd
  have hY : closedn (M + 1) Y = true := by
    have := closedn_recApps (M + 1) es 0 (LBTerm.app F (.bvar M))
      (fun e he => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
        have := List.mem_range.mp hc
        simp [closedn])
      (by
        simp only [closedn, Bool.and_eq_true, hes, List.length_map, List.length_range]
        exact ⟨TargetLift.closedn_mono F M _ hF (by omega), by simp⟩)
    simpa using this
  obtain ⟨i1, hi1, h1⟩ := lbevalN_dummyTele_app hcl hfl d (pargs ++ margs) (M + 1) Y w i hargs hY
    (by simp; omega) (by simp; omega) hw
  rw [List.drop_left' hd] at h1
  rw [show M + 1 = m + (r + 1) by omega, lams_add Y m (r + 1)] at h1
  have hmc : ∀ a ∈ margs, closedn 0 a = true := fun a ha => hargs a (List.mem_append_right _ ha)
  rw [← hm] at h1
  obtain ⟨vs, i', hvl, hvs, hlast⟩ : ∃ (vs : List LBTerm) (i' : Nat), vs.length = margs.length ∧
      (∀ (q : Nat) (a : LBTerm), margs[q]? = some a → ∃ v n, vs[q]? = some v ∧ LBEvalN fl lenv a v n ∧
        n + i' < i1) ∧
      LBEvalN fl lenv (substl vs.reverse (lams (r + 1) Y)) w i' := by
    by_cases hm0 : margs = List.nil
    · subst hm0
      exact ⟨List.nil, i1, rfl, fun q a h => by simp at h, h1⟩
    · exact lbevalN_mkApps_lams_argsN hcl hfl margs (lams (r + 1) Y) w i1 hmc
        (by rw [hm, closedn_lams, show m + (r + 1) = M + 1 by omega]; exact hY) hm0 h1
  have hvc : ∀ v ∈ vs, closedn 0 v = true := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨b, hb'⟩ : ∃ b, margs[q]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨v', n, hv', hev, -⟩ := hvs q b hb'
    rw [List.getElem?_eq_getElem hq] at hv'; cases hv'
    exact LBEval.closed hcl hfl hev.toEval (hmc b (List.mem_of_getElem? hb'))
  have hrevc : ∀ v ∈ vs.reverse, closedn 0 v = true := fun v hv => hvc v (List.mem_reverse.mp hv)
  rw [substl_lams', lams_succ] at hlast
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda hlast
  have hsub : substlK (r + 1) vs.reverse Y = recApps 0 (vs ++ bvarsD r) (.app F (.bvar M)) := by
    rw [hYd, substlK_recApps0 (r + 1) vs.reverse es _ hrevc, substlK_app,
      substlK_closed _ vs.reverse F (TargetLift.closedn_mono F M _ hF (by simp [hes])),
      substlK_closed _ vs.reverse (.bvar M) (by simp [closedn, hes])]
    congr 1
    apply List.ext_getElem (by simp [hes, hvl, hm, bvarsD]; omega)
    intro c h1 h2
    simp only [hes, List.getElem_map, List.getElem_range]
    have hc : c < M := by simpa [hes] using h1
    by_cases hcm : c < m
    · rw [show M - c = (r + 1) + (M - c - (r + 1)) by omega,
        substlK_bvar_add vs.reverse (r + 1) (M - c - (r + 1)) hrevc (by simp [hvl, hm]; omega)]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_reverse (by simp [hvl, hm]; omega)]
      simp only [hvl, hm]
      rw [show m - 1 - (M - c - (r + 1)) = c by omega, List.getElem?_eq_getElem (by omega),
        List.getElem_append_left (by omega)]
      rfl
    · rw [substlK_closed _ vs.reverse (.bvar (M - c)) (by simp [closedn]; omega),
        List.getElem_append_right (by omega)]
      simp only [bvarsD, List.getElem_map, List.getElem_range, hvl, hm]
      congr 1; omega
  rw [hsub]
  have hDl : (As.drop m).length = r := by simp; omega
  have hV := vrt_recEtaN hcl hfl hrz As hfix (by omega) hF (As.drop m) Mi L vs (k0 - i)
    (by rw [hDl]) rfl (by rw [hDl]; omega) (by rw [hvl, hm]) hLc hvc
    (fun q a mi e A hq he hA => by
      have hqv : q < vs.length := (List.getElem?_eq_some_iff.mp he).1
      obtain ⟨b, hb'⟩ : ∃ b, margs[q]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨v', n, hv', hev, hn⟩ := hvs q b hb'
      rw [he] at hv'; cases hv'
      exact crt_mono (crt_of_eval_right (hfld q a mi b A hq hb' hA) hev hev.toEval.idem (by omega))
        (by omega))
  rw [hDl] at hV
  refine ⟨_, ?_, by rw [← lams_succ]; simpa using hV⟩
  rw [lams_succ]; exact lbeval_lambda_self _ _

/-- **η-expanded recursor spines with trailing minors and the major missing** over an arbitrary
substitution relation (Metalean level): the given minors `mins` (possibly none), the missing ones
`#r … #1` and the major `#0` bound by the `r + 1` outer λs. -/
theorem ortSM_recEtaN (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {Ep₀ : ErParams ζ}
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    (hE : EpLift (recEnc Ep₀ Fr)) (hc : (recEnc Ep₀ Fr).Closed)
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
    {c : Name} {us : List Level} {ps ms mins : List Expr} {mins' : List LBTerm} {F : LBTerm}
    {minors : List Erasure.RecMinor}
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B c = some (.recr η s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = 0)
    (hps : ps.length = ι.nparams) (hms : ms.length = 1)
    {I : InductiveId} {pks : List TyC} {Bm : TyC} {As : List TyC}
    (hAs : As.length = Fin.sum ι.nctors) (hlenm : minors.length = As.length)
    (hlen' : mins.length = mins'.length) (hle : mins'.length ≤ As.length) (hn0 : 0 < As.length)
    (ihm : ∀ (i : Nat) a a' (A : TyC), mins[i]? = some a → mins'[i]? = some a' → As[i]? = some A →
      ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta → OTS fl lenv T Sb nl n A a' (erG (recEnc Ep₀ Fr) ta))
    (hFr : Fr η s.val = F) (hF : closedn As.length F = true)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I pks) Bm) F F) {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (ps ++ ms ++ mins).toArray) t) :
    OTS fl lenv T Sb nl n (piN (As.drop mins'.length) (.pi (.ind I pks) Bm))
      (lams ((minors.drop mins'.length).length + 1)
        (recLets 0 ((mins'.map (lbLift ((minors.drop mins'.length).length + 1) 0)).zip minors ++
          (bvarsD (minors.drop mins'.length).length).zip (minors.drop mins'.length))
          (.app F (.bvar As.length))))
      (erG (recEnc Ep₀ Fr) t) := by
  set m := mins'.length with hmd
  set M := As.length with hMd
  set Mi := minors.drop m with hMid
  have hMil : Mi.length = M - m := by simp [hMid, hlenm]
  set r := Mi.length with hrd
  have hsum : Fin.sum ι.nctors = M := by omega
  have hlt : (ps ++ ms ++ mins).length < ι.recrEnd s := by
    simp only [List.length_append, hps, hms, Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd,
      Metalean.IndSig.motivesEnd, hni, hns]; omega
  obtain ⟨ls, l, mo, t₀, asM, hmo, hct, rfl, hl, hargs⟩ := trM_recr_inv_eta hB hlt ht
  have he0 := erG_recrTerm Ep₀ Fr _ η s ls l mo hns hni (fun t c' => hord t c' _ (hmo t c')) hct
  rw [hFr, recBody, if_pos (by rw [hsum]; exact hF), hsum] at he0
  have hr : erG (recEnc Ep₀ Fr) (t₀.wkClosed.appList asM) =
      mkApps (lams ((ι.nparams + 1) + (M + 1))
        (recApps 0 ((List.range M).map fun c => .bvar (M - c)) (.app F (lbLift M 0 (.bvar 0)))))
        (asM.map (erG (recEnc Ep₀ Fr))) := by
    rw [erG_appList, erG_wkClosed hE hc, he0]
    congr 2
  have hY0 : closedn 0 (lams ((ι.nparams + 1) + (M + 1))
      (recApps 0 ((List.range M).map fun c => .bvar (M - c)) (.app F (lbLift M 0 (.bvar 0))))) = true := by
    rw [closedn_lams, Nat.zero_add]
    have := closedn_recApps (ι.nparams + 1 + (M + 1)) ((List.range M).map fun c => .bvar (M - c)) 0
      (.app F (lbLift M 0 (.bvar 0)))
      (fun e he => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        have := List.mem_range.mp hq
        simp [closedn]; omega)
      (by simp only [closedn, Bool.and_eq_true, List.length_map, List.length_range]
          exact ⟨TargetLift.closedn_mono F M _ hF (by omega), by simp [lbLift, closedn]⟩)
    simpa using this
  have hasl : asM.length = ι.nparams + 1 + m := by
    rw [← hl]; simp only [List.length_append, hps, hms]; omega
  have hO : ∀ (i : Nat) (a' : LBTerm) (A : TyC), mins'[i]? = some a' → As[i]? = some A →
      ∃ y, asM[ι.nparams + 1 + i]? = some y ∧ OTS fl lenv T Sb nl n A a' (erG (recEnc Ep₀ Fr) y) := by
    intro i a' A ha' hA
    have hi : i < mins.length := by rw [hlen']; exact (List.getElem?_eq_some_iff.mp ha').1
    obtain ⟨a, ha⟩ : ∃ a, mins[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
    have hpa : (ps ++ ms ++ mins)[ι.nparams + 1 + i]? = some a := by
      rw [List.getElem?_append_right (by simp [hps, hms])]
      simpa [hps, hms] using ha
    obtain ⟨y, hy⟩ : ∃ y, asM[ι.nparams + 1 + i]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨y, hy, ihm i a a' A ha ha' hA _ _ (hargs _ a y hpa hy)⟩
  have hcla : ∀ a' ∈ mins', closedn nl a' = true := by
    intro a' ha'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
    obtain ⟨A, hA⟩ : ∃ A, As[i]? = some A := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y, -, hOy⟩ := hO i _ A (List.getElem?_eq_getElem hi) hA
    exact hOy.1
  have hzl : ((mins'.map (lbLift (r + 1) 0)).zip minors).length = m := by simp [hlenm]; omega
  have hbz : ∀ p ∈ (bvarsD r).zip Mi, ∀ K, r < K → closedn K p.1 = true := by
    intro p hp K hK
    obtain ⟨q, hq, he⟩ := List.mem_map.mp (List.of_mem_zip hp).1
    have := List.mem_range.mp hq
    rw [← he]; simp [closedn]; omega
  have hLl : ((mins'.map (lbLift (r + 1) 0)).zip minors ++ (bvarsD r).zip Mi).length = M := by
    rw [List.length_append, hzl]; simp [bvarsD, hMil]; omega
  have hbody : ∀ K, M < K → closedn K (LBTerm.app F (.bvar M)) = true := by
    intro K hK; simp only [closedn, Bool.and_eq_true]
    exact ⟨TargetLift.closedn_mono F M _ hF (by omega), by simp; omega⟩
  refine ⟨?_, erG_closed hc _, fun k0 σl σr hσ => ?_⟩
  · rw [closedn_lams]
    have := closedn_recLets (nl + (r + 1)) ((mins'.map (lbLift (r + 1) 0)).zip minors ++ (bvarsD r).zip Mi)
      0 (.app F (.bvar M))
      (fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.of_mem_zip hp).1
          rw [← he]
          simpa [Nat.add_comm] using TargetLift.closedn_lbLift (r + 1) a nl 0 (hcla a ha) (Nat.zero_le _)
        · exact hbz p hp _ (by omega))
      (by rw [hLl]; exact hbody _ (by omega))
    simpa using this
  have cl := hS.closedL hσ
  have cr := hS.closedR hσ
  rw [hr, EraseSim2.substl_mkApps, substl_closed _ _ hY0, List.map_map, substl_lams',
    substlK_recLets_open (r + 1) σl _ _ cl, hLl,
    substlK_closed _ σl (.app F (.bvar M)) (hbody _ (by omega))]
  have hLm : ((mins'.map (lbLift (r + 1) 0)).zip minors ++ (bvarsD r).zip Mi).map
      (fun p => (substlK (r + 1) σl p.1, p.2)) =
      (mins'.map (substl σl)).zip minors ++ (bvarsD r).zip Mi := by
    rw [List.map_append]
    congr 1
    · rw [List.zip_map_left, List.zip_map_left, List.map_map]
      apply List.map_congr_left
      intro p hp
      have ha := (List.of_mem_zip hp).1
      simp only [Function.comp_apply, Prod.map]
      rw [substlK_lift (r + 1) σl p.1 cl, TargetLift.lbLift_closedn (r + 1) _ 0
        (inst_closed cl (hS.left hσ).1 (hcla p.1 ha))]
    · conv => rhs; rw [← List.map_id ((bvarsD r).zip Mi)]
      apply List.map_congr_left
      intro p hp
      rw [substlK_closed _ σl p.1 (hbz p hp _ (by omega))]
      rfl
  rw [hLm]
  set L' := (mins'.map (substl σl)).zip minors with hL'
  have hL'l : L'.length = m := by simp [hL', hlenm]; omega
  have hsplit : asM.map (substl σr ∘ erG (recEnc Ep₀ Fr)) =
      (asM.take (ι.nparams + 1)).map (substl σr ∘ erG (recEnc Ep₀ Fr)) ++
        (asM.drop (ι.nparams + 1)).map (substl σr ∘ erG (recEnc Ep₀ Fr)) := by
    rw [← List.map_append, List.take_append_drop]
  rw [hsplit]
  have hMiL : L'.length + Mi.length = M := by rw [hL'l]; omega
  have := crt_recEtaRN (fl := fl) (lenv := lenv) (T := T) hcl hfl hrz L' Mi As hMiL (by omega)
    hF hfix
    (fun p hp => by
      obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      rw [← he]; exact inst_closed cl (hS.left hσ).1 (hcla a ha))
    (ι.nparams + 1) ((asM.take (ι.nparams + 1)).map (substl σr ∘ erG (recEnc Ep₀ Fr)))
      ((asM.drop (ι.nparams + 1)).map (substl σr ∘ erG (recEnc Ep₀ Fr)))
      (by rw [List.length_map, List.length_take]; omega)
      (by rw [List.length_map, List.length_drop, hL'l]; omega)
    (fun x hx => by
      rw [← List.map_append, List.take_append_drop] at hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact inst_closed cr (hS.right hσ).1 (erG_closed hc y)) k0
    (fun q a mi b A hq hb hA => by
      rw [hL', List.getElem?_zip_eq_some] at hq
      obtain ⟨ha, -⟩ := hq
      rw [List.getElem?_map] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.mp ha
      rw [List.getElem?_map, List.getElem?_drop] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨y, hy, hOy⟩ := hO q a₀ A ha₀ hA
      rw [hy] at hb₀; cases hb₀
      exact hOy.2.2 k0 σl σr hσ)
  rw [hL'l] at this
  simpa [lams_lam_succ, lams] using this

end NaturalModel.EraseSim4
