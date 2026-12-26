import LcnfProof.PassBN.FixCode

/-!
#Application of a fixpoint closure (`ApplyV.cfix`), from the code of its global

The global `f` of definition `idx` of a block binds its parameters (the captured variables `qs`
and the argument `x`), runs the prelude `fixVals` (variable `base1 + i` holds the `pap` of the
global of fixpoint `|mfix| - 1 - i`, i.e. the value of index `i` of `fixEnv mfix ρ`), and runs
the compiled body in `ys ++ liftEnv …` (`fixEnv_rel`). `app_cfix_code`: under `FixCode`, the
simulation of the body (induction hypothesis) and of the application of its value (induction
hypothesis), or, for a `λ` body, the simulation of the body of the `λ` (induction hypothesis),
the application of `pap f us` evaluates as `ApplyV.cfix`.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

/-! ## `fixEnv` -/

theorem fixEnv_length (mfix : List (@FixDef LBTerm)) (ρ : List EVal) :
    (fixEnv mfix ρ).length = mfix.length + ρ.length := by
  simp [fixEnv]

theorem fixEnv_getElem?_lt {mfix : List (@FixDef LBTerm)} {ρ : List EVal} {i : Nat}
    (h : i < mfix.length) : (fixEnv mfix ρ)[i]? = some (.cfix ρ mfix (mfix.length - 1 - i)) := by
  simp only [fixEnv]
  rw [List.getElem?_append_left (by simpa using h)]
  simp [List.getElem?_reverse, h]

theorem fixEnv_getElem?_ge {mfix : List (@FixDef LBTerm)} {ρ : List EVal} {i : Nat}
    (h : mfix.length ≤ i) : (fixEnv mfix ρ)[i]? = ρ[i - mfix.length]? := by
  simp only [fixEnv]
  rw [List.getElem?_append_right (by simpa using h)]
  simp

/-! ## Calls -/

/-- The application of `pap f us` to one argument, when `f` has the captured variables and the
argument as parameters. -/
theorem applyVal_pap_decl {f : Name} {ps : List FVarId} {x : FVarId} {body : Code .impure}
    {us : List IVal} {wa w : IVal} {m : Nat}
    (hdecl : P.decl? f = some (mkDecl f (ps ++ [x]) body)) (hul : us.length = ps.length)
    (h : Impure.evalCode P m (Impure.bindParams [] (ps ++ [x]) (us ++ [wa])) body = .ok w) :
    Impure.applyVal P (m + 3) (.pap f us) [wa] = .ok w := by
  have har : P.arity? f = some (ps.length + 1) := by
    simp [IProg.arity?, hdecl, mkDecl_params_size]
  have hcall : Impure.callDecl P (m + 2) f (us ++ [wa]) = .ok w := by
    simp only [Impure.callDecl, hdecl]
    rw [declParams_mkDecl]
    simp only [mkDecl, List.size_toArray, List.length_map, List.length_append, List.length_cons,
      List.length_nil, hul, beq_self_eq_true, ite_true]
    exact evalCode_mono h (by omega)
  simp only [Impure.applyVal, har, List.length_append, List.length_cons, List.length_nil, hul,
    Nat.lt_irrefl, ite_false, List.take_length, List.drop_length]
  rw [show ps.length + (0 + 1) = (us ++ [wa]).length by simp [hul]]
  rw [List.take_length, List.drop_length, hcall]
  rfl

/-! ## The environment of the body -/

/-- The parameters of a fixpoint global bound to the captured values and the argument. -/
theorem fix_params {base F : Nat} {us : List IVal} {wa : IVal} (hul : us.length = F) :
    let qs := (List.range F).map (fun j => pbVar (base + j))
    let x := pbVar (base + F)
    let σf := Impure.bindParams [] (qs ++ [x]) (us ++ [wa])
    qs.mapM (IEnv.find? σf) = some us ∧ IEnv.find? σf x = some wa ∧
      FreshFrom (base + F + 1) σf ∧ IEnv.find? σf deadVar = none ∧
      (∀ j (hj : j < qs.length), IEnv.find? σf qs[j] = us[j]?) := by
  intro qs x σf
  have hql : qs.length = F := by simp [qs]
  have hnd : qs.Nodup := by
    show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_map]
    exact List.nodup_range.imp fun hne e => hne (by have := pbVar_inj.mp e; omega)
  have hx : x ∉ qs := by
    simp only [qs, x, List.mem_map, List.mem_range, not_exists, not_and]
    intro i hi e; have := pbVar_inj.mp e; omega
  have hσf : σf = (x, wa) :: (qs.zip us).reverse := by
    simp [σf, Impure.bindParams, List.zip_append (show qs.length = us.length by omega)]
  have hkeys : ∀ p ∈ σf, ∃ m, p.1 = pbVar m ∧ m < base + F + 1 := by
    intro p hp
    rw [hσf] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨base + F, rfl, by omega⟩
    · have := (List.of_mem_zip (List.mem_reverse.mp hp)).1
      simp only [qs, List.mem_map, List.mem_range] at this
      obtain ⟨j, hj, e⟩ := this
      exact ⟨base + j, e.symm, by omega⟩
  have hps : ∀ j (hj : j < qs.length), IEnv.find? σf qs[j] = us[j]? := by
    intro j hj
    have hxne : x ≠ qs[j] := fun e => hx (e ▸ List.getElem_mem hj)
    rw [hσf, IEnv.find?_cons_ne hxne]
    exact find?_zip_reverse hnd (by omega) j hj
  refine ⟨mapM_find?_of_getElem (by omega) hps, by rw [hσf]; exact IEnv.find?_cons_self, ?_, ?_, hps⟩
  · intro m hm
    apply IEnv.find?_eq_none
    intro p hp e
    obtain ⟨m', h1', h2'⟩ := hkeys p hp
    rw [h1'] at e; have := pbVar_inj.mp e; omega
  · apply IEnv.find?_eq_none
    intro p hp e
    obtain ⟨m', h1', _⟩ := hkeys p hp
    rw [h1'] at e; exact pbVar_ne_deadVar m' e

/-- The environment of the body of a fixpoint global, after the prelude, is related to
`fixEnv mfix ρ` along `ys ++ liftEnv …`, and the free indices of the body are live there. -/
theorem fixEnv_rel {ρ : List EVal} {mfix : List (@FixDef LBTerm)} {d : @FixDef LBTerm}
    {idx : Nat} {fs : List Name} {us : List IVal} {wa : IVal} {base : Nat}
    (hocc : ∀ k, occD (k + mfix.length) mfix = true → k < ρ.length)
    (hd : mfix[idx]? = some d) (hfl : fs.length = mfix.length)
    (hO : ∀ j < fs.length, O (fs.getD j .anonymous) = some (.fix ρ.length mfix j))
    (hus : List.Forall₂ (W lenv O) ((freeAboveD ρ.length mfix.length mfix).map (envAt ρ)) us) :
    let F := (freeAboveD ρ.length mfix.length mfix).length
    let qs := (List.range F).map (fun j => pbVar (base + j))
    let x := pbVar (base + F)
    let σf := Impure.bindParams [] (qs ++ [x]) (us ++ [wa])
    let Γ' := (List.range fs.length).map (fun j => pbVar (base + F + 1 + j)) ++
      liftEnv ρ.length (freeAboveD ρ.length mfix.length mfix) qs
    let σ'' := fixBinds fs us (base + F + 1) 0 fs.length ++ σf
    EnvRel lenv O (fixEnv mfix ρ) Γ' σ'' ∧ ScopedIn Γ' d.body ∧
      FreshFrom (base + F + 1 + fs.length) σ'' ∧ IEnv.find? σ'' deadVar = none ∧
      IEnv.find? σ'' x = some wa := by
  intro F qs x σf Γ' σ''
  have hul : us.length = F := by rw [← forall2_length hus]; simp [F]
  obtain ⟨hqs, hx, hfrf, hdf, hps⟩ := fix_params (base := base) (wa := wa) hul
  have hql : qs.length = F := by simp [qs]
  have hdom := fixBinds_domIn fs us (base + F + 1) 0 fs.length
  have hfind : ∀ {y w}, IEnv.find? σf y = some w → IEnv.find? σ'' y = some w :=
    fun h => find?_append_of_fresh hdom hfrf h
  refine ⟨⟨by simp [Γ', fixEnv_length, liftEnv, hfl], fun i y hi hy => ?_⟩, fun i hi => ?_,
    hfrf.append hdom (by omega), find?_deadVar_append hdom hdf, hfind hx⟩
  · by_cases hlt : i < fs.length
    · have hy : y = pbVar (base + F + 1 + i) := by
        simp only [Γ'] at hi
        rw [List.getElem?_append_left (by simpa using hlt)] at hi
        simp [hlt] at hi; exact hi.symm
      subst hy
      refine ⟨_, .pap (fs.getD (fs.length - 1 - (0 + i)) .anonymous) us,
        fixEnv_getElem?_lt (by omega), ?_, ?_⟩
      · rw [IEnv.find?_append, fixBinds_find? fs us _ 0 _ i hlt]; rfl
      · have := (hO (fs.length - 1 - (0 + i)) (by omega))
        have e : fs.length - 1 - (0 + i) = mfix.length - 1 - i := by omega
        rw [e] at this ⊢
        exact W.cfix this hus
    · simp only [Γ'] at hi
      rw [List.getElem?_append_right (by simp; omega)] at hi
      simp only [List.length_map, List.length_range] at hi
      obtain ⟨hin, j, hfj, hpj⟩ := liftEnv_getElem? hi hy
      have hjp : j < qs.length := (List.getElem?_eq_some_iff.mp hpj).1
      obtain ⟨w, hw, hW⟩ := forall2_getElem? (i := j) (a := envAt ρ (i - fs.length)) hus
        (by simp [hfj])
      refine ⟨envAt ρ (i - fs.length), w, ?_, ?_, hW⟩
      · rw [fixEnv_getElem?_ge (by omega), ← hfl]
        simp [envAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]
      · have := hps j hjp
        rw [(List.getElem?_eq_some_iff.mp hpj).2] at this
        exact hfind (by rw [this, hw])
  · by_cases hlt : i < fs.length
    · refine ⟨pbVar (base + F + 1 + i), ?_, pbVar_ne_deadVar _⟩
      simp only [Γ']
      rw [List.getElem?_append_left (by simpa using hlt)]
      simp [hlt]
    · have hm : occD (i - fs.length + mfix.length) mfix = true := by
        rw [← hfl, Nat.sub_add_cancel (by omega)]
        exact occD_of_getElem? hd hi
      have hin := hocc _ hm
      have hmem : i - fs.length ∈ freeAboveD ρ.length mfix.length mfix := by
        simp only [freeAboveD, List.mem_filter, List.mem_range]; exact ⟨hin, hm⟩
      obtain ⟨j, _, y, hy, hl⟩ := liftEnv_getElem?_of_mem hin hmem hql
      have hyq : y ∈ qs := List.mem_of_getElem? hy
      simp only [qs, List.mem_map] at hyq
      obtain ⟨j', _, rfl⟩ := hyq
      refine ⟨pbVar (base + j'), ?_, pbVar_ne_deadVar _⟩
      simp only [Γ']
      rw [List.getElem?_append_right (by simp; omega)]
      simpa using hl

/-! ## Application of a fixpoint closure -/

/-- **Application of a fixpoint closure** from the code of its global. `ihb`: the simulation of
the body of definition `idx` in `fixEnv mfix ρ`; `iha`: the simulation of the application of its
value; `ihl`: for a `λ` body, the simulation of the body of the `λ` (the global enters the `λ`
directly). -/
theorem app_cfix_code (H : CodeHyp lenv P) {R : List Kername} {ρ : List EVal}
    {mfix : List (@FixDef LBTerm)} {idx : Nat} {d : @FixDef LBTerm} {vfn va v : EVal}
    (HX : ∀ f n mfix i, O f = some (.fix n mfix i) → FixCode lenv P O R f n mfix i)
    (hd : mfix[idx]? = some d)
    (ihb : TermSim lenv P O R (fixEnv mfix ρ) d.body vfn)
    (iha : AppOut lenv P O vfn va v)
    (ihl : ∀ na b, d.body = .lambda na b → TermSim lenv P O R (va :: fixEnv mfix ρ) b v) :
    AppOut lenv P O (.cfix ρ mfix idx) va v := by
  intro wf wa hf ha
  cases hf with
  | num h => simp [decV] at h
  | cfix hO hus =>
  rename_i f us
  obtain ⟨hocc, hR, fs, d', s, s', dcl, hd', hfl, hfi, hfs, hrun, hst, hdecl⟩ := HX f _ _ _ hO
  rw [hd] at hd'; cases hd'
  have hfidx : fs.getD idx .anonymous = f := by
    rw [List.getD_eq_getElem?_getD, hfi]; rfl
  have hOfs : ∀ j < fs.length, O (fs.getD j .anonymous) = some (.fix ρ.length mfix j) :=
    fun j hj => (hfs j hj).1
  have hRd : ∀ kn ∈ constsOf d.body, kn ∈ R := fun kn hk => hR kn (constsOfD_of_getElem? hd kn hk)
  have hul : us.length = (freeAboveD ρ.length mfix.length mfix).length := by
    rw [← forall2_length hus]; simp
  obtain ⟨hρ, hsc, hfr, hdead, hx⟩ :=
    fixEnv_rel (lenv := lenv) (base := s.nextVar) (wa := wa) hocc hd hfl hOfs hus
  obtain ⟨hqs, -, hfrf, -, -⟩ := fix_params (base := s.nextVar) (wa := wa) hul
  have harfs : ∀ j < fs.length, P.arity? (fs.getD (fs.length - 1 - j) .anonymous) =
      some (((List.range (freeAboveD ρ.length mfix.length mfix).length).map
        (fun j => pbVar (s.nextVar + j))).length + 1) := by
    intro j hj
    have := (hfs (fs.length - 1 - j) (by omega)).2
    simpa using this
  obtain ⟨na, body, ra⟩ := d
  cases body
  case lambda nb b =>
    simp only [fixDeclM] at hrun
    obtain ⟨⟨qs, x, cv, Γ'⟩, st1, h1, h2⟩ := runM_bind_ok.mp hrun
    obtain ⟨⟨c0, a0⟩, st2, h3, h4⟩ := runM_bind_ok.mp h2
    obtain ⟨⟨cb, r⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
    simp only [runM_pure_ok] at h6
    obtain ⟨rfl, rfl⟩ := h6
    obtain ⟨rfl, rfl, rfl, rfl, hcv⟩ := runM_fixPrelude (P := P) h1
    have hcv' := hcv _ us hqs hfrf harfs
    have hsc' : ScopedIn (pbVar (s.nextVar + (freeAboveD ρ.length mfix.length mfix).length) ::
        ((List.range fs.length).map (fun j => pbVar (s.nextVar +
          (freeAboveD ρ.length mfix.length mfix).length + 1 + j)) ++
        liftEnv ρ.length (freeAboveD ρ.length mfix.length mfix)
          ((List.range (freeAboveD ρ.length mfix.length mfix).length).map
            (fun j => pbVar (s.nextVar + j))))) b := by
      intro i hi
      cases i with
      | zero => exact ⟨_, rfl, pbVar_ne_deadVar _⟩
      | succ i => simpa using hsc i (by simpa [occ] using hi)
    have le5 := (Mono.mat _).le _ _ _ _ h5
    have out := ihl nb b rfl _ _ _ st2 c0 a0 (fun kn hk => hRd kn (by simpa [constsOf] using hk))
      hsc' (hρ.cons hx ha) (hfr.mono (by simp)) hdead h3 (hst.mono le5)
    obtain ⟨m, w, hm, hW⟩ := sim_mat H ((compileTerm_mono _ b).le _ _ _ _ h3).nextVar out h5
      (.return r) (W lenv O v) fun δ _ ⟨w, hw, hW⟩ =>
        ⟨1, w, by simp [Impure.evalCode, hw, Res.ofOption], hW⟩
    obtain ⟨m', hm'⟩ := hcv' _ m w hm
    rw [hfidx] at hdecl
    exact ⟨m' + 3, w, applyVal_pap_decl hdecl (by simpa using hul) hm', hW⟩
  all_goals
    simp only [fixDeclM] at hrun
    obtain ⟨⟨qs, x, cv, Γ'⟩, st1, h1, h2⟩ := runM_bind_ok.mp hrun
    obtain ⟨⟨c0, a0⟩, st2, h3, h4⟩ := runM_bind_ok.mp h2
    obtain ⟨⟨cb, v0⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
    obtain ⟨⟨ca, r⟩, st4, h7, h8⟩ := runM_bind_ok.mp h6
    simp only [runM_pure_ok] at h8
    obtain ⟨rfl, rfl⟩ := h8
    simp only [bindV] at h7
    obtain ⟨r', st5, h9, h10⟩ := runM_bind_ok.mp h7
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h9
    simp only [runM_pure_ok, Prod.mk.injEq] at h10
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h10
    obtain ⟨rfl, rfl, rfl, rfl, hcv⟩ := runM_fixPrelude (P := P) h1
    have hcv' := hcv _ us hqs hfrf harfs
    have le3 := (compileTerm_mono _ _).le _ _ _ _ h3
    have le5 := (Mono.mat _).le _ _ _ _ h5
    have out := ihb _ _ _ st2 c0 a0 hRd hsc hρ (hfr.mono (by simp)) hdead h3
      (hst.mono (le5.trans ⟨⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_succ _⟩))
    obtain ⟨m, w, hm, hW⟩ := sim_mat H le3.nextVar out h5
      (letV (pbVar st3.nextVar) (.fvar v0 (args [pbVar (s.nextVar +
        (freeAboveD ρ.length mfix.length mfix).length)])) (.return (pbVar st3.nextVar))) (W lenv O v)
      fun δ hδ ⟨wf', hwf', hWf'⟩ => by
        obtain ⟨n0, w, hn0, hW⟩ := iha wf' wa hWf' ha
        have hxa := find?_append_of_fresh (δ := δ) hδ (hfr.mono (by simp)) hx
        refine ⟨n0 + 2, w, ?_, hW⟩
        simp [letV, Impure.evalCode, Impure.evalLet, Impure.argVals, args, Impure.argVal, hxa,
          hwf', Res.ofOption, bind, Res.bind, IEnv.find?_cons_self, pure]
        simp [hn0]
    obtain ⟨m', hm'⟩ := hcv' _ m w hm
    rw [hfidx] at hdecl
    exact ⟨m' + 3, w, applyVal_pap_decl hdecl (by simpa using hul) hm', hW⟩

end LcnfProof.PassB.N
