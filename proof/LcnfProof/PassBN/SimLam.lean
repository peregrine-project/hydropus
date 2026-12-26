import LcnfProof.PassBN.SimFix

/-!
#Application of a closure (`ApplyV.clos`), from the code of its lifted global

`LamCode f n b`: the global `f` is the compilation of the body `b` of a `λ` compiled in an
environment of length `n` (`compileTerm` at some state, with the captured variables `ps` and the
argument `x` as parameters), the free indices of `λ b` are below `n`, and its constants are in
`R`. Under `LamCode`, a `pap f us` that represents `clos ρ na b` applied to a representation of
`va` evaluates as the body in `va :: ρ` (`app_clos_code`, from the simulation of the body).
`lambda_code`: the compilation of a `λ` establishes `LamCode` for the global that it lifts.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

/-- The code of the global `f` lifted from the body `b` of a `λ` in an environment of length
`n`. -/
def LamCode (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin)
    (R : List Kername) (f : Name) (n : Nat) (b : LBTerm) : Prop :=
  (∀ i, occ (i + 1) b = true → i < n) ∧ (∀ kn ∈ constsOf b, kn ∈ R) ∧
  ∃ (ps : List FVarId) (x : FVarId) (s s1 s2 : St) (c0 : Ctx) (a0 : Atom) (cb : Ctx) (r : FVarId),
    ps.Nodup ∧ x ∉ ps ∧ ps.length = (freeAbove n 1 b).length ∧
    (∀ y ∈ x :: ps, ∃ m, y = pbVar m ∧ m < s.nextVar) ∧
    runM (compileTerm (x :: liftEnv n (freeAbove n 1 b) ps) b) lenv s = .ok ((c0, a0), s1) ∧
    runM (mat (c0, a0)) lenv s1 = .ok ((cb, r), s2) ∧ StIn P O s2 ∧
    P.decl? f = some (mkDecl f (ps ++ [x]) (cb (.return r)))

theorem liftEnv_getElem? {n : Nat} {fvs : List Nat} {ps : List FVarId} {i : Nat} {y : FVarId}
    (h : (liftEnv n fvs ps)[i]? = some y) (hy : y ≠ deadVar) :
    i < n ∧ ∃ j : Nat, fvs[j]? = some i ∧ ps[j]? = some y := by
  simp only [liftEnv, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨i', hi', he⟩ := h
  obtain ⟨hin, hii⟩ := List.getElem?_eq_some_iff.mp hi'
  simp only [List.length_range, List.getElem_range] at hin hii
  subst hii
  refine ⟨hin, ?_⟩
  split at he
  · rename_i j hj
    obtain ⟨hjl, hfj, _⟩ := List.idxOf?_eq_some_iff.mp hj
    refine ⟨j, by simp [List.getElem?_eq_getElem hjl, hfj], ?_⟩
    by_cases hjp : j < ps.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjp] at he
      rw [List.getElem?_eq_getElem hjp, he]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hjp),
        Option.getD_none] at he
      exact absurd he.symm hy
  · exact absurd he.symm hy

theorem liftEnv_getElem?_of_mem {n : Nat} {fvs : List Nat} {ps : List FVarId} {i : Nat}
    (hi : i < n) (hm : i ∈ fvs) (hl : ps.length = fvs.length) :
    ∃ j : Nat, fvs[j]? = some i ∧ ∃ y, ps[j]? = some y ∧ (liftEnv n fvs ps)[i]? = some y := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hm)
  obtain ⟨hjl, hfj, _⟩ := List.idxOf?_eq_some_iff.mp hj
  refine ⟨j, by simp [List.getElem?_eq_getElem hjl, hfj], ps[j]'(by omega),
    List.getElem?_eq_getElem _, ?_⟩
  simp [liftEnv, List.getElem?_range hi, hj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show j < ps.length by omega)]

/-- **Application of a closure** from the code of its global (the induction hypothesis for the
body is the simulation of the body). -/
theorem app_clos_code (H : CodeHyp lenv P) {R : List Kername} {ρ : List EVal} {na : BinderName}
    {b : LBTerm} {va v : EVal}
    (HL : ∀ f n b, O f = some (.lam n b) → LamCode lenv P O R f n b)
    (hd : decV (.clos ρ na b) = none)
    (ih : TermSim lenv P O R (va :: ρ) b v) : AppOut lenv P O (.clos ρ na b) va v := by
  intro wf wa hf ha
  cases hf with
  | num h => rw [hd] at h; cases h
  | clos _hdc hO hus =>
  rename_i f us
  obtain ⟨hocc, hR, ps, x, s, s1, s2, c0, a0, cb, r, hnd, hx, hpl, hfresh, h1, h2, hst, hdecl⟩ :=
    HL f _ _ hO
  have hul : us.length = ps.length := by rw [← forall2_length hus, hpl]; simp
  let σf : IEnv := (x, wa) :: (ps.zip us).reverse
  have hσf : Impure.bindParams [] (ps ++ [x]) (us ++ [wa]) = σf := by
    simp [Impure.bindParams, σf, List.zip_append hul.symm]
  have hkeys : ∀ p ∈ σf, ∃ m, p.1 = pbVar m ∧ m < s.nextVar := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hfresh x (List.mem_cons_self ..)
    · have := (List.of_mem_zip (List.mem_reverse.mp hp)).1
      exact hfresh _ (List.mem_cons_of_mem _ this)
  have hfr : FreshFrom s.nextVar σf := by
    intro m hm
    apply IEnv.find?_eq_none
    intro p hp e
    obtain ⟨m', h1', h2'⟩ := hkeys p hp
    rw [h1'] at e; have := pbVar_inj.mp e; omega
  have hdead : IEnv.find? σf deadVar = none := by
    apply IEnv.find?_eq_none
    intro p hp e
    obtain ⟨m', h1', _⟩ := hkeys p hp
    rw [h1'] at e; exact pbVar_ne_deadVar m' e
  have hps : ∀ j (hj : j < ps.length), IEnv.find? σf ps[j] = us[j]? := by
    intro j hj
    have hxne : x ≠ ps[j] := fun e => hx (e ▸ List.getElem_mem hj)
    simp only [σf]
    rw [IEnv.find?_cons_ne hxne]
    exact find?_zip_reverse hnd hul.symm j hj
  have hρf : EnvRel lenv O (va :: ρ) (x :: liftEnv ρ.length (freeAbove ρ.length 1 b) ps) σf := by
    refine ⟨by simp [liftEnv], fun i y hi hy => ?_⟩
    cases i with
    | zero =>
      simp at hi; subst hi
      exact ⟨va, wa, rfl, IEnv.find?_cons_self, ha⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨hin, j, hfj, hpj⟩ := liftEnv_getElem? hi hy
      have hjp : j < ps.length := (List.getElem?_eq_some_iff.mp hpj).1
      obtain ⟨w, hw, hW⟩ := forall2_getElem? (i := j) (a := envAt ρ i) hus (by simp [hfj])
      refine ⟨envAt ρ i, w, ?_, ?_, hW⟩
      · simp [envAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]
      · have := hps j hjp
        rw [(List.getElem?_eq_some_iff.mp hpj).2] at this
        rw [this, hw]
  have hsc : ScopedIn (x :: liftEnv ρ.length (freeAbove ρ.length 1 b) ps) b := by
    intro i hi
    cases i with
    | zero =>
      obtain ⟨m, hm, _⟩ := hfresh x (List.mem_cons_self ..)
      exact ⟨x, rfl, hm ▸ pbVar_ne_deadVar m⟩
    | succ i =>
      have hin := hocc i hi
      have hm : i ∈ freeAbove ρ.length 1 b := by
        simp only [freeAbove, List.mem_filter, List.mem_range]; exact ⟨hin, hi⟩
      obtain ⟨j, _, y, hy, hl⟩ := liftEnv_getElem?_of_mem hin hm hpl
      have hyp : y ∈ ps := List.mem_of_getElem? hy
      obtain ⟨m, hm', _⟩ := hfresh y (List.mem_cons_of_mem _ hyp)
      exact ⟨y, by simpa using hl, hm' ▸ pbVar_ne_deadVar m⟩
  have le2 := (Mono.mat _).le _ _ _ _ h2
  have out := ih _ σf s s1 c0 a0 hR hsc hρf hfr hdead h1 (hst.mono le2)
  obtain ⟨m, w, hm, hW⟩ := sim_mat H ((compileTerm_mono _ b).le _ _ _ _ h1).nextVar out h2
    (.return r) (W lenv O v) fun δ _ ⟨w, hw, hW⟩ =>
      ⟨1, w, by simp [Impure.evalCode, hw, Res.ofOption], hW⟩
  have har : P.arity? f = some (ps.length + 1) := by
    simp [IProg.arity?, hdecl, mkDecl_params_size]
  refine ⟨m + 3, w, ?_, hW⟩
  have hcall : Impure.callDecl P (m + 2) f (us ++ [wa]) = .ok w := by
    simp only [Impure.callDecl, hdecl]
    rw [declParams_mkDecl, hσf]
    simp only [mkDecl, List.size_toArray, List.length_map, List.length_append, List.length_cons,
      List.length_nil, hul, beq_self_eq_true, if_true]
    exact evalCode_mono hm (by omega)
  simp only [Impure.applyVal, har, List.length_append, List.length_cons, List.length_nil, hul,
    Nat.lt_irrefl, if_false, List.take_length, List.drop_length]
  rw [show ps.length + (0 + 1) = (us ++ [wa]).length by simp [hul]]
  rw [List.take_length, List.drop_length, hcall]
  rfl

/-- The compilation of a `λ` records the origin of the global `passB.lam.<nextFun>` that it
lifts and establishes its `LamCode`. -/
theorem St.Le.push_fresh (st : St) (d : Decl .impure) :
    St.Le st (St.mk (st.nextVar + 1) st.nextFun (st.decls.push d) st.origins) := ⟨⟨[d], by simp⟩, ⟨[], by simp⟩, by simp⟩

theorem lambda_code {R : List Kername} {Γ : List FVarId} {na : BinderName} {b : LBTerm}
    {st st' : St} {ctx : Ctx} {a : Atom}
    (hne : encLit? (.lambda na b) = none)
    (hc : runM (compileTerm Γ (.lambda na b)) lenv st = .ok ((ctx, a), st'))
    (hst : StIn P O st') (hocc : ∀ i, occ (i + 1) b = true → i < Γ.length)
    (hR : ∀ kn ∈ constsOf b, kn ∈ R) :
    (Name.num `passB.lam st.nextFun, Origin.lam Γ.length b) ∈ st'.origins ∧
      LamCode lenv P O R (Name.num `passB.lam st.nextFun) Γ.length b := by
  simp only [compileTerm, hne] at hc
  obtain ⟨us, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨rfl, hus⟩ := runM_lookupAll h1
  obtain ⟨f, st2, h3, h4⟩ := runM_bind_ok.mp h2
  cases h3
  obtain ⟨u1, st3, h5, h6⟩ := runM_bind_ok.mp h4
  cases h5
  obtain ⟨ps, st4, h7, h8⟩ := runM_bind_ok.mp h6
  obtain ⟨rfl, rfl⟩ := runM_freshVars _ h7
  obtain ⟨x, st5, h9, h10⟩ := runM_bind_ok.mp h8
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h9
  obtain ⟨⟨c0, a0⟩, st6, h11, h12⟩ := runM_bind_ok.mp h10
  obtain ⟨⟨cb, r⟩, st7, h13, h14⟩ := runM_bind_ok.mp h12
  obtain ⟨u2, st8, h15, h16⟩ := runM_bind_ok.mp h14
  cases h15
  simp only [bindV] at h16
  obtain ⟨⟨c, y⟩, st9, h17, h18⟩ := runM_bind_ok.mp h16
  obtain ⟨y', st10, h19, h20⟩ := runM_bind_ok.mp h17
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h19
  simp only [runM_pure_ok, Prod.mk.injEq] at h20 h18
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h20
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h18
  have le56 := (compileTerm_mono _ b).le _ _ _ _ h11
  have le67 := (Mono.mat _).le _ _ _ _ h13
  obtain ⟨os, hos⟩ := (le56.trans le67).origins
  have hmemO : (Name.num `passB.lam st1.nextFun, Origin.lam Γ.length b) ∈ st7.origins := by
    rw [hos]; simp
  have hdecl := hst.1 _ (by
    simp only [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inr rfl)
  refine ⟨hmemO, hocc, hR, _, _, _, st6, st7, c0, a0, cb, r, ?_, ?_, by simp, ?_, h11, h13,
    hst.mono (St.Le.push_fresh _ _), hdecl⟩
  · show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_map]
    exact List.nodup_range.imp fun hne e => hne (by have := pbVar_inj.mp e; omega)
  · simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro i hi e; have := pbVar_inj.mp e; omega
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨_, rfl, by simp⟩
    · simp only [List.mem_map, List.mem_range] at hz
      obtain ⟨i, hi, rfl⟩ := hz
      exact ⟨_, rfl, by simp; omega⟩

end LcnfProof.PassB.N
