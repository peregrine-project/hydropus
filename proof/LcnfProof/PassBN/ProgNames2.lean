import LcnfProof.PassBN.ProgNames

/-!
#The run of `compileProgramM`: unique names and the wrappers
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations}

/-- The names of the globals of the constants `done`. -/
def KC (lenv : GlobalDeclarations) (done : List Kername) (n : Name) : Prop :=
  ∃ kn ∈ done, InLenv lenv kn ∧ n = constName lenv kn

/-- The loop over the reachable constants. -/
theorem constLoop {body : Kername → PUnit → M (ForInStep PUnit)}
    (hb : ∀ kn u st r st', runM (body kn u) lenv st = .ok (r, st') → r = .yield () ∧
      (st' = st ∨ (InLenv lenv kn ∧ ∃ s1 d, NamesOK [] st s1 ∧
        st' = { s1 with decls := s1.decls.push d } ∧ d.name = constName lenv kn))) :
    ∀ (l done : List Kername) {st st' : St} {u : PUnit}, (done ++ l).Nodup → NInv (KC lenv done) st →
      runM (ForIn.forIn l PUnit.unit body) lenv st = .ok (u, st') → NInv (KC lenv (done ++ l)) st'
  | [], done, st, st', u, _, hI, h => by
    simp only [List.forIn_nil, runM_pure_ok] at h
    obtain ⟨-, rfl⟩ := h
    simpa using hI
  | kn :: l, done, st, st', u, hnd, hI, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨rfl, hsk | ⟨hin, s1, d, hN, rfl, hdn⟩⟩ := hb kn _ _ _ _ h1
    · subst hsk
      have hI3 : NInv (KC lenv (done ++ [kn])) st1 :=
        hI.mono_K fun n ⟨kn', hk', hin', e⟩ => ⟨kn', List.mem_append_left _ hk', hin', e⟩
      have := constLoop hb l (done ++ [kn]) (by simpa using hnd) hI3 h2
      simpa using this
    have hI1 := hI.step hN (fun n ⟨kn', _, _, e⟩ a b => e ▸ not_lifted_of_const (isConstN_constName _ _) a b)
    have hknd : kn ∉ done := by
      intro hm
      exact (List.nodup_append.mp hnd).2.2 kn hm kn (List.mem_cons_self ..) rfl
    have hI2 := hI1.emit d (by
        rintro ⟨kn', hk', hin', e⟩
        rw [hdn] at e
        exact hknd (constName_inj hin hin' e ▸ hk'))
      (by rw [hdn]; exact not_lifted_of_const (isConstN_constName _ _))
    have hI3 : NInv (KC lenv (done ++ [kn])) { s1 with decls := s1.decls.push d } :=
      hI2.mono_K fun n hn => by
        rcases hn with ⟨kn', hk', hin', e⟩ | e
        · exact ⟨kn', List.mem_append_left _ hk', hin', e⟩
        · exact ⟨kn, by simp, hin, e.trans hdn⟩
    have := constLoop hb l (done ++ [kn]) (by simpa using hnd) hI3 h2
    simpa using this

theorem runM_ctorArity {ind : InductiveId} {c : Nat} {st st' : St} {ar : Nat}
    (h : runM (ctorArity ind c) lenv st = .ok (ar, st')) :
    st' = st ∧ ∃ mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) ∧
      ar = mib.npars + cb.nargs := by
  simp only [ctorArity] at h
  obtain ⟨l, s1, h1, h2⟩ := runM_bind_ok.mp h
  cases h1
  split at h2
  · rename_i mib oib cb hl
    simp only [runM_pure_ok] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨rfl, mib, oib, cb, hl, rfl⟩
  · cases h2

theorem runM_wrapDecl {ind : InductiveId} {c : Nat} {st st' : St} {d : Decl .impure}
    (h : runM (wrapDecl ind c) lenv st = .ok (d, st')) :
    ∃ mib oib cb ps y, lookupCtor lenv ind c = some (mib, oib, cb) ∧ ps.Nodup ∧
      ps.length = mib.npars + cb.nargs ∧
      d = mkDecl (ctorWrapName lenv ind c) ps
        (letV y (.ctor (ctorInfo ind c (mib.npars + cb.nargs)) (args ps)) (.return y)) ∧
      st'.decls = st.decls ∧ st'.origins = st.origins ∧ st'.nextFun = st.nextFun := by
  simp only [wrapDecl] at h
  obtain ⟨ar, s1, h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨rfl, mib, oib, cb, hl, rfl⟩ := runM_ctorArity h1
  obtain ⟨ps, s2, h3, h4⟩ := runM_bind_ok.mp h2
  obtain ⟨rfl, rfl⟩ := runM_freshVars _ h3
  simp only [bindV] at h4
  obtain ⟨⟨cc, y⟩, s3, h5, h6⟩ := runM_bind_ok.mp h4
  obtain ⟨y', s4, h7, h8⟩ := runM_bind_ok.mp h5
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h7
  simp only [runM_pure_ok, Prod.mk.injEq] at h8
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h8
  obtain ⟨l, s5, h9, h10⟩ := runM_bind_ok.mp h6
  cases h9
  simp only [runM_pure_ok] at h10
  obtain ⟨rfl, rfl⟩ := h10
  refine ⟨mib, oib, cb, _, _, hl, ?_, by simp, rfl, rfl, rfl, rfl⟩
  show List.Pairwise (· ≠ ·) _
  rw [List.pairwise_map]
  exact List.nodup_range.imp fun hne e => hne (by have := pbVar_inj.mp e; omega)

/-- What the wrapper loop has emitted: the wrapper of each name of `done`. -/
def WrapInv (lenv : GlobalDeclarations) (done : List Name) (st : St) : Prop :=
  ∀ n ∈ done, IsWrapN n ∧ ∃ (ind : InductiveId) (c : Nat) (mib : MutualInductiveBody) (oib : OneInductiveBody)
    (cb : ConstructorBody) (ps : List FVarId) (y : FVarId),
    InLenv lenv ind.mutualBlockName ∧ lookupCtor lenv ind c = some (mib, oib, cb) ∧
    n = ctorWrapName lenv ind c ∧ ps.Nodup ∧ ps.length = mib.npars + cb.nargs ∧
    mkDecl n ps (letV y (.ctor (ctorInfo ind c (mib.npars + cb.nargs)) (args ps)) (.return y)) ∈
      st.decls.toList

theorem inLenv_of_lookupCtor {ind : InductiveId} {c : Nat} {r}
    (h : lookupCtor lenv ind c = some r) : InLenv lenv ind.mutualBlockName := by
  simp only [lookupCtor] at h
  cases hi : lookupInd lenv ind with
  | none => simp [hi] at h
  | some p =>
    obtain ⟨mib, h1, -⟩ := inLenv_of_lookupInd hi
    exact ⟨_, h1⟩

/-- The program-level invariant of the wrapper loop. -/
def IW (lenv : GlobalDeclarations) (K0 : Name → Prop) (done : List Name) (st : St) : Prop :=
  NInv (fun n => K0 n ∨ n ∈ done) st ∧ WrapInv lenv done st

theorem IW.step {K0 : Name → Prop} (hK0 : ∀ n, K0 n → ¬ IsWrapN n) {done : List Name} {st : St}
    (hI : IW lenv K0 done st) {ind : InductiveId} {c : Nat} {d : Decl .impure} {st1 : St}
    (hd : runM (wrapDecl ind c) lenv st = .ok (d, st1)) (hnot : ctorWrapName lenv ind c ∉ done) :
    IW lenv K0 (ctorWrapName lenv ind c :: done) { st1 with decls := st1.decls.push d } := by
  obtain ⟨mib, oib, cb, ps, y, hl, hnd, hpl, rfl, e1, e2, e3⟩ := runM_wrapDecl hd
  have hw := isWrapN_ctorWrapName lenv ind c
  have hI1 := hI.1.keep e1 e2 (by omega)
  have hI2 := hI1.emit (mkDecl (ctorWrapName lenv ind c) ps
      (letV y (.ctor (ctorInfo ind c (mib.npars + cb.nargs)) (args ps)) (.return y)))
    (by
      rintro (h | h)
      · exact hK0 _ h hw
      · exact hnot h)
    (not_lifted_of_wrap hw)
  refine ⟨hI2.mono_K fun n hn => ?_, fun n hn => ?_⟩
  · rcases hn with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)
    · exact Or.inr (by simp [mkDecl] at h; simp [h])
  · rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨hw, ind, c, mib, oib, cb, ps, y, inLenv_of_lookupCtor hl, hl, rfl, hnd, hpl, by simp⟩
    · obtain ⟨hw', ind', c', mib', oib', cb', ps', y', h1, h2, h3, h4, h5, h6⟩ := hI.2 n hn
      refine ⟨hw', ind', c', mib', oib', cb', ps', y', h1, h2, h3, h4, h5, ?_⟩
      simp only [Array.toList_push, List.mem_append, e1]
      exact Or.inl h6

theorem Fresh.boxDecl : Fresh lenv PassB.boxDecl := by
  unfold PassB.boxDecl; repeat nfresh_step'

theorem lookupCtor_spec {ind : InductiveId} {c : Nat} {mib oib cb}
    (h : lookupCtor lenv ind c = some (mib, oib, cb)) :
    (ind.mutualBlockName, GlobalDecl.inductiveDecl mib) ∈ lenv ∧ mib.bodies[ind.idx]? = some oib ∧
      oib.ctors[c]? = some cb := by
  simp only [lookupCtor] at h
  cases hi : lookupInd lenv ind with
  | none => simp [hi] at h
  | some p =>
    obtain ⟨mib0, hmem, -, hb⟩ := inLenv_of_lookupInd hi
    rw [hi] at h
    obtain ⟨mib1, oib1⟩ := p
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hb
    obtain ⟨oib2, hob, rfl, rfl⟩ := hb
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨cb1, hcb, rfl, rfl, rfl⟩ := h
    exact ⟨hmem, hob, hcb⟩

/-- The operations of `natOps` are named `Nat.<s>`, `UInt64.<s>`, `USize.<s>`, `UInt8.<s>`,
`UInt16.<s>` or `UInt32.<s>`. -/
theorem natOps_name {op : AsmNat.NatOp} (hop : op ∈ AsmNat.natOps) :
    ∃ t s, op.name = .str (.str .anonymous t) s ∧
      (t = "Nat" ∨ t = "UInt64" ∨ t = "USize" ∨ t = "UInt8" ∨ t = "UInt16" ∨ t = "UInt32") := by
  rcases AsmNat.natOps_mem hop with hop | hop
  · simp only [AsmNat.natOpsN, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by simp⟩
  · obtain ⟨t, ht, ⟨s, g, rfl, -⟩ | ⟨s, g, rfl, -⟩ | ⟨s, g, rfl, -⟩⟩ := AsmNat.uintOps_ty hop <;>
      simp only [AsmNat.uTys, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, s, rfl, by simp⟩

/-- The run of `compileProgramM`: distinct names, the wrappers, and no declaration named as a
builtin of `natPrimsB`. -/
theorem compileProgramM_names {t : LBTerm} {s : St}
    (h : runM (compileProgramM t) lenv {} = .ok ((), s)) :
    (s.decls.toList.map (·.name)).Nodup ∧ (s.origins.map (·.1)).Nodup ∧
      (∀ (ind : InductiveId) (c : Nat) mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) →
        0 < mib.npars + cb.nargs →
        WrapSem (progOfDecls s.decls) (ctorWrapName lenv ind c)
          (ctorInfo ind c (mib.npars + cb.nargs))) ∧
    ∀ op ∈ AsmNat.natOps, ∀ d ∈ s.decls.toList, (d.name == op.name) = false := by
  simp only [compileProgramM] at h
  obtain ⟨l, st0, h0, h1⟩ := runM_bind_ok.mp h
  cases h0
  obtain ⟨u1, st1, h2, h3⟩ := runM_bind_ok.mp h1
  have hC := constLoop (lenv := lenv) (fun kn u st r st' h => by
      split at h
      · rename_i b hl
        obtain ⟨p0, s1, h1, h2⟩ := runM_bind_ok.mp h
        obtain ⟨p1, s2, h3, h4⟩ := runM_bind_ok.mp h2
        obtain ⟨u2, s3, h5, h6⟩ := runM_bind_ok.mp h4
        rw [runM_emitDecl] at h5
        cases h5
        simp only [runM_pure_ok] at h6
        obtain ⟨rfl, rfl⟩ := h6
        exact ⟨rfl, Or.inr ⟨inLenv_of_lookupConst hl, s2, _,
          ((compileTerm_fresh _ b).run _ _ _ h1).trans ((Fresh.mat _).run _ _ _ h3), rfl, rfl⟩⟩
      · split at h
        · obtain ⟨_, _, h', _⟩ := runM_bind_ok.mp h; cases h'
        · simp only [runM_pure_ok] at h
          exact ⟨h.1.symm, Or.inl h.2.symm⟩
      · obtain ⟨_, _, h', _⟩ := runM_bind_ok.mp h; cases h')
    (reachable lenv t) [] (by simpa using reachable_nodup lenv t) (NInv.empty _) h2
  obtain ⟨⟨c0, a0⟩, st2, h4, h5⟩ := runM_bind_ok.mp h3
  obtain ⟨⟨c, x⟩, st3, h6, h7⟩ := runM_bind_ok.mp h5
  obtain ⟨u2, st4, h8, h9⟩ := runM_bind_ok.mp h7
  rw [runM_emitDecl] at h8
  cases h8
  obtain ⟨bd, st5, h10, h11⟩ := runM_bind_ok.mp h9
  obtain ⟨u3, st6, h12, h13⟩ := runM_bind_ok.mp h11
  rw [runM_emitDecl] at h12
  cases h12
  obtain ⟨u4, st7, h14, h15⟩ := runM_bind_ok.mp h13
  simp only [runM_pure_ok] at h15
  obtain ⟨-, rfl⟩ := h15
  have hKC : ∀ n, KC lenv ([] ++ reachable lenv t) n → ∀ a b, ¬ LiftedIn a b n :=
    fun n ⟨kn', _, _, e⟩ a b => e ▸ not_lifted_of_const (isConstN_constName _ _) a b
  have hM := (hC.step (((compileTerm_fresh _ t).run _ _ _ h4).trans ((Fresh.mat _).run _ _ _ h6))
    hKC).emit (mkDecl mainName [] (c (.return x)))
    (by rintro ⟨kn', _, _, e⟩; exact (isConstN_constName lenv kn').ne_main (by simp [mkDecl] at e; exact e.symm))
    (fun a b hl => hl.ne_main (by simp [mkDecl]))
  have hbn : bd.name = boxName := by
    simp only [boxDecl, bindV] at h10
    obtain ⟨x1, s1, h16, h17⟩ := runM_bind_ok.mp h10
    obtain ⟨⟨c1, y1⟩, s2, h18, h19⟩ := runM_bind_ok.mp h17
    obtain ⟨y2, s3, h20, h21⟩ := runM_bind_ok.mp h18
    simp only [runM_pure_ok, Prod.mk.injEq] at h21 h19
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h21
    obtain ⟨rfl, rfl⟩ := h19
    rfl
  have hB := (hM.step (Fresh.boxDecl.run _ _ _ h10) (fun n hn a b hl => by
      rcases hn with ⟨kn', _, _, e⟩ | e
      · exact hl.not_const (e ▸ isConstN_constName _ _)
      · simp [mkDecl] at e; exact hl.ne_main e)).emit bd
    (by
      rw [hbn]
      rintro (⟨kn', _, _, e⟩ | e)
      · exact (isConstN_constName lenv kn').ne_box e.symm
      · simp [mkDecl] at e; exact mainName_ne_boxName e.symm)
    (fun a b hl => hl.ne_box hbn)
  let K0 : Name → Prop := fun n => (KC lenv ([] ++ reachable lenv t) n ∨ n = mainName) ∨ n = boxName
  have hK0 : ∀ n, K0 n → ¬ IsWrapN n := by
    rintro n ((⟨kn', _, _, e⟩ | e) | e) hw
    · exact (isConstN_constName lenv kn').not_wrap (e ▸ hw)
    · exact hw.ne_main e
    · exact hw.ne_box e
  have hI0 : IW lenv K0 [] _ := ⟨hB.mono_K fun n hn => by
      rcases hn with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · simp [mkDecl] at h; exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr (h.trans hbn)), by simp [WrapInv]⟩
  have hIW := forIn_inv (I := IW lenv K0) lenv [] (fun e he done st r st' hI h => by
      obtain ⟨kn, d⟩ := e
      simp only at h
      split at h
      · rename_i mib
        obtain ⟨done', s1, h1, h2⟩ := runM_bind_ok.mp h
        simp only [runM_pure_ok] at h2
        obtain ⟨rfl, rfl⟩ := h2
        refine ⟨_, rfl, ?_⟩
        refine forIn_inv (I := IW lenv K0) _ done (fun e' he' done st r st' hI h => ?_) hI h1
        obtain ⟨oib, j⟩ := e'
        simp only at h
        obtain ⟨done', s1, h1, h2⟩ := runM_bind_ok.mp h
        simp only [runM_pure_ok] at h2
        obtain ⟨rfl, rfl⟩ := h2
        refine ⟨_, rfl, ?_⟩
        refine forIn_inv (I := IW lenv K0) _ done (fun c hc done st r st' hI h => ?_) hI h1
        obtain ⟨ar, s1, h1, h2⟩ := runM_bind_ok.mp h
        obtain ⟨rfl, -⟩ := runM_ctorArity h1
        split at h2
        · rename_i hcond
          obtain ⟨dw, s2, h3, h4⟩ := runM_bind_ok.mp h2
          obtain ⟨u5, s3, h5, h6⟩ := runM_bind_ok.mp h4
          rw [runM_emitDecl] at h5
          cases h5
          simp only [runM_pure_ok] at h6
          obtain ⟨rfl, rfl⟩ := h6
          refine ⟨_, rfl, hI.step hK0 h3 ?_⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          intro hm
          have := List.contains_iff_mem.mpr hm
          rw [hcond.1] at this
          cases this
        · simp only [runM_pure_ok] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨_, rfl, hI⟩
      · simp only [runM_pure_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, rfl, hI⟩) hI0 h14
  -- the wrappers of all constructors of positive arity are emitted
  have hcov := forIn_cover (lenv := lenv) (fun (e : Kername × GlobalDecl) n =>
      ∃ mib j oib c mib' oib' cb', e.2 = .inductiveDecl mib ∧ mib.bodies[j]? = some oib ∧
        c < oib.ctors.length ∧ lookupCtor lenv ⟨e.1, j⟩ c = some (mib', oib', cb') ∧
        0 < mib'.npars + cb'.nargs ∧ n = ctorWrapName lenv ⟨e.1, j⟩ c) lenv []
    (fun e he done st r st' h => by
      obtain ⟨kn, d⟩ := e
      simp only at h
      split at h
      · rename_i mib
        obtain ⟨done', s1, h1, h2⟩ := runM_bind_ok.mp h
        simp only [runM_pure_ok] at h2
        obtain ⟨rfl, rfl⟩ := h2
        refine ⟨_, rfl, ?_⟩
        have hmid := forIn_cover (lenv := lenv) (fun (e : OneInductiveBody × Nat) n =>
            ∃ c mib' oib' cb', c < e.1.ctors.length ∧ lookupCtor lenv ⟨kn, e.2⟩ c = some (mib', oib', cb') ∧
              0 < mib'.npars + cb'.nargs ∧ n = ctorWrapName lenv ⟨kn, e.2⟩ c) _ done
          (fun e' he' done st r st' h => by
            obtain ⟨oib, j⟩ := e'
            simp only at h
            obtain ⟨done', s1, h1, h2⟩ := runM_bind_ok.mp h
            simp only [runM_pure_ok] at h2
            obtain ⟨rfl, rfl⟩ := h2
            refine ⟨_, rfl, ?_⟩
            have hin := forIn_cover (lenv := lenv) (fun (c : Nat) n =>
                ∃ mib' oib' cb', lookupCtor lenv ⟨kn, j⟩ c = some (mib', oib', cb') ∧
                  0 < mib'.npars + cb'.nargs ∧ n = ctorWrapName lenv ⟨kn, j⟩ c) _ done
              (fun c hc done st r st' h => by
                obtain ⟨ar, s1, h1, h2⟩ := runM_bind_ok.mp h
                obtain ⟨rfl, mib1, oib1, cb1, hl1, rfl⟩ := runM_ctorArity h1
                split at h2
                · obtain ⟨dw, s2, h3, h4⟩ := runM_bind_ok.mp h2
                  obtain ⟨u5, s3, h5, h6⟩ := runM_bind_ok.mp h4
                  simp only [runM_pure_ok] at h6
                  obtain ⟨rfl, rfl⟩ := h6
                  refine ⟨_, rfl, fun n hn => List.mem_cons_of_mem _ hn, ?_⟩
                  rintro n ⟨mib', oib', cb', -, -, rfl⟩
                  exact List.mem_cons_self ..
                · rename_i hcond
                  simp only [runM_pure_ok] at h2
                  obtain ⟨rfl, rfl⟩ := h2
                  refine ⟨_, rfl, fun n hn => hn, ?_⟩
                  rintro n ⟨mib', oib', cb', hl', hpos, rfl⟩
                  rw [hl1] at hl'
                  cases hl'
                  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hcond
                  by_cases hcn : done.contains (ctorWrapName lenv ⟨kn, j⟩ c) = true
                  · exact List.contains_iff_mem.mp hcn
                  · exact (hcond ⟨by simpa using hcn, by omega⟩).elim) h1
            refine ⟨hin.1, ?_⟩
            rintro n ⟨c, mib', oib', cb', hc, hl, hpos, rfl⟩
            exact hin.2 c (by simpa using hc) _ ⟨mib', oib', cb', hl, hpos, rfl⟩) h1
        refine ⟨hmid.1, ?_⟩
        rintro n ⟨mib0, j, oib, c, mib', oib', cb', he, hj, hc, hl, hpos, rfl⟩
        simp only at he
        cases he
        refine hmid.2 (oib, j) ?_ _ ⟨c, mib', oib', cb', hc, hl, hpos, rfl⟩
        rw [List.mem_iff_getElem]
        have hjl : j < mib.bodies.length := (List.getElem?_eq_some_iff.mp hj).1
        exact ⟨j, by simp [hjl], by simp [(List.getElem?_eq_some_iff.mp hj).2]⟩
      · simp only [runM_pure_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, rfl, fun n hn => hn, ?_⟩
        rintro n ⟨mib0, j, oib, c, mib', oib', cb', he, -⟩
        simp only at he
        subst he
        rename_i hne
        exact absurd rfl (hne mib0)) h14
  obtain ⟨hNI, hWI⟩ := hIW
  refine ⟨hNI.1, hNI.2.1, fun ind c mib oib cb hl hpos => ?_, fun op hop d hd => ?_⟩
  rotate_left
  · obtain ⟨t, sn, hsn, ht⟩ := natOps_name hop
    rw [hsn, beq_eq_false_iff_ne]
    intro e
    rcases hNI.2.2.2 d hd with ⟨k, -, -, hk | hk⟩ | ((⟨kn', -, -, hk⟩ | hk) | hk) | hk
    · rw [hk] at e; cases e
    · rw [hk] at e; cases e
    · rw [hk] at e; simp [constName] at e
    · rw [hk] at e; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mainName] at e
    · rw [hk] at e; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [boxName] at e
    · obtain ⟨⟨a, b, c, hw⟩, -⟩ := hWI _ hk
      rw [hw] at e; cases e
  obtain ⟨hmem, hob, hcb⟩ := lookupCtor_spec hl
  have hc : c < oib.ctors.length := (List.getElem?_eq_some_iff.mp hcb).1
  have hn := hcov.2 _ hmem _ ⟨mib, ind.idx, oib, c, mib, oib, cb, rfl, hob, hc, by
    simpa using hl, hpos, rfl⟩
  obtain ⟨-, ind', c', mib', oib', cb', ps, y, hin', hl2, e, hnd, hpl, hdm⟩ := hWI _ hn
  obtain ⟨rfl, rfl⟩ := ctorWrapName_inj (inLenv_of_lookupCtor hl) hin' (by simpa using e)
  rw [hl2] at hl
  cases hl
  have hd := (stIn_final hNI.1 hNI.2.1).1 _ hdm
  exact wrapSem_of_decl hnd (by simpa [ctorInfo] using hpl) (by simpa [mkDecl] using hd)

end LcnfProof.PassB.N
