import Middle.Uncurry.WfDeadChk

/-!
# Dead-let elimination P4 (`deadDs`) preserves `WfPure`

`WfPure` alone is not preserved: dropping a dead `let` between a self call and its `return` creates
a self tail call. This file proves preservation under the decidable condition `deadOKDs ds` (`deadOK`, per declaration: the
self tail calls of the body are unchanged by the translation, and the typing of the translated
body agrees with the source's typing on the parameters and on the variables of the translated
body):

* `deadDs_wfAt`, the width-free part;
* `P4_corrected`: `WfPure ds → deadOKDs ds = true → noStoreDs ds = true → WfPure (deadDs ds)`.

The second condition is needed because the code generator's check reads the typing of the whole
declaration (`declCtx`, from all its binders) and does not check scoping: a use of a variable
outside the scope of its (dropped) binder is typed in the source and not in the target.

Counterpart: CertiRocq's shrink reducer (`LambdaANF/shrink_cps.v`) preserves CertiRocq's
`unique_bindings` and `closed_fundefs`, which exclude out-of-scope uses; `WfPure` states neither.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (PgRel declCtx_eq jpCtx_eq declCtxP finRange_flatMap flatMap_map_alts
  sizeOf_mem_alt wrapAs_eq_map getCode_wrapA all_alts_map2 wcheck_not_op objSigB_decl
  wrapDecl_wrapper mem_wrapDs_left mem_wrapDs_right decl?_wrapDs nmDecl namesP2_nm WfPureAt
  wfPure_iff_at noStoreC noStoreDs noStoreD inFragment_width find?_wrap)

namespace Middle.Dead.Wf

open Middle.Dead

/-! ## The join points, `srcB`, `codeOK`, stores -/

theorem jpList_dead (dr : LetValue .impure → Bool) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N →
      jpList (wrapC (deadC dr c)) = jpList (wrapC c) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [deadC]
    split
    · simp only [wrapC]; rw [jpList, jpList, ih k hk]
    · simp only [wrapC]; rw [ih k hk, jpList]
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [deadC, wrapC]
    rw [jpList, jpList]
    simp only [FunDecl.params, FunDecl.value, FunDecl.fvarId]
    rw [ih v hv, ih k hk]
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [deadC, wrapC]
    rw [deadAs_eq_map, wrapAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [jpList, jpList]
    simp only [Cases.alts]
    apply flatMap_map_alts
    intro a ha
    simp only [Function.comp, getCode_wrapA, getCode_deadA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) ha
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [deadC, wrapC]
    rw [jpList, jpList]
    exact ih k hk
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [deadC, wrapC]
    rw [jpList, jpList]
    exact ih k hk
  | _ => rfl

open SrcCheck in
theorem srcB_dead (dr : LetValue .impure → Bool) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (J : List FVarId),
      srcB J (wrapC c) = true → srcB J (wrapC (deadC dr c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN J h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC] at h
    unfold srcB at h
    simp only [Bool.and_eq_true] at h
    simp only [deadC]
    split
    · simp only [wrapC]
      unfold srcB
      simp only [Bool.and_eq_true]
      exact ⟨h.1, ih k hk J h.2⟩
    · exact ih k hk J h.2
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [deadC, wrapC] at h ⊢
    unfold srcB at h ⊢
    simp only [FunDecl.value, FunDecl.fvarId, Bool.and_eq_true] at h ⊢
    exact ⟨⟨by simpa [jpParams, FunDecl.params] using h.1.1, ih v hv J h.1.2⟩, ih k hk _ h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [deadC, wrapC] at h ⊢
    rw [deadAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [wrapAs_eq_map] at h
    unfold srcB at h ⊢
    simp only [Cases.alts] at h ⊢
    refine all_alts_map2 alts (fun j hj hc => ?_) h
    simp only [Function.comp, getCode_wrapA, getCode_deadA] at hc ⊢
    have hs := sizeOf_alt_lt ⟨tn, rty, dsc, alts⟩ ⟨j, hj⟩
    simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN
    exact ih _ (by simp [Cases.alts] at hs; omega) J hc
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [deadC, wrapC] at h ⊢
    unfold srcB at h ⊢
    exact ih k hk J h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [deadC, wrapC] at h ⊢
    unfold srcB at h ⊢
    exact ih k hk J h
  | _ => exact h

open Middle.Known.Wf (altsOK_eq) in
theorem codeOK_dead (dr : LetValue .impure → Bool) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → codeOK c = true →
      codeOK (deadC dr c) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [codeOK, Bool.and_eq_true] at h
    simp only [deadC]
    split
    · simp only [codeOK, Bool.and_eq_true]; exact ⟨h.1, ih k hk h.2⟩
    · exact ih k hk h.2
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [deadC, codeOK, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv h.1, ih k hk h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [deadC, codeOK] at h ⊢
    rw [deadAs_eq_map, altsOK_eq]
    rw [altsOK_eq] at h
    simp only [Array.toList_map, List.all_map, List.all_eq_true, Function.comp] at h ⊢
    intro a ha
    rw [getCode_deadA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) (h a ha)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [deadC, codeOK] at h ⊢
    exact ih k hk h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [deadC, codeOK] at h ⊢
    exact ih k hk h
  | _ => exact h

theorem noStore_dead (dr : LetValue .impure → Bool) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → noStoreC c = true →
      noStoreC (wrapC (deadC dr c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [noStoreC] at h
    simp only [deadC]
    split
    · simp only [wrapC, noStoreC]; exact ih k hk h
    · exact ih k hk h
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, deadC, noStoreC, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv h.1, ih k hk h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, deadC, noStoreC] at h ⊢
    rw [deadAs_eq_map, wrapAs_eq_map, Array.map_map]
    rcases alts with ⟨l⟩
    simp only [List.map_toArray, Middle.Known.Wf.noStoreAs] at h ⊢
    induction l with
    | nil => rfl
    | cons a l ihl =>
      simp only [List.map_cons, Middle.Known.Wf.noStoreAl, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ihl ?_ h.2⟩
      · rw [Middle.Known.Wf.noStoreA_eq, Function.comp, getCode_wrapA, getCode_deadA]
        rw [Middle.Known.Wf.noStoreA_eq] at h
        have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨a :: l⟩⟩)
          (by show a ∈ (⟨a :: l⟩ : Array (Alt .impure)); simp)
        simp only [Code.cases.sizeOf_spec] at hcN
        exact ih _ (by omega) h.1
      · simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN ⊢
        simp only [Array.mk.sizeOf_spec, List.cons.sizeOf_spec] at hcN ⊢
        omega
  | sset => simp [noStoreC] at h
  | uset => simp [noStoreC] at h
  | _ => exact h

/-! ## The condition and one declaration -/

/-- **The condition of P4 on a declaration**: the self tail calls of the body are unchanged by the
translation, and the typing of the translated body agrees with the source's on the parameters and
the variables of the translated body. -/
def deadOK (dr : LetValue .impure → Bool) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b =>
    (hasSelfTail d.name (wrapC (deadC dr b)) == hasSelfTail d.name (wrapC b)) &&
      (match d.params.toList.mapM (fun p => rtyOf p.type) with
       | .ok tys => (d.params.toList.map (·.fvarId) ++ varsC (wrapC (deadC dr b))).all
           fun y => decide (declCtxP d.params tys (wrapC (deadC dr b)) y =
             declCtxP d.params tys (wrapC b) y)
       | .error _ => true)
  | .extern _ => true

/-- **The condition of P4.** -/
def deadOKDs (ds : Array (Decl .impure)) : Bool := ds.toList.all (deadOK (dropOf ds))

/-- **Dead-let elimination in a declaration keeps `declB`.** -/
theorem declB_dead {R : RtCtx} {Pg Pg' : IProg} (dr : LetValue .impure → Bool)
    (hPg : PgRel Pg Pg') (d : Decl .impure) (hn : deadOK dr d = true)
    (h : declB R Pg (wrapDecl d) = true) : declB R Pg' (wrapDecl (deadDecl dr d)) = true := by
  unfold declB at h ⊢
  cases hv : d.value with
  | extern e => simp [wrapDecl, hv] at h
  | code b =>
    simp only [deadOK, hv, Bool.and_eq_true, beq_iff_eq] at hn
    simp only [wrapDecl, deadDecl, hv] at h ⊢
    have hj : jpList (wrapC (deadC dr b)) = jpList (wrapC b) := jpList_dead dr _ b (Nat.lt_succ_self _)
    simp only [declCtx_eq, jpCtx_eq, hj, hn.1] at h ⊢
    split at h
    · rename_i tys rt htys hrt
      have hc := hn.2
      have htys' : List.mapM (fun p => rtyOf p.type) d.params.toList = .ok tys := htys
      rw [htys'] at hc
      simp only [List.all_eq_true, decide_eq_true_eq, List.mem_append] at hc
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨?_, ?_⟩
      · rw [paramsB_congr (fun y hy => hc y (Or.inl hy))]; exact h.1
      · split
        · rename_i hst
          simp only [hst, ↓reduceIte] at h
          exact chk_dead dr hPg _ b (Nat.lt_succ_self _) h.2 (fun y hy => hc y (Or.inr hy))
        · rename_i hst
          simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
          exact chk_dead dr hPg _ b (Nat.lt_succ_self _) h.2 (fun y hy => hc y (Or.inr hy))
    · cases h

/-! ## The translated programs -/

theorem wrapDs_dead (ds : Array (Decl .impure)) :
    wrapDs (deadDs ds) = ds.toList.map (fun d => wrapDecl (deadDecl (dropOf ds) d)) ++
      goodW.map wrapper := by
  simp [wrapDs, deadDs, List.map_map, Function.comp_def]

theorem decl?_wrapDs_dead (ds : Array (Decl .impure)) (n : Name) :
    (IProg.ofDeclsP (wrapDs (deadDs ds))).decl? n =
      ((ds.toList.find? (fun d => d.name == n)).map (fun d => wrapDecl (deadDecl (dropOf ds) d))).or
        ((goodW.map wrapper).find? (fun d => d.name == n)) := by
  show (wrapDs (deadDs ds)).find? _ = _
  rw [wrapDs_dead, List.find?_append,
    find?_wrap _ (fun d => wrapDecl (deadDecl (dropOf ds) d)) (fun d => rfl)]

theorem code_iff_wrap_dead (dr : LetValue .impure → Bool) (d : Decl .impure) :
    ((∃ b, (wrapDecl d).value = .code b) ↔ (∃ b, (wrapDecl (deadDecl dr d)).value = .code b)) := by
  cases hv : d.value <;> simp [wrapDecl, deadDecl, hv]

/-- **The programs of `wrapDs ds` and `wrapDs (deadDs ds)` have the same signatures.** -/
theorem pgRel_dead (ds : Array (Decl .impure)) :
    PgRel (IProg.ofDeclsP (wrapDs ds)) (IProg.ofDeclsP (wrapDs (deadDs ds))) where
  none_iff f := by
    rw [decl?_wrapDs, decl?_wrapDs_dead]
    cases ds.toList.find? (fun d => d.name == f) <;> simp
  dsome f d h := by
    rw [decl?_wrapDs] at h
    rw [decl?_wrapDs_dead]
    cases e : ds.toList.find? (fun d => d.name == f) with
    | some d0 =>
      rw [e] at h
      simp only [Option.map_some, Option.some_or, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl, code_iff_wrap_dead _ d0⟩
    | none =>
      rw [e] at h
      simp only [Option.map_none, Option.none_or] at h
      exact ⟨d, by simp [h], rfl, rfl, Iff.rfl⟩


/-! ## The wrappers and `InFragment` -/

theorem deadDecl_wrapper (dr : LetValue .impure → Bool) (g : Name) :
    deadDecl dr (wrapper g) = wrapper g := by
  unfold wrapper; split <;> rfl

theorem deadC_wrapBody (dr : LetValue .impure → Bool) (g : Name) :
    deadC dr (wrapBody g) = wrapBody g := rfl

theorem deadC_wrapBodyB (dr : LetValue .impure → Bool) (g : Name) :
    deadC dr (wrapBodyB g) = wrapBodyB g := rfl

theorem deadOK_wrapper (dr : LetValue .impure → Bool) (g : Name) :
    deadOK dr (wrapper g) = true := by
  unfold wrapper
  split <;> simp only [deadOK, LcnfProof.PassB.mkDecl, deadC_wrapBody, deadC_wrapBodyB,
    beq_self_eq_true, decide_true, Bool.true_and] <;> split <;> simp

theorem inFragment_dead {ds : Array (Decl .impure)} (hn : deadOKDs ds = true) (R : RtCtx)
    (h : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    InFragment R (IProg.ofDeclsP (wrapDs (deadDs ds))) (wrapDs (deadDs ds)) = true := by
  simp only [InFragment, List.all_eq_true] at h ⊢
  intro x hx
  rw [wrapDs_dead] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact declB_dead _ (pgRel_dead ds) d (List.all_eq_true.mp hn d hd) (h _ (mem_wrapDs_left hd))
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    have := declB_dead (R := R) (dropOf ds) (pgRel_dead ds) (wrapper g) (deadOK_wrapper _ g)
      (by rw [wrapDecl_wrapper]; exact h _ (mem_wrapDs_right ds hg))
    rwa [deadDecl_wrapper, wrapDecl_wrapper] at this

theorem arity?_dead (ds : Array (Decl .impure)) (g : Name) :
    (IProg.ofDeclsP (wrapDs (deadDs ds))).arity? g = (IProg.ofDeclsP (wrapDs ds)).arity? g := by
  unfold IProg.arity?
  rw [decl?_wrapDs_dead, decl?_wrapDs]
  cases ds.toList.find? (fun d => d.name == g) <;> rfl

theorem rtOfP_dead (ds : Array (Decl .impure)) (w : List ((Name × Nat) × Nat)) (N : NatRep) :
    rtOfP (wrapDs (deadDs ds)) w N = rtOfP (wrapDs ds) w N := by
  unfold rtOfP
  simp only [arity?_dead]

/-! ## The other conjuncts -/

theorem srcProgB_dead (ds : Array (Decl .impure)) (h : srcProgB (wrapDs ds) = true) :
    srcProgB (wrapDs (deadDs ds)) = true := by
  simp only [srcProgB, List.all_eq_true] at h ⊢
  intro x hx
  rw [wrapDs_dead] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have h1 := h _ (mem_wrapDs_left hd)
    cases hv : d.value with
    | extern e => simp [wrapDecl, deadDecl, hv]
    | code b =>
      simp only [wrapDecl, deadDecl, hv] at h1 ⊢
      exact srcB_dead _ _ b (Nat.lt_succ_self _) List.nil h1
  · exact h _ (List.mem_append_right _ hx)

theorem namesP2_dead (ds : Array (Decl .impure)) :
    namesP2 (wrapDs (deadDs ds)) = namesP2 (wrapDs ds) := by
  rw [namesP2_nm, namesP2_nm (wrapDs ds), wrapDs_dead, wrapDs]
  simp [List.map_map, Function.comp_def, wrapDecl, deadDecl]

theorem arB_dead (ds : Array (Decl .impure)) : arB (wrapDs (deadDs ds)) = arB (wrapDs ds) := by
  rw [wrapDs_dead, wrapDs]
  simp only [arB, List.all_append, List.all_map]
  rfl

theorem sigBP_dead (ds : Array (Decl .impure)) :
    E2E.NatE2E.sigBP (wrapDs (deadDs ds)) = E2E.NatE2E.sigBP (wrapDs ds) := by
  unfold E2E.NatE2E.sigBP
  rw [decl?_wrapDs_dead, decl?_wrapDs]
  cases ds.toList.find? (fun d => d.name == LcnfProof.PassB.mainName) with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Option.some_or]
    cases hv : d.value <;> simp [wrapDecl, deadDecl, hv]


theorem wcheck_dead {ds : Array (Decl .impure)} (h : wcheck ds = true) :
    wcheck (deadDs ds) = true := by
  simp only [wcheck, deadDs, Array.toList_map, List.all_map, Bool.and_eq_true,
    List.all_eq_true, Function.comp] at h ⊢
  refine ⟨fun d hd => ?_, fun d hd => h.2 d hd⟩
  have h1 := h.1 d hd
  cases hv : d.value with
  | extern e => simp [deadDecl, hv]
  | code b =>
    simp only [deadDecl, hv] at h1 ⊢
    exact codeOK_dead _ _ b (Nat.lt_succ_self _) h1

/-! ## The width-free statement and `P4_corrected` -/

/-- **P4, the width-free part.** -/
theorem deadDs_wfAt (w : List ((Name × Nat) × Nat)) {ds : Array (Decl .impure)}
    (h : WfPureAt w ds) (hn : deadOKDs ds = true) : WfPureAt w (deadDs ds) where
  wcheck := wcheck_dead h.wcheck
  frag := by
    rw [rtOfP_dead]
    exact inFragment_dead hn _ h.frag
  src := srcProgB_dead ds h.src
  names := by rw [namesP2_dead]; exact h.names
  ar := by rw [arB_dead]; exact h.ar
  sig := by rw [sigBP_dead]; exact h.sig

theorem noStoreD_wrapDs_dead {ds : Array (Decl .impure)} (hn : noStoreDs ds = true) :
    ∀ d ∈ wrapDs (deadDs ds), noStoreD d = true := by
  intro x hx
  rw [wrapDs_dead] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have h1 := List.all_eq_true.mp hn d hd
    cases hv : d.value with
    | extern e => simp [noStoreD, wrapDecl, deadDecl, hv]
    | code b =>
      simp only [hv] at h1
      simp only [noStoreD, wrapDecl, deadDecl, hv]
      exact noStore_dead _ _ b (Nat.lt_succ_self _) h1
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    unfold wrapper; split <;> rfl

/-- **P4 keeps `WfPure`** on programs that satisfy `deadOKDs` and whose bodies have no store. -/
theorem P4_corrected (ds : Array (Decl .impure)) (h : Pipeline.Spec.WfPure ds)
    (hn : deadOKDs ds = true) (hs : noStoreDs ds = true) :
    Pipeline.Spec.WfPure (deadDs ds) := by
  have h2 := deadDs_wfAt _ ((wfPure_iff_at ds).mp h) hn
  exact (wfPure_iff_at _).mpr ⟨h2.wcheck, inFragment_width (noStoreD_wrapDs_dead hs) h2.frag,
    h2.src, h2.names, h2.ar, h2.sig⟩

end Middle.Dead.Wf
