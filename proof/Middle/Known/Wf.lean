import Middle.Known.WfShape

/-!
# The known-call pass P1 and the conjuncts of `WfPure`

`WfPure ds` alone does not imply `WfPure (knownDs ds)`: the pass can create a self tail call, and
the emitter's check then refuses the other, non-tail, self calls of the declaration. This file
proves the lemmas for the theorem `P1_corrected3` (`WfSelf3.lean`), which has two conditions:

* `declB_known`: the translation of a declaration keeps the check `declB` if it creates no call of
  the declaration in its own body (`selfOK`, computed by `selfHitC`);
* `wcheck_known`, `srcProgB_known`, `namesP2_known`, `arB_known`, `sigBP_known`: the other
  conjuncts of `WfPure` carry over from `ds` to `knownDs ds`;
* `WfPureAt w` is `WfPure` at the emitter's widths `w` (`wfPure_iff_at`). `inFragment_width`: on
  code without `sset` and `uset` (`noStoreDs`) the fragment check does not depend on the widths,
  which the emitter chooses per program (`EmitRelN.widthsN`).

Counterpart: the λANF passes of CertiRocq preserve CertiRocq's invariants `unique_bindings` and
`closed_fundefs` (CertiRocq's `correct_rel` with equal pre- and postcondition). `WfPure` is the
code generator's fragment check instead, which has no counterpart there.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW

namespace Middle.Known.Wf

/-! ## The conditions -/

/-- The translation of the declaration's body (arities `ar`) creates no call of the declaration
itself. -/
def selfOK (ar : Name → Option Nat) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => !selfHitC ar d.name List.nil b
  | .extern _ => true

/-- **The condition of P1**: the known-call pass creates no call of a declaration in its own
body. -/
def noSelfCallDs (ds : Array (Decl .impure)) : Bool := ds.toList.all (selfOK (arOf ds))

/-! ## One declaration -/

/-- `declCtx` through the parameters only. -/
def declCtxP (ps : Array (Param .impure)) (tys : List RTy) (body : Code .impure) : Ctx :=
  fun x => (((ps.toList.map (·.fvarId)).zip tys) ++ ctxList body).lookup x

theorem declCtx_eq (d : Decl .impure) (tys : List RTy) (body : Code .impure) :
    declCtx d tys body = declCtxP d.params tys body := rfl

theorem declCtxP_congr {b b' : Code .impure} (h : ctxList b' = ctxList b)
    (ps : Array (Param .impure)) (tys : List RTy) : declCtxP ps tys b' = declCtxP ps tys b := by
  unfold declCtxP; rw [h]

theorem jpCtx_eq (body : Code .impure) : jpCtx body = fun x => (jpList body).lookup x := rfl

/-- **The known-call translation of a declaration keeps `declB`.** -/
theorem declB_known {R : RtCtx} {Pg Pg' : IProg} (ar : Name → Option Nat) (hPg : PgRel Pg Pg')
    (hrn : ∀ f n, ar f = some n → rn f = f ∧ ∀ dd, objSigB Pg f = some dd → dd.params.size = n)
    (d : Decl .impure) (hn : selfOK ar d = true) (h : declB R Pg (wrapDecl d) = true) :
    declB R Pg' (wrapDecl (knownDecl ar d)) = true := by
  unfold declB at h ⊢
  cases hv : d.value with
  | extern e => simp [wrapDecl, hv] at h
  | code b =>
    simp only [selfOK, hv, Bool.not_eq_true'] at hn
    simp only [wrapDecl, knownDecl, hv] at h ⊢
    have hc : ctxList (wrapC (knownC ar List.nil b)) = ctxList (wrapC b) :=
      ctxList_known ar _ b (Nat.lt_succ_self _) List.nil
    have hj : jpList (wrapC (knownC ar List.nil b)) = jpList (wrapC b) :=
      jpList_known ar _ b (Nat.lt_succ_self _) List.nil
    have hs : hasSelfTail d.name (wrapC (knownC ar List.nil b)) = hasSelfTail d.name (wrapC b) :=
      hasSelfTail_known ar d.name _ b (Nat.lt_succ_self _) List.nil hn
    simp only [declCtx_eq, jpCtx_eq, declCtxP_congr hc, hj, hs] at h ⊢
    split at h
    · rename_i tys rt htys hrt
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      split
      · rename_i hst
        simp only [hst, ↓reduceIte] at h
        exact chk_known ar (fun s ps e => by cases e; rfl) hPg hrn _ b (Nat.lt_succ_self _) List.nil
          (fun e he => by cases he) hn h.2
      · rename_i hst
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
        exact chk_known ar (self := d.name) (fun s ps e => by cases e) hPg hrn _ b
          (Nat.lt_succ_self _) List.nil (fun e he => by cases he) hn h.2
    · cases h

/-! ## The translated programs -/

theorem wrapDs_knownDs (ds : Array (Decl .impure)) :
    wrapDs (knownDs ds) = ds.toList.map (fun d => wrapDecl (knownDecl (arOf ds) d)) ++
      goodW.map wrapper := by
  simp [wrapDs, knownDs, List.map_map, Function.comp_def]

theorem find?_wrap (l : List (Decl .impure)) (g : Decl .impure → Decl .impure)
    (hg : ∀ d, (g d).name = d.name) (n : Name) :
    (l.map g).find? (fun d => d.name == n) = (l.find? (fun d => d.name == n)).map g := by
  rw [List.find?_map]
  congr 2
  funext d
  simp [Function.comp, hg]

theorem decl?_wrapDs_known (ds : Array (Decl .impure)) (n : Name) :
    (IProg.ofDeclsP (wrapDs (knownDs ds))).decl? n =
      ((ds.toList.find? (fun d => d.name == n)).map (fun d => wrapDecl (knownDecl (arOf ds) d))).or
        ((goodW.map wrapper).find? (fun d => d.name == n)) := by
  show (wrapDs (knownDs ds)).find? _ = _
  rw [wrapDs_knownDs, List.find?_append,
    find?_wrap _ (fun d => wrapDecl (knownDecl (arOf ds) d)) (fun d => rfl)]

theorem decl?_wrapDs (ds : Array (Decl .impure)) (n : Name) :
    (IProg.ofDeclsP (wrapDs ds)).decl? n =
      ((ds.toList.find? (fun d => d.name == n)).map wrapDecl).or
        ((goodW.map wrapper).find? (fun d => d.name == n)) := by
  show (wrapDs ds).find? _ = _
  rw [wrapDs, List.find?_append, find?_wrap _ wrapDecl (fun d => rfl)]

theorem code_iff_wrap_known (ar : Name → Option Nat) (d : Decl .impure) :
    ((∃ b, (wrapDecl d).value = .code b) ↔ (∃ b, (wrapDecl (knownDecl ar d)).value = .code b)) := by
  cases hv : d.value <;> simp [wrapDecl, knownDecl, hv]

/-- **The programs of `wrapDs ds` and `wrapDs (knownDs ds)` have the same signatures.** -/
theorem pgRel_known (ds : Array (Decl .impure)) :
    PgRel (IProg.ofDeclsP (wrapDs ds)) (IProg.ofDeclsP (wrapDs (knownDs ds))) where
  none_iff f := by
    rw [decl?_wrapDs, decl?_wrapDs_known]
    cases ds.toList.find? (fun d => d.name == f) <;> simp
  dsome f d h := by
    rw [decl?_wrapDs] at h
    rw [decl?_wrapDs_known]
    cases e : ds.toList.find? (fun d => d.name == f) with
    | some d0 =>
      rw [e] at h
      simp only [Option.map_some, Option.some_or, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl, code_iff_wrap_known _ d0⟩
    | none =>
      rw [e] at h
      simp only [Option.map_none, Option.none_or] at h
      exact ⟨d, by simp [h], rfl, rfl, Iff.rfl⟩

/-! ## Names with an arity -/

theorem goodW_natOps : goodW.all (fun g => AsmNat.natOps.any (fun op => op.name == g)) = true := by
  decide +kernel

theorem rn_of_not_op {f : Name} (h : AsmNat.natOps.any (fun op => op.name == f) = false) :
    rn f = f := by
  unfold rn
  split
  · rename_i hc
    have := List.all_eq_true.mp goodW_natOps f (List.contains_iff_mem.mp hc)
    rw [h] at this; cases this
  · rfl

theorem bad_of_not_op {f : Name} (h : AsmNat.natOps.any (fun op => op.name == f) = false) :
    bad f = false := by
  simp [bad, h]

theorem wcheck_not_op {ds : Array (Decl .impure)} (h : wcheck ds = true) {d : Decl .impure}
    (hd : d ∈ ds.toList) : AsmNat.natOps.any (fun op => op.name == d.name) = false := by
  simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 d hd
  simp only [Bool.not_eq_true'] at this
  exact this.1

theorem arOf_some {ds : Array (Decl .impure)} {f : Name} {n : Nat} (h : arOf ds f = some n) :
    ∃ d, ds.toList.find? (fun d => d.name == f) = some d ∧ d.params.size = n := by
  unfold arOf LcnfProof.Impure.IProg.arity? at h
  simp only [LcnfProof.PassB.progOfDecls] at h
  rw [← Array.find?_toList] at h
  cases e : ds.toList.find? (fun d => d.name == f) with
  | none => rw [e] at h; cases h
  | some d => rw [e] at h; cases h; exact ⟨d, rfl, rfl⟩

theorem objSigB_decl {Pg : IProg} {f : Name} {dd : Decl .impure} (h : objSigB Pg f = some dd) :
    Pg.decl? f = some dd := by
  unfold objSigB sigB at h
  split at h
  · rename_i x hx
    split at hx
    · rename_i d0 hd0
      split at hx
      · split at hx
        · simp only [Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          split at h
          · simp only [Option.some.injEq] at h; subst h; exact hd0
          · cases h
        · cases hx
      · cases hx
    · cases hx
  · cases h

/-- The hypothesis `hrn` of `chk_known` for the arities of the source program. -/
theorem hrn_known {ds : Array (Decl .impure)} (hw : wcheck ds = true) :
    ∀ f n, arOf ds f = some n → rn f = f ∧
      ∀ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) f = some dd → dd.params.size = n := by
  intro f n h
  obtain ⟨d, hd, hn⟩ := arOf_some h
  have hmem := List.mem_of_find?_eq_some hd
  have hname : d.name = f := by simpa using List.find?_some hd
  have hop := wcheck_not_op hw hmem
  rw [hname] at hop
  refine ⟨rn_of_not_op hop, fun dd hdd => ?_⟩
  have := objSigB_decl hdd
  rw [decl?_wrapDs, hd] at this
  simp only [Option.map_some, Option.some_or, Option.some.injEq] at this
  subst this
  exact hn

theorem bad_known {ds : Array (Decl .impure)} (hw : wcheck ds = true) :
    ∀ f n, arOf ds f = some n → bad f = false := by
  intro f n h
  obtain ⟨d, hd, -⟩ := arOf_some h
  have hname : d.name = f := by simpa using List.find?_some hd
  have hop := wcheck_not_op hw (List.mem_of_find?_eq_some hd)
  rw [hname] at hop
  exact bad_of_not_op hop

/-! ## The wrappers -/

theorem wrapDecl_wrapper (g : Name) : wrapDecl (wrapper g) = wrapper g := by
  unfold wrapper; split <;> rfl

theorem knownDecl_wrapper (ar : Name → Option Nat) (g : Name) :
    knownDecl ar (wrapper g) = wrapper g := by
  unfold wrapper; split <;> rfl

theorem selfOK_wrapper (ar : Name → Option Nat) (g : Name) : selfOK ar (wrapper g) = true := by
  unfold wrapper; split <;> rfl

/-! ## `InFragment` -/

theorem mem_wrapDs_left {ds : Array (Decl .impure)} {d : Decl .impure} (h : d ∈ ds.toList) :
    wrapDecl d ∈ wrapDs ds :=
  List.mem_append_left _ (List.mem_map_of_mem h)

theorem mem_wrapDs_right (ds : Array (Decl .impure)) {g : Name} (h : g ∈ goodW) :
    wrapper g ∈ wrapDs ds :=
  List.mem_append_right _ (List.mem_map_of_mem h)

/-- **The width-free part for `InFragment`**: for every runtime context. -/
theorem inFragment_known {ds : Array (Decl .impure)} (hw : wcheck ds = true)
    (hn : noSelfCallDs ds = true) (R : RtCtx)
    (h : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    InFragment R (IProg.ofDeclsP (wrapDs (knownDs ds))) (wrapDs (knownDs ds)) = true := by
  simp only [InFragment, List.all_eq_true] at h ⊢
  intro x hx
  rw [wrapDs_knownDs] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact declB_known _ (pgRel_known ds) (hrn_known hw) d (List.all_eq_true.mp hn d hd)
      (h _ (mem_wrapDs_left hd))
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    have := declB_known (R := R) (arOf ds) (pgRel_known ds) (hrn_known hw) (wrapper g)
      (selfOK_wrapper _ g) (by rw [wrapDecl_wrapper]; exact h _ (mem_wrapDs_right ds hg))
    rwa [knownDecl_wrapper, wrapDecl_wrapper] at this

theorem arity?_known (ds : Array (Decl .impure)) (g : Name) :
    (IProg.ofDeclsP (wrapDs (knownDs ds))).arity? g = (IProg.ofDeclsP (wrapDs ds)).arity? g := by
  unfold IProg.arity?
  rw [decl?_wrapDs_known, decl?_wrapDs]
  cases ds.toList.find? (fun d => d.name == g) <;> rfl

theorem rtOfP_known (ds : Array (Decl .impure)) (w : List ((Name × Nat) × Nat)) (N : NatRep) :
    rtOfP (wrapDs (knownDs ds)) w N = rtOfP (wrapDs ds) w N := by
  unfold rtOfP
  simp only [arity?_known]

/-! ## The other conjuncts -/

open SrcCheck in
theorem srcProgB_known (ds : Array (Decl .impure)) (h : srcProgB (wrapDs ds) = true) :
    srcProgB (wrapDs (knownDs ds)) = true := by
  simp only [srcProgB, List.all_eq_true] at h ⊢
  intro x hx
  rw [wrapDs_knownDs] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have h1 := h _ (mem_wrapDs_left hd)
    cases hv : d.value with
    | extern e => simp [wrapDecl, knownDecl, hv]
    | code b =>
      simp only [wrapDecl, knownDecl, hv] at h1 ⊢
      exact srcB_known _ _ b (Nat.lt_succ_self _) List.nil List.nil (fun e he => by cases he) h1
  · exact h _ (List.mem_append_right _ hx)

/-- A declaration that carries only a name. -/
def nmDecl (n : Name) : Decl .impure := LcnfProof.PassB.mkDecl n List.nil (.return ⟨.anonymous⟩)

theorem namesP2_nm (l : List (Decl .impure)) :
    namesP2 l = namesP2 (l.map (fun d => nmDecl d.name)) := by
  simp [namesP2, namesB2, List.all_map, List.map_map, Function.comp_def, nmDecl,
    LcnfProof.PassB.mkDecl]

theorem namesP2_known (ds : Array (Decl .impure)) :
    namesP2 (wrapDs (knownDs ds)) = namesP2 (wrapDs ds) := by
  rw [namesP2_nm, namesP2_nm (wrapDs ds), wrapDs_knownDs, wrapDs]
  simp [List.map_map, Function.comp_def, wrapDecl, knownDecl]

theorem arB_known (ds : Array (Decl .impure)) : arB (wrapDs (knownDs ds)) = arB (wrapDs ds) := by
  rw [wrapDs_knownDs, wrapDs]
  simp only [arB, List.all_append, List.all_map]
  rfl

theorem sigBP_known (ds : Array (Decl .impure)) :
    E2E.NatE2E.sigBP (wrapDs (knownDs ds)) = E2E.NatE2E.sigBP (wrapDs ds) := by
  unfold E2E.NatE2E.sigBP
  rw [decl?_wrapDs_known, decl?_wrapDs]
  cases ds.toList.find? (fun d => d.name == LcnfProof.PassB.mainName) with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Option.some_or]
    cases hv : d.value <;> simp [wrapDecl, knownDecl, hv]

theorem wcheck_known {ds : Array (Decl .impure)} (h : wcheck ds = true) :
    wcheck (knownDs ds) = true := by
  have hb := bad_known h
  simp only [wcheck, knownDs, Array.toList_map, List.all_map, Bool.and_eq_true,
    List.all_eq_true, Function.comp] at h ⊢
  refine ⟨fun d hd => ?_, fun d hd => h.2 d hd⟩
  have h1 := h.1 d hd
  cases hv : d.value with
  | extern e => simp [knownDecl, hv]
  | code b =>
    simp only [knownDecl, hv] at h1 ⊢
    exact codeOK_known _ hb _ b (Nat.lt_succ_self _) List.nil h1

/-! ## The width-free statement -/

/-- **`WfPure` at the widths `w`**: the six conjuncts of `Pipeline.Spec.WfPure`, with the emitter's
fragment check at the runtime context of the widths `w` instead of the widths the emitter
chooses for `ds` (`EmitRelN.widthsN ds`). -/
structure WfPureAt (w : List ((Name × Nat) × Nat)) (ds : Array (Decl .impure)) : Prop where
  wcheck : wcheck ds = true
  frag : InFragment (rtOfP (wrapDs ds) w) (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true
  src : srcProgB (wrapDs ds) = true
  names : namesP2 (wrapDs ds) = true
  ar : arB (wrapDs ds) = true
  sig : E2E.NatE2E.sigBP (wrapDs ds) = true

theorem wfPure_iff_at (ds : Array (Decl .impure)) :
    Pipeline.Spec.WfPure ds ↔ WfPureAt (E2E.NatE2E.EmitRelN.widthsN ds) ds :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-- **P1, the width-free part**: at every choice of the widths, the known-call pass keeps the six
conjuncts of `WfPure`, on programs where no declaration partially applies itself. -/
theorem knownDs_wfAt (w : List ((Name × Nat) × Nat)) {ds : Array (Decl .impure)}
    (h : WfPureAt w ds) (hn : noSelfCallDs ds = true) : WfPureAt w (knownDs ds) where
  wcheck := wcheck_known h.wcheck
  frag := by
    rw [rtOfP_known]
    exact inFragment_known h.wcheck hn _ h.frag
  src := srcProgB_known ds h.src
  names := by rw [namesP2_known]; exact h.names
  ar := by rw [arB_known]; exact h.ar
  sig := by rw [sigBP_known]; exact h.sig

/-! ## Programs without stores: the check does not read the widths -/

mutual
/-- The code has no `sset` and no `uset` (so the emitter's check reads no width). -/
def noStoreC : Code .impure → Bool
  | .let _ k => noStoreC k
  | .jp (.mk _ _ _ _ v) k => noStoreC v && noStoreC k
  | .cases (.mk _ _ _ alts) => noStoreAs alts
  | .uset .. => false
  | .sset .. => false
  | _ => true

def noStoreAs : Array (Alt .impure) → Bool
  | ⟨l⟩ => noStoreAl l

def noStoreAl : List (Alt .impure) → Bool
  | [] => true
  | a :: l => noStoreA a && noStoreAl l

def noStoreA : Alt .impure → Bool
  | .alt _ _ c _ => noStoreC c
  | .ctorAlt _ c _ => noStoreC c
  | .default c => noStoreC c
end

/-- No declaration body has a store. -/
def noStoreDs (ds : Array (Decl .impure)) : Bool :=
  ds.toList.all fun d => match d.value with
    | .code b => noStoreC b
    | .extern _ => true

theorem noStoreA_eq (a : Alt .impure) : noStoreA a = noStoreC a.getCode := by
  cases a <;> rfl

theorem noStoreAs_get {alts : Array (Alt .impure)} (h : noStoreAs alts = true) :
    ∀ j (hj : j < alts.size), noStoreC alts[j].getCode = true := by
  rcases alts with ⟨l⟩
  simp only [noStoreAs] at h
  intro j hj
  simp only [List.getElem_toArray]
  simp only [List.size_toArray] at hj
  induction l generalizing j with
  | nil => cases hj
  | cons a l ih =>
    simp only [noStoreAl, Bool.and_eq_true] at h
    cases j with
    | zero => simpa [noStoreA_eq] using h.1
    | succ j => exact ih h.2 j (by simp at hj; omega) (by simp at hj; omega)

theorem noStoreAs_mem {alts : Array (Alt .impure)} (h : noStoreAs alts = true) {a : Alt .impure}
    (ha : a ∈ alts) : noStoreC a.getCode = true := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ha
  exact noStoreAs_get h j hj

theorem chainB_noStore (R : RtCtx) (Γ : Ctx) (x : FVarId) (i : CtorInfo) (keys : List Nat)
    {k : Code .impure} (h : noStoreC k = true) : chainB R Γ x i keys k = some k := by
  cases k with
  | sset => simp [noStoreC] at h
  | uset => simp [noStoreC] at h
  | jp d k => obtain ⟨⟩ := d; simp [chainB]
  | cases cs => obtain ⟨⟩ := cs; simp [chainB]
  | _ => simp [chainB]

theorem chk_let_R {R R' : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} (d : LetDecl .impure) (k : Code .impure)
    (hk : noStoreC k = true)
    (hrec : chkB false R Pg sl Δ rt Γ k = true → chkB false R' Pg sl Δ rt Γ k = true)
    (h : chkB false R Pg sl Δ rt Γ (.let d k) = true) :
    chkB false R' Pg sl Δ rt Γ (.let d k) = true := by
  unfold chkB at h ⊢
  split at h
  · rename_i f args hh heq
    rcases sl with _ | ⟨s, ps⟩
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hrec h.2⟩
    · simp only at h ⊢
      by_cases hfs : f = s
      · simp only [hfs, ↓reduceIte] at h ⊢
        exact h
      · simp only [hfs, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, hrec h.2⟩
  · rename_i i args hh heq
    split
    · rename_i hc
      simp only [hc, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hrec h.2⟩
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      split at h2
      · rename_i k1 hk1
        rw [chainB_noStore R Γ _ i _ hk] at hk1
        cases hk1
        split
        · rename_i k3 hk3
          rw [chainB_noStore R' Γ _ i _ hk] at hk3
          cases hk3; exact hrec h2
        · rename_i hk3
          rw [chainB_noStore R' Γ _ i _ hk] at hk3; cases hk3
      · cases h2
  · split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hrec h.2⟩
    · split at h
      · simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, hrec h.2⟩
      · cases h
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hrec h.2⟩
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hrec h.2⟩
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hrec h.2⟩
  · split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hrec h.2⟩
    · cases h
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hrec h.2⟩
  · split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hrec h.2⟩
    · cases h
  · cases h

/-- **On code without stores, the emitter's check does not depend on the runtime context.** -/
theorem chk_width {R R' : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → noStoreC c = true →
      chkB false R Pg sl Δ rt Γ c = true → chkB false R' Pg sl Δ rt Γ c = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN hn h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [noStoreC] at hn
    exact chk_let_R d k hn (ih k hk hn) h
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [noStoreC, Bool.and_eq_true] at hn
    unfold chkB at h ⊢
    simp only [FunDecl.params, FunDecl.fvarId, FunDecl.value] at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ih v hv hn.1 h.1.2⟩, ih k hk hn.2 h.2⟩
    · cases h
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [noStoreC] at hn
    unfold chkB at h ⊢
    simp only [Cases.discr, Cases.alts, Cases.typeName] at h ⊢
    have hall : (List.finRange alts.size).all
        (fun j => chkB false R Pg sl Δ rt Γ alts[j].getCode) = true →
        (List.finRange alts.size).all
          (fun j => chkB false R' Pg sl Δ rt Γ alts[j].getCode) = true := by
      intro hh
      rw [finRange_all_iff] at hh ⊢
      intro j
      have hs := sizeOf_alt_lt ⟨tn, rty, dsc, alts⟩ j
      simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN
      have := ih alts[j.1].getCode (by simp [Cases.alts] at hs; omega) (noStoreAs_get hn j j.2)
      simpa using this (by simpa using hh j)
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hall h.2⟩
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hall h.2⟩
    · cases h
  | sset => simp [noStoreC] at hn
  | uset => simp [noStoreC] at hn
  | _ =>
    unfold chkB at h ⊢
    exact h

/-- The declaration's body has no store. -/
def noStoreD (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => noStoreC b
  | .extern _ => true

theorem declB_width {R R' : RtCtx} {Pg : IProg} {d : Decl .impure} (hn : noStoreD d = true)
    (h : declB R Pg d = true) : declB R' Pg d = true := by
  unfold declB at h ⊢
  cases hv : d.value with
  | extern e => simp [hv] at h
  | code b =>
    simp only [noStoreD, hv] at hn
    simp only [hv] at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      split
      · rename_i hst
        simp only [hst, ↓reduceIte] at h
        exact chk_width _ b (Nat.lt_succ_self _) hn h.2
      · rename_i hst
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
        exact chk_width _ b (Nat.lt_succ_self _) hn h.2
    · cases h

theorem inFragment_width {R R' : RtCtx} {Pg : IProg} {l : List (Decl .impure)}
    (hn : ∀ d ∈ l, noStoreD d = true) (h : InFragment R Pg l = true) : InFragment R' Pg l = true := by
  simp only [InFragment, List.all_eq_true] at h ⊢
  exact fun d hd => declB_width (hn d hd) (h d hd)

theorem noStore_known (ar : Name → Option Nat) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K, noStoreC c = true →
      noStoreC (wrapC (knownC ar K c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC, noStoreC] at h ⊢
    exact ih k hk _ h
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC, noStoreC, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv _ h.1, ih k hk _ h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, knownC, noStoreC] at h ⊢
    rw [knownAs_eq_map, wrapAs_eq_map, Array.map_map]
    rcases alts with ⟨l⟩
    simp only [List.map_toArray, noStoreAs] at h ⊢
    induction l with
    | nil => rfl
    | cons a l ihl =>
      simp only [List.map_cons, noStoreAl, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ihl ?_ h.2⟩
      · rw [noStoreA_eq, Function.comp, getCode_wrapA, getCode_knownA]
        rw [noStoreA_eq] at h
        have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨a :: l⟩⟩)
          (by show a ∈ (⟨a :: l⟩ : Array (Alt .impure)); simp)
        simp only [Code.cases.sizeOf_spec] at hcN
        exact ih _ (by omega) K h.1
      · simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN ⊢
        simp only [Array.mk.sizeOf_spec, List.cons.sizeOf_spec] at hcN ⊢
        omega
  | sset => simp [noStoreC] at h
  | uset => simp [noStoreC] at h
  | _ => exact h

theorem noStoreD_wrapDs_known {ds : Array (Decl .impure)} (hn : noStoreDs ds = true) :
    ∀ d ∈ wrapDs (knownDs ds), noStoreD d = true := by
  intro x hx
  rw [wrapDs_knownDs] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have h1 := List.all_eq_true.mp hn d hd
    cases hv : d.value with
    | extern e => simp [noStoreD, wrapDecl, knownDecl, hv]
    | code b =>
      simp only [hv] at h1
      simp only [noStoreD, wrapDecl, knownDecl, hv]
      exact noStore_known _ _ b (Nat.lt_succ_self _) List.nil h1
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    unfold wrapper; split <;> rfl

/-- **P1, corrected statement** (the pinned `P1_statement` is false,
`Middle.M4.WfCex.not_P1_statement`): on a program where no declaration partially applies itself
and no body has a store, the known-call pass keeps `WfPure`. -/
theorem P1_corrected (ds : Array (Decl .impure)) (h : Pipeline.Spec.WfPure ds)
    (hn : noSelfCallDs ds = true) (hs : noStoreDs ds = true) :
    Pipeline.Spec.WfPure (knownDs ds) := by
  have h2 := knownDs_wfAt _ ((wfPure_iff_at ds).mp h) hn
  exact (wfPure_iff_at _).mpr ⟨h2.wcheck, inFragment_width (noStoreD_wrapDs_known hs) h2.frag,
    h2.src, h2.names, h2.ar, h2.sig⟩

end Middle.Known.Wf
