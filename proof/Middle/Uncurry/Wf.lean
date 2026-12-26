import Middle.Uncurry.WfShape

/-!
# Uncurrying P2 (`uncurryDsP PB false`) preserves `WfPure`

`WfPure` alone is not preserved: a saturated application of a known partial application of the
builtin `Nat.beq` becomes a direct call whose `UInt8` result the check refuses at an object binder.
This file proves preservation under the decidable condition `noBadCallDs ds` (`badHitC`: the
translation creates no call of a builtin, no known call of the declaration itself, and the
declaration does not call itself as a wrapper):

* `uncurryDs_wfAt`, the width-free part: at every choice `w` of the emitter's widths,
  `WfPureAt w ds → WfPureAt w (uncurryDsP PB false ds)`;
* `P2_corrected`: `WfPure ds → noBadCallDs ds = true → noStoreDs ds = true →
  WfPure (uncurryDsP PB false ds)`.

The facts of the entries that a wrapper call records, which `WfC.chk_trC` takes as hypotheses, come
from the check of the wrapper's own declaration in the source (`wrap_hW1`, `wrap_hW2`).

Counterpart: CertiRocq's uncurrying (its `LambdaANF/uncurry.v`, theorem `uncurry_correct`) preserves
CertiRocq's `unique_bindings` and `closed_fundefs`; `WfPure` is the code generator's fragment check
instead, which has no counterpart there.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (PgRel declCtx_eq jpCtx_eq declCtxP declCtxP_congr find?_wrap
  goodW_natOps rn_of_not_op bad_of_not_op wcheck_not_op objSigB_decl wrapDecl_wrapper
  mem_wrapDs_left mem_wrapDs_right decl?_wrapDs nmDecl namesP2_nm WfPureAt wfPure_iff_at
  noStoreC noStoreDs noStoreD inFragment_width objSigB_some)

namespace Middle.Uncurry.Wf

open Middle.Uncurry Middle.M4.Uncurry

/-- The source program of the pass (`progP PB ds`, with pass B's builtins). -/
abbrev PU (ds : Array (Decl .impure)) : LcnfProof.Impure.IProg := Middle.M4.progP Middle.M4.PB ds

theorem uncurryDsP_false (ds : Array (Decl .impure)) :
    uncurryDsP Middle.M4.PB false ds = ds.map (trDecl (PU ds) List.nil) := by
  simp [uncurryDsP, stabOfP, specDecls]

/-! ## The condition -/

/-- The translation of the declaration's body creates no refused call (`badHitC`). -/
def selfOKU (P : LcnfProof.Impure.IProg) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => !badHitC P d.name List.nil b
  | .extern _ => true

/-- **The condition of P2**: no declaration's translation creates a refused call. -/
def noBadCallDs (ds : Array (Decl .impure)) : Bool := ds.toList.all (selfOKU (PU ds))

/-! ## One declaration -/

/-- **Uncurrying a declaration keeps `declB`** (`WfC.declB_trC` at the empty table). -/
theorem declB_tr {R : RtCtx} {Pg Pg' : IProg} (P : LcnfProof.Impure.IProg) (hPg : PgRel Pg Pg')
    (hrn : ∀ f n, (P.decl? f).isSome → P.arity? f = some n →
      rn f = f ∧ ∀ dd, objSigB Pg f = some dd → dd.params.size = n)
    (hW1 : ∀ g w, wrapOf P List.nil g = some w → ∃ dd, objSigB Pg (rn w.g₂) = some dd)
    (hW2 : ∀ (Γ : Ctx) g w (d : LetDecl .impure) act, wrapOf P List.nil g = some w →
      fapB Pg Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true)
    (d : Decl .impure) (hn : selfOKU P d = true) (h : declB R Pg (wrapDecl d) = true) :
    declB R Pg' (wrapDecl (trDecl P List.nil d)) = true := by
  unfold declB at h ⊢
  cases hv : d.value with
  | extern e => simp [wrapDecl, hv] at h
  | code b =>
    simp only [selfOKU, hv, Bool.not_eq_true'] at hn
    simp only [wrapDecl, trDecl, hv] at h ⊢
    have hc : ctxList (wrapC (trC P List.nil List.nil b)) = ctxList (wrapC b) :=
      ctxList_tr P _ b (Nat.lt_succ_self _) List.nil
    have hj : jpList (wrapC (trC P List.nil List.nil b)) = jpList (wrapC b) :=
      jpList_tr P _ b (Nat.lt_succ_self _) List.nil
    have hs : hasSelfTail d.name (wrapC (trC P List.nil List.nil b)) =
        hasSelfTail d.name (wrapC b) :=
      hasSelfTail_tr P d.name _ b (Nat.lt_succ_self _) List.nil (fun e he => by cases he) hn
    simp only [declCtx_eq, jpCtx_eq, declCtxP_congr hc, hj, hs] at h ⊢
    split at h
    · rename_i tys rt htys hrt
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      split
      · rename_i hst
        simp only [hst, ↓reduceIte] at h
        exact chk_tr P (fun s ps e => by cases e; rfl) hPg hrn hW1 (hW2 _) _ b
          (Nat.lt_succ_self _) List.nil (fun e he => by cases he) hn h.2
      · rename_i hst
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
        exact chk_tr (self := d.name) P (fun s ps e => by cases e) hPg hrn hW1 (hW2 _) _ b
          (Nat.lt_succ_self _) List.nil (fun e he => by cases he) hn h.2
    · cases h

/-! ## The wrappers of the source -/

theorem decl?_PU (ds : Array (Decl .impure)) (g : Name) :
    (PU ds).decl? g = ds.toList.find? (fun d => d.name == g) := by
  show ds.find? _ = _
  rw [← Array.find?_toList]

theorem wrapOf_some {ds : Array (Decl .impure)} {g : Name} {w : Wrap}
    (h : wrapOf (PU ds) List.nil g = some w) :
    ∃ dg d0 r hh, ds.toList.find? (fun d => d.name == g) = some dg ∧
      dg.value = .code (.let d0 (.return r)) ∧ d0.value = .pap w.g₂ w.zs hh ∧
      w.ps = LcnfProof.Impure.declParams dg := by
  unfold wrapOf at h
  rw [decl?_PU] at h
  split at h
  · rename_i dg hdg
    split at h
    · rename_i b hb
      unfold wrapOfBody at h
      split at h
      · rename_i d0 r
        split at h
        · rename_i g₂ zs hh hv
          split at h
          · cases h
            exact ⟨dg, d0, r, hh, hdg, hb, hv, rfl⟩
          · cases h
        · cases h
      · split at h
        · split at h
          · simp at h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- What the check of a wrapper declaration `g x̄ := let r := pap g₂ zs; return r` gives: its
parameter typing, an object signature of `g₂`, object arguments `zs`. -/
theorem wrapper_check {R : RtCtx} {Pg : IProg} {dg : Decl .impure} {d0 : LetDecl .impure}
    {r : FVarId} {g₂ : Name} {zs : Array (Arg .impure)} {hh : Purity.impure = Purity.impure}
    (hv : dg.value = .code (.let d0 (.return r))) (hd0 : d0.value = .pap g₂ zs hh)
    (h : declB R Pg (wrapDecl dg) = true) :
    ∃ tys Γg, dg.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧
      paramsB Γg dg.params tys = true ∧ (∃ dd, objSigB Pg (rn g₂) = some dd) ∧
      ∀ a ∈ zs.toList, argObjB Γg a = true := by
  unfold declB at h
  simp only [wrapDecl, hv, wrapC, hd0, wrapLV] at h
  split at h
  · rename_i tys rt htys hrt
    simp only [Bool.and_eq_true] at h
    refine ⟨tys, _, htys, h.1, ?_⟩
    have h2 := h.2
    have hst : hasSelfTail dg.name (Code.let { d0 with value := .pap (rn g₂) zs }
        (Code.return r)) = false := by
      unfold hasSelfTail; unfold hasSelfTail; rfl
    rw [hst] at h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    unfold chkB at h2
    simp only at h2
    split at h2
    · rename_i dd hdd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨⟨dd, hdd⟩, fun a ha => List.all_eq_true.mp h2.1.2 a ha⟩
    · cases h2
  · cases h

theorem mem_zip_index {α β : Type} {l : List α} {l' : List β} {x : α} {y : β}
    (h : (x, y) ∈ l.zip l') : ∃ i, ∃ (h1 : i < l.length) (h2 : i < l'.length), l[i] = x ∧ l'[i] = y := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  simp only [List.length_zip] at hi
  refine ⟨i, by omega, by omega, ?_⟩
  simp only [List.getElem_zip, Prod.mk.injEq] at e
  exact e

theorem inFragment_mem {R : RtCtx} {Pg : IProg} {l : List (Decl .impure)}
    (h : InFragment R Pg l = true) {d : Decl .impure} (hd : d ∈ l) : declB R Pg d = true := by
  simp only [InFragment, List.all_eq_true] at h
  exact h d hd

theorem wrap_hW1 {R : RtCtx} {ds : Array (Decl .impure)}
    (hfr : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    ∀ g w, wrapOf (PU ds) List.nil g = some w →
      ∃ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) (rn w.g₂) = some dd := by
  intro g w hw
  obtain ⟨dg, d0, r, hh, hfind, hv, hd0, -⟩ := wrapOf_some hw
  have hd := inFragment_mem hfr (mem_wrapDs_left (List.mem_of_find?_eq_some hfind))
  obtain ⟨_, _, _, _, h3, _⟩ := wrapper_check hv hd0 hd
  exact h3

theorem wrap_hW2 {R : RtCtx} {ds : Array (Decl .impure)}
    (hfr : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    ∀ (Γ : Ctx) g w (d : LetDecl .impure) act, wrapOf (PU ds) List.nil g = some w →
      fapB (IProg.ofDeclsP (wrapDs ds)) Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true := by
  intro Γ g w d act hw hf a ha
  obtain ⟨dg, d0, r, hh, hfind, hv, hd0, hps⟩ := wrapOf_some hw
  have hd := inFragment_mem hfr (mem_wrapDs_left (List.mem_of_find?_eq_some hfind))
  obtain ⟨tys, Γg, htys, hpar, -, hzs⟩ := wrapper_check hv hd0 hd
  have hdecl : (IProg.ofDeclsP (wrapDs ds)).decl? g = some (wrapDecl dg) := by
    rw [decl?_wrapDs, hfind]; rfl
  unfold fapB at hf
  split at hf
  · rename_i dd' ps' rt' hfs
    simp only [Bool.and_eq_true] at hf
    have hsig : sigB (IProg.ofDeclsP (wrapDs ds)) g = some (dd', ps', rt') := by
      unfold fsigB at hfs
      split at hfs
      · rename_i x hx; rw [hx, hfs]
      · split at hfs
        · rename_i hc
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          rw [hdecl] at hc; cases hc.1
        · cases hfs
    have hps' : ps' = tys := by
      unfold sigB at hsig
      rw [hdecl] at hsig
      simp only [wrapDecl, hv] at hsig
      split at hsig
      · rename_i ps0 rt0 hps0 hrt0
        simp only [Option.some.injEq, Prod.mk.injEq] at hsig
        have e0 : List.mapM (fun p => rtyOf p.type) dg.params.toList = .ok ps0 := hps0
        rw [htys] at e0
        cases e0
        exact hsig.2.1.symm
      · cases hsig
    subst hps'
    have hat := hf.1.1
    simp only [argsTyB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hat
    simp only [Array.toList_map, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    unfold substArg
    split
    · rename_i p
      cases e : symFind (w.ps.zip act.toList).reverse p with
      | none => rfl
      | some c =>
        simp only [Option.getD_some]
        unfold symFind at e
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp e
        have hm := List.mem_of_find?_eq_some hx
        have hx1 := List.find?_some hx
        rw [List.mem_reverse] at hm
        obtain ⟨x1, x2⟩ := x
        simp only [beq_iff_eq] at hx1
        subst hx1
        obtain ⟨i, hi1, hi2, e1, e2⟩ := mem_zip_index hm
        have hlen := Middle.Known.Wf.mapM_length _ _ _ htys
        have hpi : (dg.params[i]'(by
            rw [hps] at hi1; simpa [LcnfProof.Impure.declParams] using hi1)).fvarId = x1 := by
          rw [← e1]; simp [hps, LcnfProof.Impure.declParams]
        have hΓ := paramsB_sound hpar i (by rw [hps] at hi1; simpa [LcnfProof.Impure.declParams] using hi1)
          (by rw [hlen]; rw [hps] at hi1; simpa [LcnfProof.Impure.declParams] using hi1)
        rw [hpi] at hΓ
        have hobj := hzs (.fvar x1) hb
        simp only [argObjB, decide_eq_true_eq] at hobj
        rw [hobj] at hΓ
        simp only [Option.some.injEq] at hΓ
        have hpair : (act.toList[i], ps'[i]'(by
            rw [hlen]; rw [hps] at hi1; simpa [LcnfProof.Impure.declParams] using hi1)) ∈
            act.toList.zip ps' := by
          apply List.mem_iff_getElem.mpr
          refine ⟨i, ?_, ?_⟩
          · rw [List.length_zip, hlen]; rw [hps] at hi1
            simp only [LcnfProof.Impure.declParams, List.length_map] at hi1; omega
          · simp
        have := hat.2 _ hpair
        rw [← hΓ, e2] at this
        show argObjB Γ x2 = true
        cases x2 with
        | fvar y => simpa [argTyB, argObjB] using this
        | _ => simp [argObjB]
    · rfl
  · cases hf

/-! ## The translated programs -/

theorem wrapDs_unc (ds : Array (Decl .impure)) :
    wrapDs (uncurryDsP Middle.M4.PB false ds) =
      ds.toList.map (fun d => wrapDecl (trDecl (PU ds) List.nil d)) ++ goodW.map wrapper := by
  rw [uncurryDsP_false]
  simp [wrapDs, List.map_map, Function.comp_def]

theorem decl?_wrapDs_unc (ds : Array (Decl .impure)) (n : Name) :
    (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB false ds))).decl? n =
      ((ds.toList.find? (fun d => d.name == n)).map (fun d => wrapDecl (trDecl (PU ds) List.nil d))).or
        ((goodW.map wrapper).find? (fun d => d.name == n)) := by
  show (wrapDs (uncurryDsP Middle.M4.PB false ds)).find? _ = _
  rw [wrapDs_unc, List.find?_append,
    find?_wrap _ (fun d => wrapDecl (trDecl (PU ds) List.nil d)) (fun d => rfl)]

theorem code_iff_wrap_tr (P : LcnfProof.Impure.IProg) (d : Decl .impure) :
    ((∃ b, (wrapDecl d).value = .code b) ↔ (∃ b, (wrapDecl (trDecl P List.nil d)).value = .code b)) := by
  cases hv : d.value <;> simp [wrapDecl, trDecl, hv]

/-- **The programs of `wrapDs ds` and `wrapDs (uncurryDsP Middle.M4.PB false ds)` have the same signatures.** -/
theorem pgRel_unc (ds : Array (Decl .impure)) :
    PgRel (IProg.ofDeclsP (wrapDs ds)) (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB false ds))) where
  none_iff f := by
    rw [decl?_wrapDs, decl?_wrapDs_unc]
    cases ds.toList.find? (fun d => d.name == f) <;> simp
  dsome f d h := by
    rw [decl?_wrapDs] at h
    rw [decl?_wrapDs_unc]
    cases e : ds.toList.find? (fun d => d.name == f) with
    | some d0 =>
      rw [e] at h
      simp only [Option.map_some, Option.some_or, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl, code_iff_wrap_tr _ d0⟩
    | none =>
      rw [e] at h
      simp only [Option.map_none, Option.none_or] at h
      exact ⟨d, by simp [h], rfl, rfl, Iff.rfl⟩


/-! ## Names with an arity -/

theorem hrn_unc {ds : Array (Decl .impure)} (hw : wcheck ds = true) :
    ∀ f n, ((PU ds).decl? f).isSome → (PU ds).arity? f = some n → rn f = f ∧
      ∀ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) f = some dd → dd.params.size = n := by
  intro f n hs ha
  rw [decl?_PU] at hs
  cases hd : ds.toList.find? (fun d => d.name == f) with
  | none => rw [hd] at hs; cases hs
  | some dg =>
    have hn : n = dg.params.size := by
      unfold LcnfProof.Impure.IProg.arity? at ha
      rw [decl?_PU, hd] at ha
      simp only [Option.some.injEq] at ha
      exact ha.symm
    have hmem := List.mem_of_find?_eq_some hd
    have hname : dg.name = f := by simpa using List.find?_some hd
    have hop := wcheck_not_op hw hmem
    rw [hname] at hop
    refine ⟨rn_of_not_op hop, fun dd hdd => ?_⟩
    have := objSigB_decl hdd
    rw [decl?_wrapDs, hd] at this
    simp only [Option.map_some, Option.some_or, Option.some.injEq] at this
    subst this
    exact hn.symm

theorem bad_unc {ds : Array (Decl .impure)} (hw : wcheck ds = true) :
    ∀ f, ((PU ds).decl? f).isSome = true → bad f = false := by
  intro f hs
  rw [decl?_PU] at hs
  cases hd : ds.toList.find? (fun d => d.name == f) with
  | none => rw [hd] at hs; cases hs
  | some dg =>
    have hname : dg.name = f := by simpa using List.find?_some hd
    have hop := wcheck_not_op hw (List.mem_of_find?_eq_some hd)
    rw [hname] at hop
    exact bad_of_not_op hop

/-! ## The wrappers -/

theorem trDecl_wrapper (P : LcnfProof.Impure.IProg) (g : Name) :
    trDecl P List.nil (wrapper g) = wrapper g := by
  unfold wrapper; split <;> rfl

theorem goodW_ne_wname : ∀ g ∈ goodW, (g == wname g) = false := by decide

theorem selfOKU_wrapper (P : LcnfProof.Impure.IProg) {g : Name} (hg : g ∈ goodW) :
    selfOKU P (wrapper g) = true := by
  have hne := goodW_ne_wname g hg
  unfold wrapper
  split <;> simp [selfOKU, LcnfProof.PassB.mkDecl, wrapBody, wrapBodyB, badHitC, badHitLV, hne,
    badHitAs, badHitAl, badHitA, boolAlt]

/-! ## `InFragment` -/

theorem noBad_mem {ds : Array (Decl .impure)} (hn : noBadCallDs ds = true) :
    ∀ d ∈ ds.toList, ∀ b, d.value = .code b → badHitC (PU ds) d.name List.nil b = false := by
  intro d hd b hv
  have := List.all_eq_true.mp hn d hd
  simpa [selfOKU, hv] using this

/-- **The width-free part for `InFragment`**: for every runtime context. -/
theorem inFragment_unc {ds : Array (Decl .impure)} (hw : wcheck ds = true)
    (hn : noBadCallDs ds = true) (R : RtCtx)
    (h : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    InFragment R (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB false ds)))
      (wrapDs (uncurryDsP Middle.M4.PB false ds)) = true := by
  have hW1 := wrap_hW1 h
  have hW2 := wrap_hW2 h
  have h' := h
  simp only [InFragment, List.all_eq_true] at h' ⊢
  intro x hx
  rw [wrapDs_unc] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact declB_tr _ (pgRel_unc ds) (hrn_unc hw) hW1 hW2 d (List.all_eq_true.mp hn d hd)
      (h' _ (mem_wrapDs_left hd))
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    have := declB_tr (R := R) (PU ds) (pgRel_unc ds) (hrn_unc hw) hW1 hW2 (wrapper g)
      (selfOKU_wrapper _ hg) (by rw [wrapDecl_wrapper]; exact h' _ (mem_wrapDs_right ds hg))
    rwa [trDecl_wrapper, wrapDecl_wrapper] at this

theorem arity?_unc (ds : Array (Decl .impure)) (g : Name) :
    (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB false ds))).arity? g =
      (IProg.ofDeclsP (wrapDs ds)).arity? g := by
  unfold IProg.arity?
  rw [decl?_wrapDs_unc, decl?_wrapDs]
  cases ds.toList.find? (fun d => d.name == g) <;> rfl

theorem rtOfP_unc (ds : Array (Decl .impure)) (w : List ((Name × Nat) × Nat)) (N : NatRep) :
    rtOfP (wrapDs (uncurryDsP Middle.M4.PB false ds)) w N = rtOfP (wrapDs ds) w N := by
  unfold rtOfP
  simp only [arity?_unc]

/-! ## The other conjuncts -/

theorem srcProgB_unc (ds : Array (Decl .impure)) (hn : ∀ d ∈ ds.toList, ∀ b, d.value = .code b →
      badHitC (PU ds) d.name List.nil b = false) (h : srcProgB (wrapDs ds) = true) :
    srcProgB (wrapDs (uncurryDsP Middle.M4.PB false ds)) = true := by
  simp only [srcProgB, List.all_eq_true] at h ⊢
  intro x hx
  rw [wrapDs_unc] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have h1 := h _ (mem_wrapDs_left hd)
    cases hv : d.value with
    | extern e => simp [wrapDecl, trDecl, hv]
    | code b =>
      simp only [wrapDecl, trDecl, hv] at h1 ⊢
      exact srcB_tr (PU ds) d.name _ b (Nat.lt_succ_self _) List.nil List.nil (fun e he => by cases he)
        (hn d hd b hv) h1
  · exact h _ (List.mem_append_right _ hx)

theorem namesP2_unc (ds : Array (Decl .impure)) :
    namesP2 (wrapDs (uncurryDsP Middle.M4.PB false ds)) = namesP2 (wrapDs ds) := by
  rw [namesP2_nm, namesP2_nm (wrapDs ds), wrapDs_unc, wrapDs]
  simp [List.map_map, Function.comp_def, wrapDecl, trDecl]

theorem arB_unc (ds : Array (Decl .impure)) : arB (wrapDs (uncurryDsP Middle.M4.PB false ds)) = arB (wrapDs ds) := by
  rw [wrapDs_unc, wrapDs]
  simp only [arB, List.all_append, List.all_map]
  rfl

theorem sigBP_unc (ds : Array (Decl .impure)) :
    E2E.NatE2E.sigBP (wrapDs (uncurryDsP Middle.M4.PB false ds)) = E2E.NatE2E.sigBP (wrapDs ds) := by
  unfold E2E.NatE2E.sigBP
  rw [decl?_wrapDs_unc, decl?_wrapDs]
  cases ds.toList.find? (fun d => d.name == LcnfProof.PassB.mainName) with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Option.some_or]
    cases hv : d.value <;> simp [wrapDecl, trDecl, hv]


theorem wcheck_unc {ds : Array (Decl .impure)} (h : wcheck ds = true)
    (hn : ∀ d ∈ ds.toList, ∀ b, d.value = .code b → badHitC (PU ds) d.name List.nil b = false) :
    wcheck (uncurryDsP Middle.M4.PB false ds) = true := by
  have hb := bad_unc h
  rw [uncurryDsP_false]
  simp only [wcheck, Array.toList_map, List.all_map, Bool.and_eq_true,
    List.all_eq_true, Function.comp] at h ⊢
  refine ⟨fun d hd => ?_, fun d hd => h.2 d hd⟩
  have h1 := h.1 d hd
  cases hv : d.value with
  | extern e => simp [trDecl, hv]
  | code b =>
    simp only [trDecl, hv] at h1 ⊢
    exact codeOK_tr _ d.name hb _ b (Nat.lt_succ_self _) List.nil (fun e he => by cases he)
      (hn d hd b hv) h1

/-! ## The width-free statement and `P2_corrected` -/

/-- **P2, the width-free part**: at every choice of the widths, uncurrying keeps the six
conjuncts of `WfPure`, on programs where the translation creates no refused call. -/
theorem uncurryDs_wfAt (w : List ((Name × Nat) × Nat)) {ds : Array (Decl .impure)}
    (h : WfPureAt w ds) (hn : noBadCallDs ds = true) :
    WfPureAt w (uncurryDsP Middle.M4.PB false ds) where
  wcheck := wcheck_unc h.wcheck (noBad_mem hn)
  frag := by
    rw [rtOfP_unc]
    exact inFragment_unc h.wcheck hn _ h.frag
  src := srcProgB_unc ds (noBad_mem hn) h.src
  names := by rw [namesP2_unc]; exact h.names
  ar := by rw [arB_unc]; exact h.ar
  sig := by rw [sigBP_unc]; exact h.sig

theorem noStore_tr (P : LcnfProof.Impure.IProg) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K, noStoreC c = true →
      noStoreC (wrapC (trC P List.nil K c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC, noStoreC] at h ⊢
    exact ih k hk _ h
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC, noStoreC, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv _ h.1, ih k hk _ h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, trC, noStoreC] at h ⊢
    rw [trAs_eq_map, Middle.Known.Wf.wrapAs_eq_map, Array.map_map]
    rcases alts with ⟨l⟩
    simp only [List.map_toArray, Middle.Known.Wf.noStoreAs] at h ⊢
    induction l with
    | nil => rfl
    | cons a l ihl =>
      simp only [List.map_cons, Middle.Known.Wf.noStoreAl, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ihl ?_ h.2⟩
      · rw [Middle.Known.Wf.noStoreA_eq, Function.comp, Middle.Known.Wf.getCode_wrapA,
          getCode_trA]
        rw [Middle.Known.Wf.noStoreA_eq] at h
        have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨a :: l⟩⟩)
          (by show a ∈ (⟨a :: l⟩ : Array (Alt .impure)); simp)
        simp only [Code.cases.sizeOf_spec] at hcN
        exact ih _ (by omega) K h.1
      · simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN ⊢
        simp only [Array.mk.sizeOf_spec, List.cons.sizeOf_spec] at hcN ⊢
        omega
  | sset => simp [noStoreC] at h
  | uset => simp [noStoreC] at h
  | _ => exact h

theorem noStoreD_wrapDs_unc {ds : Array (Decl .impure)} (hn : noStoreDs ds = true) :
    ∀ d ∈ wrapDs (uncurryDsP Middle.M4.PB false ds), noStoreD d = true := by
  intro x hx
  rw [wrapDs_unc] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have h1 := List.all_eq_true.mp hn d hd
    cases hv : d.value with
    | extern e => simp [noStoreD, wrapDecl, trDecl, hv]
    | code b =>
      simp only [hv] at h1
      simp only [noStoreD, wrapDecl, trDecl, hv]
      exact noStore_tr _ _ b (Nat.lt_succ_self _) List.nil h1
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    unfold wrapper; split <;> rfl

/-- **P2 keeps `WfPure`**: on a program where the uncurrying translation creates no
refused call (`noBadCallDs`) and no body has a store, uncurrying keeps `WfPure`. -/
theorem P2_corrected (ds : Array (Decl .impure)) (h : Pipeline.Spec.WfPure ds)
    (hn : noBadCallDs ds = true) (hs : noStoreDs ds = true) :
    Pipeline.Spec.WfPure (uncurryDsP Middle.M4.PB false ds) := by
  have h2 := uncurryDs_wfAt _ ((wfPure_iff_at ds).mp h) hn
  exact (wfPure_iff_at _).mpr ⟨h2.wcheck, inFragment_width (noStoreD_wrapDs_unc hs) h2.frag,
    h2.src, h2.names, h2.ar, h2.sig⟩

/-! ## P3 without specialization candidates -/

theorem uncurryDsP_true_of_nil {ds : Array (Decl .impure)}
    (h : stabOfP Middle.M4.PB true ds = List.nil) :
    uncurryDsP Middle.M4.PB true ds = uncurryDsP Middle.M4.PB false ds := by
  unfold uncurryDsP
  simp only [h]
  rfl

/-- **P3 on programs without specialization candidates** (a sub-case of the open corrected P3):
when the specialization table is empty, fixpoint lifting is the uncurrying translation, and
`P2_corrected` applies. -/
theorem P3_of_noSpec (ds : Array (Decl .impure)) (h : Pipeline.Spec.WfPure ds)
    (h0 : stabOfP Middle.M4.PB true ds = List.nil) (hn : noBadCallDs ds = true)
    (hs : noStoreDs ds = true) :
    Pipeline.Spec.WfPure (uncurryDsP Middle.M4.PB true ds) := by
  rw [uncurryDsP_true_of_nil h0]
  exact P2_corrected ds h hn hs

end Middle.Uncurry.Wf
