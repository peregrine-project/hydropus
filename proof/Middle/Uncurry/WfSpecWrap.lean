import Middle.Uncurry.WfSpecProg

/-!
# The wrapper facts with a specialization table (P3)

`chk_trC` takes two facts about the table's wrappers as hypotheses: an object signature of `g₂`
for a wrapper without specialization (W1), and object arguments of the entry recorded at a wrapper
call. With the table, a wrapper is W1 (then it is a wrapper of the empty table, `WfS.wrapOf_nil`, and
`Uncurry.Wf.wrap_hW1`, `wrap_hW2` apply) or W2, `g x̄ := let F := pap h []; let r := pap g₂ zs;
return r`, recorded with `zs[i := erased]`. `hW1S`, `hW2S` give both from the source's
`InFragment`; `hW2_core` is the argument part of `wrap_hW2` for any wrapper body.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (decl?_wrapDs mem_wrapDs_left)
open Middle.Uncurry.Wf (PU decl?_PU wrapOf_some wrapper_check inFragment_mem mem_zip_index
  wrap_hW1 wrap_hW2)

namespace Middle.Uncurry.WfC

open Middle.Uncurry Middle.M4.Uncurry

/-- The argument facts of a wrapper call, from the wrapper's parameter typing and object
arguments (the core of `Uncurry.Wf.wrap_hW2`, for any wrapper body). -/
theorem hW2_core {ds : Array (Decl .impure)} {g : Name} {w : Wrap} {dg : Decl .impure}
    {b0 : Code .impure} {tys : List RTy} {Γg : Ctx}
    (hfind : ds.toList.find? (fun d => d.name == g) = some dg) (hv : dg.value = .code b0)
    (hps : w.ps = LcnfProof.Impure.declParams dg)
    (htys : dg.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hpar : paramsB Γg dg.params tys = true)
    (hzs : ∀ a ∈ w.zs.toList, (∃ x, a = .fvar x) → argObjB Γg a = true) :
    ∀ (Γ : Ctx) (d : LetDecl .impure) act,
      fapB (IProg.ofDeclsP (wrapDs ds)) Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true := by
  intro Γ d act hf a ha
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
        have hobj := hzs (.fvar x1) hb ⟨_, rfl⟩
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

/-- A W2 wrapper of the table. -/
theorem wrapOf_some2 {ds : Array (Decl .impure)} {S : STab} {g : Name} {w : Wrap}
    (h : wrapOf (PU ds) S g = some w) (hsp : w.sp ≠ none) :
    ∃ dg d₁ d0 r hh hh' f hs zs, ds.toList.find? (fun d => d.name == g) = some dg ∧
      dg.value = .code (.let d₁ (.let d0 (.return r))) ∧ d₁.value = .pap f hs hh' ∧
      d0.value = .pap w.g₂ zs hh ∧ (∀ b ∈ w.zs.toList, b = .erased ∨ b ∈ zs.toList) ∧
      w.ps = LcnfProof.Impure.declParams dg := by
  unfold wrapOf at h
  rw [decl?_PU] at h
  split at h
  · rename_i dg hdg
    split at h
    · rename_i b hb
      unfold wrapOfBody at h
      split at h
      · split at h
        · split at h
          · cases h; exact absurd rfl hsp
          · cases h
        · cases h
      · rename_i d₁ d0 r
        split at h
        · rename_i f hs hh' g₂ zs hh hv1 hv0
          split at h
          · split at h
            · simp only at h
              split at h
              · cases h
                refine ⟨dg, d₁, d0, r, hh, hh', f, hs, zs, hdg, hb, hv1, hv0, ?_, rfl⟩
                intro b hbm
                simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hbm
                rcases List.mem_or_eq_of_mem_set hbm with hm | hm
                · exact .inr hm
                · exact .inl hm
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- What the check of a W2 wrapper declaration gives: its parameter typing and object
arguments `zs`. -/
theorem wrapper_check2 {R : RtCtx} {Pg : IProg} {dg : Decl .impure}
    {d₁ d0 : LetDecl .impure} {r : FVarId} {f g₂ : Name} {hs zs : Array (Arg .impure)}
    {hh hh' : Purity.impure = Purity.impure}
    (hv : dg.value = .code (.let d₁ (.let d0 (.return r)))) (hd1 : d₁.value = .pap f hs hh')
    (hd0 : d0.value = .pap g₂ zs hh) (h : declB R Pg (wrapDecl dg) = true) :
    ∃ tys Γg, dg.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧
      paramsB Γg dg.params tys = true ∧ ∀ a ∈ zs.toList, argObjB Γg a = true := by
  unfold declB at h
  simp only [wrapDecl, hv, wrapC, hd0, hd1, wrapLV] at h
  split at h
  · rename_i tys rt htys hrt
    simp only [Bool.and_eq_true] at h
    refine ⟨tys, _, htys, h.1, ?_⟩
    have h2 := h.2
    have hst : hasSelfTail dg.name (Code.let { d₁ with value := .pap (rn f) hs }
        (Code.let { d0 with value := .pap (rn g₂) zs } (Code.return r))) = false := by
      unfold hasSelfTail; unfold hasSelfTail; unfold hasSelfTail; rfl
    rw [hst] at h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    unfold chkB at h2
    simp only at h2
    split at h2
    · simp only [Bool.and_eq_true] at h2
      have h3 := h2.2
      unfold chkB at h3
      simp only at h3
      split at h3
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        exact fun a ha => List.all_eq_true.mp h3.1.2 a ha
      · cases h3
    · cases h2
  · cases h

/-- **`wrap_hW1` with the table.** -/
theorem hW1S {R : RtCtx} {ds : Array (Decl .impure)} {S : STab}
    (hfr : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    ∀ g w, wrapOf (PU ds) S g = some w → w.sp = none →
      ∃ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) (rn w.g₂) = some dd :=
  fun g w hw hsp => wrap_hW1 hfr g w (WfS.wrapOf_nil hw hsp)

/-- **`wrap_hW2` with the table.** -/
theorem hW2S {R : RtCtx} {ds : Array (Decl .impure)} {S : STab}
    (hfr : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    ∀ (Γ : Ctx) g w (d : LetDecl .impure) act, wrapOf (PU ds) S g = some w →
      fapB (IProg.ofDeclsP (wrapDs ds)) Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true := by
  intro Γ g w d act hw
  by_cases hsp : w.sp = none
  · exact wrap_hW2 hfr Γ g w d act (WfS.wrapOf_nil hw hsp)
  · obtain ⟨dg, d₁, d0, r, hh, hh', f, hs, zs, hfind, hv, hd1, hd0, hmem, hps⟩ :=
      wrapOf_some2 hw hsp
    have hd := inFragment_mem hfr (mem_wrapDs_left (List.mem_of_find?_eq_some hfind))
    obtain ⟨tys, Γg, htys, hpar, hzs⟩ := wrapper_check2 hv hd1 hd0 hd
    refine hW2_core hfind hv hps htys hpar ?_ Γ d act
    intro a ha hx
    rcases hmem a ha with rfl | hm
    · obtain ⟨x, hx⟩ := hx; cases hx
    · exact hzs a hm

end Middle.Uncurry.WfC
