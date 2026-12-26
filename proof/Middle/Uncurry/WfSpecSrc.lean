import Middle.Uncurry.WfSpecConj

/-!
# `codeOK` through uncurrying with a specialization table (P3)

`codeOK_trS`: the translation `trC P S K` keeps `codeOK` (the code calls no excluded operation). A
created call names a declaration or a specialized global `specName g₂`; no excluded operation of `AsmNat.natOps` has a name ending in
`_spec` (`bad_specName`, a decided fact), so neither is excluded.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (sizeOf_mem_alt argsB_append argsB_cons wrapAs_eq_map getCode_wrapA all_alts_map2 wrapC_return)
open Middle.Uncurry.Wf (lookupK_mem trLV_same trAs_eq_map getCode_trA)

namespace Middle.Uncurry.WfC

open Middle.Uncurry

/-- No excluded operation has a name ending in `_spec`. -/
theorem natOps_not_spec : AsmNat.natOps.all (fun op => match op.name with
    | .str _ s => s != "_spec"
    | _ => true) = true := by decide

theorem bad_specName (f : Name) : bad (specName f) = false := by
  have h := natOps_not_spec
  simp only [bad, Bool.and_eq_false_iff]
  left
  rw [List.any_eq_false]
  intro op hop heq
  have h1 := List.all_eq_true.mp h op hop
  simp only [beq_iff_eq] at heq
  rw [heq] at h1
  simp [specName] at h1

open Middle.Known.Wf (altsOK_eq) in
/-- **Uncurrying with a table keeps `codeOK`**: the callee of a created call is a declaration or
a specialized global, neither an excluded operation. -/
theorem codeOK_trS (P : LcnfProof.Impure.IProg) (S : STab) (self : Name)
    (har : ∀ f, (P.decl? f).isSome = true → bad f = false) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (K : KEnv),
      badHitC P S self K c = false → codeOK c = true → codeOK (trC P S K c) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K hn h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [badHitC, Bool.or_eq_false_iff] at hn
    simp only [trC, codeOK, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih k hk _ hn.2 h.2⟩
    by_cases hfv : ∃ y args, d.value = .fvar y args
    · obtain ⟨y, args, hv⟩ := hfv
      have hb := hn.1
      rw [hv] at hb ⊢
      cases hl : lookupK K y with
      | none => simp [trLV, hl, letOK]
      | some e0 =>
        by_cases hc : (0 < args.size && P.arity? e0.f == some (e0.zs.size + args.size)) = true
        · simp only [trLV, hl, hc, ↓reduceIte, letOK]
          simp only [badHitLV, hl, hc, Bool.true_and, Bool.or_eq_false_iff] at hb
          cases hsp : e0.sp with
          | some p => simp [callee, bad_specName]
          | none =>
            have hdecl : (P.decl? e0.f).isSome = true := by
              cases e1 : P.decl? e0.f with
              | none => simp [hsp, e1] at hb
              | some _ => rfl
            simp [callee, har _ hdecl]
        · simp [trLV, hl, hc, letOK]
    · rw [trLV_same P K (fun y args e => hfv ⟨y, args, e⟩)]
      exact h.1
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [badHitC, Bool.or_eq_false_iff] at hn
    simp only [trC, codeOK, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv _ hn.1 h.1, ih k hk _ hn.2 h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [badHitC] at hn
    simp only [trC, codeOK] at h ⊢
    rw [trAs_eq_map, altsOK_eq]
    rw [altsOK_eq] at h
    simp only [Array.toList_map, List.all_map, List.all_eq_true, Function.comp] at h ⊢
    intro a ha
    rw [getCode_trA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp ha)
    exact ih _ (by omega) K (badHitAs_get hn j hj) (h _ ha)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [badHitC] at hn
    simp only [trC, codeOK] at h ⊢
    exact ih k hk _ hn h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [badHitC] at hn
    simp only [trC, codeOK] at h ⊢
    exact ih k hk _ hn h
  | _ => exact h

/-! ## The code generator's source check with the table -/

open SrcCheck in
/-- The entries' arguments read no join-point variable of `J`. -/
def UJOK (J : List FVarId) (K : KEnv) : Prop := ∀ e ∈ K, argsB J e.zs = true

theorem substArg_mem (ps : List FVarId) (act : List (Arg .impure)) (a : Arg .impure) :
    substArg ps act a = .erased ∨ substArg ps act a ∈ act := by
  unfold substArg
  split
  · rename_i p
    cases e : symFind (ps.zip act).reverse p with
    | none => left; rfl
    | some b =>
      right
      simp only [Option.getD_some]
      unfold symFind at e
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp e
      have hm := List.mem_of_find?_eq_some hx
      rw [List.mem_reverse] at hm
      exact (List.of_mem_zip hm).2
  · left; rfl

open SrcCheck in
theorem argsB_subst {J : List FVarId} {ps : List FVarId} {L : List (Arg .impure)}
    (h : ∀ a ∈ L, argB J a = true) (zs : Array (Arg .impure)) :
    argsB J (zs.map (substArg ps L)) = true := by
  simp only [argsB, Array.toList_map, List.all_map, List.all_eq_true, Function.comp]
  intro a _
  rcases substArg_mem ps L a with e | e
  · rw [e]; rfl
  · exact h _ e

open SrcCheck in
theorem ujok_extend (P : LcnfProof.Impure.IProg) (S : STab) {J : List FVarId} {K : KEnv} (hK : UJOK J K)
    (d : LetDecl .impure) (h : letB J (wrapLV d.value) = true) :
    UJOK J (extendK P S K d.fvarId d.value) := by
  have hent : ∀ f zs sp, entryOf P S K d.value = some (f, zs, sp) → argsB J zs = true := by
    intro f zs sp he
    cases hv : d.value with
    | pap g zs0 hh =>
      rw [hv] at he h
      simp only [entryOf, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simpa [wrapLV, letB] using h
    | fap g act hh =>
      rw [hv] at he h
      simp only [wrapLV, letB] at h
      simp only [entryOf] at he
      split at he
      · split at he
        · simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          apply argsB_subst
          simp only [argsB] at h
          exact fun a ha => List.all_eq_true.mp h a ha
        · cases he
      · cases he
    | fvar x args =>
      rw [hv] at he h
      simp only [wrapLV, letB, Bool.and_eq_true] at h
      simp only [entryOf] at he
      split at he
      · rename_i y f0 zs0 hl
        split at he
        · split at he
          · split at he
            · simp only [Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl, rfl⟩ := he
              apply argsB_subst
              intro a ha
              simp only [Array.toList_append, List.mem_append] at ha
              have hz := hK _ (lookupK_mem hl)
              simp only [argsB, List.all_eq_true] at hz h
              rcases ha with ha | ha
              · exact hz a ha
              · exact h.2 a ha
            · cases he
          · cases he
        · cases he
      · rename_i y f0 zs0 i0 h0 hl
        split at he
        · split at he
          · split at he
            · split at he
              · simp only [Option.some.injEq, Prod.mk.injEq] at he
                obtain ⟨rfl, rfl, rfl⟩ := he
                apply argsB_subst
                intro a ha
                simp only [Array.toList_append, List.mem_append] at ha
                have hz := hK _ (lookupK_mem hl)
                simp only [argsB, List.all_eq_true] at hz h
                rcases ha with ha | ha
                · exact hz a ha
                · exact h.2 a ha
              · cases he
            · cases he
          · cases he
        · cases he
      · cases he
    | _ => rw [hv] at he; simp [entryOf] at he
  unfold extendK
  split
  · rename_i f zs sp he
    split
    · exact fun e he' => hK e (Uncurry.mem_kill.mp he').1
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hent f zs sp he
      · exact hK e (Uncurry.mem_kill.mp he').1
  · exact fun e he' => hK e (Uncurry.mem_kill.mp he').1

open SrcCheck in
theorem srcB_tr (P : LcnfProof.Impure.IProg) (S : STab) (self : Name) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (K : KEnv) (J : List FVarId), UJOK J K →
      badHitC P S self K c = false →
      srcB J (wrapC c) = true → srcB J (wrapC (trC P S K c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K J hK hn h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC] at h ⊢
    unfold srcB at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    simp only [badHitC, Bool.or_eq_false_iff] at hn
    have hK' : UJOK J (extendK P S K d.fvarId d.value) := ujok_extend P S hK d h.1.1
    refine ⟨⟨?_, h.1.2⟩, ih k hk _ J hK' hn.2 h.2⟩
    by_cases hfv : ∃ y args, d.value = .fvar y args
    · obtain ⟨y, args, hv⟩ := hfv
      have h1 := h.1.1
      rw [hv] at h1 ⊢
      simp only [wrapLV, letB, Bool.and_eq_true] at h1
      cases hl : lookupK K y with
      | none => simp only [trLV, hl, wrapLV, letB, Bool.and_eq_true]; exact h1
      | some e0 =>
        by_cases hc : (0 < args.size && P.arity? e0.f == some (e0.zs.size + args.size)) = true
        · simp only [trLV, hl, hc, ↓reduceIte, wrapLV, letB, argsB_append, Bool.and_eq_true]
          exact ⟨hK _ (lookupK_mem hl), h1.2⟩
        · simp only [trLV, hl, hc, Bool.false_eq_true, ↓reduceIte, wrapLV, letB,
            Bool.and_eq_true]
          exact h1
    · rw [trLV_same P K (fun y args e => hfv ⟨y, args, e⟩)]
      exact h.1.1
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC] at h ⊢
    unfold srcB at h ⊢
    simp only [FunDecl.value, FunDecl.fvarId, Bool.and_eq_true] at h ⊢
    simp only [badHitC, Bool.or_eq_false_iff] at hn
    refine ⟨⟨?_, ih v hv _ J (fun e he => hK e (Uncurry.mem_killAll he).1) hn.1 h.1.2⟩,
      ih k hk _ (x :: J) ?_ hn.2 h.2⟩
    · simpa [jpParams, FunDecl.params] using h.1.1
    · intro e he
      obtain ⟨h1, h2, h3⟩ := Uncurry.mem_kill.mp he
      exact argsB_cons h3 (hK e h1)
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, trC] at h ⊢
    rw [trAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [wrapAs_eq_map] at h
    unfold srcB at h ⊢
    simp only [Cases.alts] at h ⊢
    refine all_alts_map2 alts (fun j hj hc => ?_) h
    simp only [Function.comp, getCode_wrapA, getCode_trA] at hc ⊢
    have hs := sizeOf_alt_lt ⟨tn, rty, dsc, alts⟩ ⟨j, hj⟩
    simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN
    simp only [badHitC] at hn
    exact ih _ (by simp [Cases.alts] at hs; omega) K J hK (badHitAs_get hn j hj) hc
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC] at h ⊢
    unfold srcB at h ⊢
    simp only [badHitC] at hn
    exact ih k hk _ J (fun e he => hK e (Uncurry.mem_kill.mp he).1) hn h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC] at h ⊢
    unfold srcB at h ⊢
    simp only [badHitC] at hn
    exact ih k hk _ J (fun e he => hK e (Uncurry.mem_kill.mp he).1) hn h
  | _ => exact h


/-! ## The check `codeOK` of `wcheck` -/


/-! ## `wcheck` of the output -/

/-- No wrapper has a name ending in `_spec`. -/
theorem goodW_not_spec : goodW.all (fun g => match wname g with
    | .str _ s => s != "_spec"
    | _ => true) = true := by decide

theorem natOps_ne_spec (f : Name) :
    (AsmNat.natOps.any fun op => op.name == specName f) = false := by
  rw [List.any_eq_false]
  intro op hop heq
  have h1 := List.all_eq_true.mp natOps_not_spec op hop
  simp only [beq_iff_eq] at heq
  rw [heq] at h1
  simp [specName] at h1

theorem goodW_ne_spec (f : Name) : (goodW.any fun g => wname g == specName f) = false := by
  rw [List.any_eq_false]
  intro g hg heq
  have h1 := List.all_eq_true.mp goodW_not_spec g hg
  simp only [beq_iff_eq] at heq
  rw [heq] at h1
  simp [specName] at h1

/-- **`wcheck` after specialization**, on programs whose translated declarations (source and
specialized) create no refused call and whose table's closures `h` are no excluded operation. -/
theorem wcheck_spec {ds : Array (Decl .impure)} (h : wcheck ds = true)
    (hs : ds.toList.all (selfOKS (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)) = true)
    (hsp : (specDecls (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)).all (selfOKS (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)) = true)
    (hbad : ∀ e ∈ Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds, bad e.2.2 = false) :
    wcheck (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true ds) = true := by
  have hb := Middle.Uncurry.Wf.bad_unc h
  simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at h ⊢
  simp only [Middle.M4.Uncurry.uncurryDsP, Array.toList_append, Array.toList_map,
    List.toList_toArray, List.mem_append, List.mem_map] at ⊢
  simp only [List.all_eq_true] at hs hsp
  refine ⟨?_, ?_⟩
  · rintro x (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · have h1 := h.1 d hd
      have h2 := hs d hd
      cases hv : d.value with
      | extern e => simp [trDecl, hv]
      | code b =>
        simp only [trDecl, hv] at h1 ⊢
        simp only [selfOKS, hv, Bool.not_eq_true'] at h2
        exact codeOK_trS _ _ d.name hb _ b (Nat.lt_succ_self _) List.nil h2 h1
    · have h2 := hsp d hd
      simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hd
      obtain ⟨e, he, d0, hd0, rfl⟩ := hd
      have hfd : ds.toList.find? (fun x => x.name == e.1) = some d0 :=
        (Middle.Uncurry.Wf.decl?_PU ds e.1).symm.trans hd0
      have h1 := h.1 d0 (List.mem_of_find?_eq_some hfd)
      cases hv : d0.value with
      | extern x => simp [trDecl, specDecl0, hv]
      | code b =>
        simp only [trDecl, specDecl0, hv] at h1 ⊢
        simp only [selfOKS, specDecl0, hv, Bool.not_eq_true'] at h2
        simp only [specBody, trC, codeOK, Bool.and_eq_true] at h2 ⊢
        simp only [badHitC, Bool.or_eq_false_iff] at h2
        refine ⟨?_, codeOK_trS _ _ _ hb _ b (Nat.lt_succ_self _) _ h2.2 h1⟩
        simp [trLV, letOK, hbad e he]
  · rintro x (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · have hn : (trDecl (Middle.M4.progP Middle.M4.PB ds)
          (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds) d).name = d.name := by
        cases hv : d.value <;> simp [trDecl, hv]
      rw [hn]
      exact h.2 d hd
    · simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hd
      obtain ⟨e, he, d0, hd0, rfl⟩ := hd
      have hn : (trDecl (Middle.M4.progP Middle.M4.PB ds)
          (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds) (specDecl0 d0 e.2.1 e.2.2)).name =
          specName d0.name := by
        cases hv : d0.value <;> simp [trDecl, specDecl0, hv]
      rw [hn, natOps_ne_spec, goodW_ne_spec]
      exact ⟨rfl, rfl⟩


open SrcCheck in
theorem ujok_nil (K : KEnv) : UJOK List.nil K := by
  intro e _
  simp only [argsB, List.all_eq_true]
  intro a _
  cases a <;> rfl

/-- **`srcProgB` after specialization**, under `selfOKS` on the source and the specialized
declarations. -/
theorem srcProgB_spec {ds : Array (Decl .impure)} (h : srcProgB (wrapDs ds) = true)
    (hs : ds.toList.all (selfOKS (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)) = true)
    (hsp : (specDecls (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)).all (selfOKS (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)) = true) :
    srcProgB (wrapDs (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true ds)) = true := by
  simp only [srcProgB, List.all_eq_true] at h ⊢
  simp only [List.all_eq_true] at hs hsp
  intro x hx
  simp only [wrapDs, Middle.M4.Uncurry.uncurryDsP, Array.toList_append, Array.toList_map,
    List.toList_toArray, List.map_append, List.mem_append, List.mem_map] at hx
  rcases hx with (⟨y, ⟨d, hd, rfl⟩, rfl⟩ | ⟨y, ⟨d, hd, rfl⟩, rfl⟩) | hx
  · have h1 := h _ (Middle.Known.Wf.mem_wrapDs_left hd)
    have h2 := hs d hd
    cases hv : d.value with
    | extern e => simp [wrapDecl, trDecl, hv]
    | code b =>
      simp only [wrapDecl, trDecl, hv] at h1 ⊢
      simp only [selfOKS, hv, Bool.not_eq_true'] at h2
      exact srcB_tr _ _ d.name _ b (Nat.lt_succ_self _) List.nil List.nil (ujok_nil _) h2 h1
  · have h2 := hsp d hd
    simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hd
    obtain ⟨e, he, d0, hd0, rfl⟩ := hd
    have hfd : ds.toList.find? (fun x => x.name == e.1) = some d0 :=
      (Middle.Uncurry.Wf.decl?_PU ds e.1).symm.trans hd0
    have h1 := h _ (Middle.Known.Wf.mem_wrapDs_left (List.mem_of_find?_eq_some hfd))
    cases hv : d0.value with
    | extern x => simp [wrapDecl, trDecl, specDecl0, hv]
    | code b =>
      simp only [wrapDecl, trDecl, specDecl0, hv] at h1 ⊢
      simp only [selfOKS, specDecl0, hv, Bool.not_eq_true'] at h2
      simp only [specBody, trC, wrapC] at h2 ⊢
      simp only [badHitC, Bool.or_eq_false_iff] at h2
      unfold SrcCheck.srcB
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, srcB_tr _ _ _ _ b (Nat.lt_succ_self _) _ List.nil (ujok_nil _) h2.2 h1⟩
      · simp [trLV, wrapLV, SrcCheck.letB, SrcCheck.argsB]
      · simp
  · exact h _ (List.mem_append_right _ (by simpa using hx))

end Middle.Uncurry.WfC
