import Middle.Uncurry.WfChk

/-!
# Preservation of `WfPure` by uncurrying (P2): typings, self tail calls, `srcB`, `codeOK`

The analogues of `Middle.Known.Wf.ctxList_known`, `jpList_known`, `hasSelfTail_known`,
`srcB_known` and `codeOK_known` for the uncurrying translation `trC P [] K` (`spec = false`),
which changes only `let` values, from `fvar y args` to `fap f (zs ++ args)`.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (finRange_flatMap flatMap_map_alts sizeOf_mem_alt hasSelfTail_cases
  any_congr_mem wrapC_return getCode_wrapA wrapAs_eq_map all_alts_map2 argsB_append argsB_cons)

namespace Middle.Uncurry.Wf

open Middle.Uncurry

theorem trC_return_iff (P : LcnfProof.Impure.IProg) (K : KEnv) (c : Code .impure) (y : FVarId) :
    wrapC (trC P List.nil K c) = .return y ↔ c = .return y := by
  constructor
  · intro h
    cases c with
    | jp d k => obtain ⟨⟩ := d; simp [wrapC, trC] at h
    | cases cs => obtain ⟨⟩ := cs; simp [wrapC, trC] at h
    | _ => simp_all [wrapC, trC]
  · rintro rfl; rfl

/-! ## The typings -/

theorem ctxList_tr (P : LcnfProof.Impure.IProg) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K,
      ctxList (wrapC (trC P List.nil K c)) = ctxList (wrapC c) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC]
    rw [ctxList, ctxList]
    rw [ih k hk]
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC]
    rw [ctxList, ctxList]
    simp only [FunDecl.params, FunDecl.value]
    rw [ih v hv, ih k hk]
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, trC]
    rw [trAs_eq_map, wrapAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [ctxList, ctxList]
    simp only [Cases.alts]
    apply flatMap_map_alts
    intro a ha
    simp only [Function.comp, getCode_wrapA, getCode_trA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) ha
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) K
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC]
    rw [ctxList, ctxList]
    exact ih k hk _
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC]
    rw [ctxList, ctxList]
    exact ih k hk _
  | _ => rfl

theorem jpList_tr (P : LcnfProof.Impure.IProg) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K,
      jpList (wrapC (trC P List.nil K c)) = jpList (wrapC c) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC]
    rw [jpList, jpList]
    rw [ih k hk]
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC]
    rw [jpList, jpList]
    simp only [FunDecl.params, FunDecl.value, FunDecl.fvarId]
    rw [ih v hv, ih k hk]
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, trC]
    rw [trAs_eq_map, wrapAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [jpList, jpList]
    simp only [Cases.alts]
    apply flatMap_map_alts
    intro a ha
    simp only [Function.comp, getCode_wrapA, getCode_trA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) ha
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) K
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC]
    rw [jpList, jpList]
    exact ih k hk _
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC]
    rw [jpList, jpList]
    exact ih k hk _
  | _ => rfl

/-! ## Self tail calls -/

theorem extendK_sp (P : LcnfProof.Impure.IProg) {K : KEnv} (hS : ∀ e ∈ K, e.sp = none)
    (x : FVarId) (v : LetValue .impure) : ∀ e ∈ extendK P List.nil K x v, e.sp = none := by
  have hent : ∀ f zs sp, entryOf P List.nil K v = some (f, zs, sp) → sp = none := by
    intro f zs sp he
    cases v with
    | pap g zs0 hh => simp only [entryOf, Option.some.injEq, Prod.mk.injEq] at he; exact he.2.2.symm
    | fap g act hh =>
      simp only [entryOf] at he
      split at he
      · rename_i w hw
        split at he
        · simp only [Option.some.injEq, Prod.mk.injEq] at he
          rw [← he.2.2]; exact wrapOf_sp hw
        · cases he
      · cases he
    | fvar y args =>
      simp only [entryOf] at he
      split at he
      · split at he
        · split at he
          · rename_i w hw
            split at he
            · simp only [Option.some.injEq, Prod.mk.injEq] at he
              rw [← he.2.2]; exact wrapOf_sp hw
            · cases he
          · cases he
        · cases he
      · rename_i y f0 zs0 i0 h0 hl
        have := hS _ (lookupK_mem hl)
        cases this
      · cases he
    | _ => simp [entryOf] at he
  intro e he
  unfold extendK at he
  split at he
  · rename_i f zs sp hen
    split at he
    · exact hS e (Uncurry.mem_kill.mp he).1
    · rcases List.mem_cons.mp he with rfl | he
      · exact hent f zs sp hen
      · exact hS e (Uncurry.mem_kill.mp he).1
  · exact hS e (Uncurry.mem_kill.mp he).1

theorem hasSelfTail_tr (P : LcnfProof.Impure.IProg) (self : Name) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K : KEnv, (∀ e ∈ K, e.sp = none) →
      badHitC P self K c = false →
      hasSelfTail self (wrapC (trC P List.nil K c)) = hasSelfTail self (wrapC c) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K hS hn
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [badHitC, Bool.or_eq_false_iff] at hn
    simp only [wrapC, trC]
    unfold hasSelfTail
    simp only
    rw [ih k hk _ (extendK_sp P hS _ _) hn.2]
    congr 1
    by_cases hr : ∃ y, k = .return y
    · obtain ⟨y, rfl⟩ := hr
      simp only [trC, wrapC]
      by_cases hfv : ∃ y' args, d.value = .fvar y' args
      · obtain ⟨y', args, hv⟩ := hfv
        rw [hv]
        cases hl : lookupK K y' with
        | none => simp [trLV, hl, wrapLV]
        | some e0 =>
          have h1 := hn.1
          rw [hv] at h1
          by_cases hc : (0 < args.size && P.arity? e0.f == some (e0.zs.size + args.size)) = true
          · simp only [trLV, hl, hc, ↓reduceIte, wrapLV]
            simp only [badHitLV, hl, hc, Bool.true_and, Bool.or_eq_false_iff,
              beq_eq_false_iff_ne] at h1
            rw [hS _ (lookupK_mem hl)]
            simp only [callee]
            simp only [beq_eq_false_iff_ne.mpr h1.1, Bool.false_and]
          · simp only [trLV, hl, hc, Bool.false_eq_true, ↓reduceIte, wrapLV]
      · rw [trLV_same P K (fun y args e => hfv ⟨y, args, e⟩)]
    · have h1 : ∀ y, wrapC (trC P List.nil (extendK P List.nil K d.fvarId d.value) k) ≠ .return y :=
        fun y e => hr ⟨y, (trC_return_iff P _ k y).mp e⟩
      have h2 : ∀ y, wrapC k ≠ .return y := fun y e => hr ⟨y, wrapC_return e⟩
      split <;> split <;> simp_all
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [badHitC, Bool.or_eq_false_iff] at hn
    simp only [wrapC, trC]
    unfold hasSelfTail
    simp only [FunDecl.value]
    rw [ih v hv _ (fun e he => hS e (Uncurry.mem_killAll he).1) hn.1,
      ih k hk (Uncurry.kill x K) (fun e he => hS e (Uncurry.mem_kill.mp he).1) hn.2]
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [badHitC] at hn
    simp only [wrapC, trC]
    rw [trAs_eq_map, wrapAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [hasSelfTail_cases, hasSelfTail_cases]
    simp only [Cases.alts, Array.any_map]
    apply any_congr_mem
    intro a ha
    simp only [Function.comp, getCode_wrapA, getCode_trA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) ha
    simp only [Code.cases.sizeOf_spec] at hcN
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ha
    rw [ih _ (by omega) K hS (badHitAs_get hn j hj)]
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [badHitC] at hn
    simp only [wrapC, trC]
    unfold hasSelfTail
    exact ih k hk _ (fun e he => hS e (Uncurry.mem_kill.mp he).1) hn
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [badHitC] at hn
    simp only [wrapC, trC]
    unfold hasSelfTail
    exact ih k hk _ (fun e he => hS e (Uncurry.mem_kill.mp he).1) hn
  | _ => rfl

/-! ## the emitter's source check -/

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
theorem ujok_extend (P : LcnfProof.Impure.IProg) {J : List FVarId} {K : KEnv} (hK : UJOK J K)
    (d : LetDecl .impure) (h : letB J (wrapLV d.value) = true) :
    UJOK J (extendK P List.nil K d.fvarId d.value) := by
  have hent : ∀ f zs sp, entryOf P List.nil K d.value = some (f, zs, sp) → argsB J zs = true := by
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
      · split at he
        · split at he
          · split at he
            · split at he
              · rename_i hcond; simp at hcond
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
theorem srcB_tr (P : LcnfProof.Impure.IProg) (self : Name) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (K : KEnv) (J : List FVarId), UJOK J K →
      badHitC P self K c = false →
      srcB J (wrapC c) = true → srcB J (wrapC (trC P List.nil K c)) = true := by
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
    have hK' : UJOK J (extendK P List.nil K d.fvarId d.value) := ujok_extend P hK d h.1.1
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

open Middle.Known.Wf (altsOK_eq) in
/-- **Uncurrying keeps `codeOK`**: the callee of a created call is a declaration, which is not an
excluded operation. -/
theorem codeOK_tr (P : LcnfProof.Impure.IProg) (self : Name)
    (har : ∀ f, (P.decl? f).isSome = true → bad f = false) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (K : KEnv), (∀ e ∈ K, e.sp = none) →
      badHitC P self K c = false → codeOK c = true → codeOK (trC P List.nil K c) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K hS hn h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [badHitC, Bool.or_eq_false_iff] at hn
    simp only [trC, codeOK, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih k hk _ (extendK_sp P hS _ _) hn.2 h.2⟩
    by_cases hfv : ∃ y args, d.value = .fvar y args
    · obtain ⟨y, args, hv⟩ := hfv
      have hb := hn.1
      rw [hv] at hb ⊢
      cases hl : lookupK K y with
      | none => simp [trLV, hl, letOK]
      | some e0 =>
        by_cases hc : (0 < args.size && P.arity? e0.f == some (e0.zs.size + args.size)) = true
        · simp only [trLV, hl, hc, ↓reduceIte, letOK, hS _ (lookupK_mem hl), callee]
          simp only [badHitLV, hl, hc, Bool.true_and, Bool.or_eq_false_iff] at hb
          have hdecl : (P.decl? e0.f).isSome = true := by
            cases e1 : P.decl? e0.f with
            | none => rw [e1] at hb; simp at hb
            | some _ => rfl
          simp [har _ hdecl]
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
    exact ⟨ih v hv _ (fun e he => hS e (Uncurry.mem_killAll he).1) hn.1 h.1,
      ih k hk _ (fun e he => hS e (Uncurry.mem_kill.mp he).1) hn.2 h.2⟩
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
    exact ih _ (by omega) K hS (badHitAs_get hn j hj) (h _ ha)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [badHitC] at hn
    simp only [trC, codeOK] at h ⊢
    exact ih k hk _ (fun e he => hS e (Uncurry.mem_kill.mp he).1) hn h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [badHitC] at hn
    simp only [trC, codeOK] at h ⊢
    exact ih k hk _ (fun e he => hS e (Uncurry.mem_kill.mp he).1) hn h
  | _ => exact h

end Middle.Uncurry.Wf
