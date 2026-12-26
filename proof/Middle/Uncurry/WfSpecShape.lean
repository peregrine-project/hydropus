import Middle.Uncurry.WfSpecWrap

/-!
# Typings and self tail calls through uncurrying with a specialization table (P3)

The translation `trC P S K`, with any table `S`, keeps the typing of the binders (`ctxList_tr`), the
join points (`jpList_tr`) and the absence or presence of self tail calls (`hasSelfTail_tr`). It
changes only `let` values; a created call is not a self tail call when its callee is not `self`,
which `badHitC` checks through `callee`. `declB_trC`: under the condition `selfOKS` the translated
declaration passes the code generator's check `declB`.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (finRange_flatMap flatMap_map_alts sizeOf_mem_alt hasSelfTail_cases
  any_congr_mem wrapC_return getCode_wrapA wrapAs_eq_map all_alts_map2 argsB_append argsB_cons)

namespace Middle.Uncurry.WfC

open Middle.Uncurry
open Middle.Uncurry.Wf (lookupK_mem trLV_same trAs_eq_map getCode_trA)

theorem trC_return_iff (P : LcnfProof.Impure.IProg) (S : STab) (K : KEnv) (c : Code .impure) (y : FVarId) :
    wrapC (trC P S K c) = .return y ↔ c = .return y := by
  constructor
  · intro h
    cases c with
    | jp d k => obtain ⟨⟩ := d; simp [wrapC, trC] at h
    | cases cs => obtain ⟨⟩ := cs; simp [wrapC, trC] at h
    | _ => simp_all [wrapC, trC]
  · rintro rfl; rfl

/-! ## The typings -/

theorem ctxList_tr (P : LcnfProof.Impure.IProg) (S : STab) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K,
      ctxList (wrapC (trC P S K c)) = ctxList (wrapC c) := by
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

theorem jpList_tr (P : LcnfProof.Impure.IProg) (S : STab) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K,
      jpList (wrapC (trC P S K c)) = jpList (wrapC c) := by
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

theorem hasSelfTail_tr (P : LcnfProof.Impure.IProg) (S : STab) (self : Name) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K : KEnv,
      badHitC P S self K c = false →
      hasSelfTail self (wrapC (trC P S K c)) = hasSelfTail self (wrapC c) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K hn
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [badHitC, Bool.or_eq_false_iff] at hn
    simp only [wrapC, trC]
    unfold hasSelfTail
    simp only
    rw [ih k hk _ hn.2]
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
            simp only [beq_eq_false_iff_ne.mpr h1.1, Bool.false_and]
          · simp only [trLV, hl, hc, Bool.false_eq_true, ↓reduceIte, wrapLV]
      · rw [trLV_same P K (fun y args e => hfv ⟨y, args, e⟩)]
    · have h1 : ∀ y, wrapC (trC P S (extendK P S K d.fvarId d.value) k) ≠ .return y :=
        fun y e => hr ⟨y, (trC_return_iff P S _ k y).mp e⟩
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
    rw [ih v hv _ hn.1, ih k hk (Uncurry.kill x K) hn.2]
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
    rw [ih _ (by omega) K (badHitAs_get hn j hj)]
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [badHitC] at hn
    simp only [wrapC, trC]
    unfold hasSelfTail
    exact ih k hk _ hn
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [badHitC] at hn
    simp only [wrapC, trC]
    unfold hasSelfTail
    exact ih k hk _ hn
  | _ => rfl

/-! ## One source declaration -/

/-- The condition of a declaration with the table: its translation creates no refused call
(`badHitC` with the table). -/
def selfOKS (P : LcnfProof.Impure.IProg) (S : STab) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => !badHitC P S d.name List.nil b
  | .extern _ => true

open Middle.Known.Wf (declCtx_eq jpCtx_eq declCtxP_congr) in
/-- **Uncurrying a source declaration with a specialization table keeps `declB`.** -/
theorem declB_trC {R : RtCtx} {Pg Pg' : IProg} (P : LcnfProof.Impure.IProg) (S : STab)
    (hPg : PgSub Pg Pg')
    (hrn : ∀ f n, (P.decl? f).isSome → P.arity? f = some n →
      rn f = f ∧ ∀ dd, objSigB Pg f = some dd → dd.params.size = n)
    (hW1 : ∀ g w, wrapOf P S g = some w → w.sp = none → ∃ dd, objSigB Pg (rn w.g₂) = some dd)
    (hW2 : ∀ (Γ : Ctx) g w (d : LetDecl .impure) act, wrapOf P S g = some w →
      fapB Pg Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true)
    (hS : ∀ e ∈ S, ∃ dd, objSigB Pg' (specName e.1) = some dd ∧
      ∀ n, P.arity? e.1 = some n → dd.params.size = n)
    (d : Decl .impure) (hn : selfOKS P S d = true) (h : declB R Pg (wrapDecl d) = true) :
    declB R Pg' (wrapDecl (trDecl P S d)) = true := by
  unfold declB at h ⊢
  cases hv : d.value with
  | extern e => simp [wrapDecl, hv] at h
  | code b =>
    simp only [selfOKS, hv, Bool.not_eq_true'] at hn
    simp only [wrapDecl, trDecl, hv] at h ⊢
    have hc : ctxList (wrapC (trC P S List.nil b)) = ctxList (wrapC b) :=
      ctxList_tr P S _ b (Nat.lt_succ_self _) List.nil
    have hj : jpList (wrapC (trC P S List.nil b)) = jpList (wrapC b) :=
      jpList_tr P S _ b (Nat.lt_succ_self _) List.nil
    have hs : hasSelfTail d.name (wrapC (trC P S List.nil b)) =
        hasSelfTail d.name (wrapC b) :=
      hasSelfTail_tr P S d.name _ b (Nat.lt_succ_self _) List.nil hn
    simp only [declCtx_eq, jpCtx_eq, declCtxP_congr hc, hj, hs] at h ⊢
    split at h
    · rename_i tys rt htys hrt
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      split
      · rename_i hst
        simp only [hst, ↓reduceIte] at h
        exact chk_trC P S (fun s ps e => by cases e; rfl) hPg hrn hW1 (hW2 _) hS _ b
          (Nat.lt_succ_self _) List.nil (fun e he => by cases he) hn h.2
      · rename_i hst
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
        exact chk_trC (self := d.name) P S (fun s ps e => by cases e) hPg hrn hW1 (hW2 _) hS _ b
          (Nat.lt_succ_self _) List.nil (fun e he => by cases he) hn h.2
    · cases h

end Middle.Uncurry.WfC
