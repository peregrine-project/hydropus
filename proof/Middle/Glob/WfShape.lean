import Middle.Glob.WfChk

/-!
# Preservation of `WfPure` by the pass of constants as shared values (P5): shapes

The translation `gC K E` changes only `let` values, so the typings of the binders and join
points are those of the source (`ctxList_glob`, `jpList_glob`); the self tail calls are kept when
the declaration is not a selected constant (`hasSelfTail_glob`); the emitter's source check and
`codeOK` hold after the translation (`srcB_glob`, `codeOK_glob`). The entry's prelude
`initCode K` binds the leading parameters as objects (`ctxList_initCode`, `chk_initCode`).

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (finRange_flatMap flatMap_map_alts sizeOf_mem_alt hasSelfTail_cases
  any_congr_mem wrapC_return getCode_wrapA wrapAs_eq_map all_alts_map2 argsB_append)

namespace Middle.Glob.Wf

open Middle.Glob

/-! ## The typings -/

theorem ctxList_glob (K E : List Name) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N →
      ctxList (wrapC (gC K E c)) = ctxList (wrapC c) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    rw [ctxList, ctxList]
    rw [ih k hk]
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    rw [ctxList, ctxList]
    simp only [FunDecl.params, FunDecl.value]
    rw [ih v hv, ih k hk]
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, gC]
    rw [gAs_eq_map, wrapAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [ctxList, ctxList]
    simp only [Cases.alts]
    apply flatMap_map_alts
    intro a ha
    simp only [Function.comp, getCode_wrapA, getCode_gA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) ha
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    rw [ctxList, ctxList]
    exact ih k hk
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    rw [ctxList, ctxList]
    exact ih k hk
  | _ => rfl

theorem jpList_glob (K E : List Name) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N →
      jpList (wrapC (gC K E c)) = jpList (wrapC c) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    rw [jpList, jpList]
    rw [ih k hk]
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    rw [jpList, jpList]
    simp only [FunDecl.params, FunDecl.value, FunDecl.fvarId]
    rw [ih v hv, ih k hk]
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, gC]
    rw [gAs_eq_map, wrapAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [jpList, jpList]
    simp only [Cases.alts]
    apply flatMap_map_alts
    intro a ha
    simp only [Function.comp, getCode_wrapA, getCode_gA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) ha
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    rw [jpList, jpList]
    exact ih k hk
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    rw [jpList, jpList]
    exact ih k hk
  | _ => rfl

/-! ## Self tail calls -/

theorem gC_return_iff (K E : List Name) (c : Code .impure) (y : FVarId) :
    wrapC (gC K E c) = .return y ↔ c = .return y := by
  constructor
  · intro h
    cases c with
    | jp d k => obtain ⟨⟩ := d; simp [wrapC, gC] at h
    | cases cs => obtain ⟨⟩ := cs; simp [wrapC, gC] at h
    | _ => simp_all [wrapC, gC]
  · rintro rfl; rfl

theorem hasSelfTail_glob (K E : List Name) (self : Name) (hself : K.contains self = false) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N →
      hasSelfTail self (wrapC (gC K E c)) = hasSelfTail self (wrapC c) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    unfold hasSelfTail
    simp only
    rw [ih k hk]
    congr 1
    by_cases hr : ∃ y, k = .return y
    · obtain ⟨y, rfl⟩ := hr
      simp only [gC, wrapC]
      cases hv : d.value with
      | fap f args hh =>
        by_cases hc : (args.isEmpty && K.contains f) = true
        · have hc' := hc
          simp only [Bool.and_eq_true] at hc'
          have hne : f ≠ self := fun e => by subst e; rw [hc'.2] at hself; cases hself
          simp only [gLV, hc, ↓reduceIte, wrapLV]
          simp [hne]
        · by_cases he : extE K E f = true
          · simp only [gLV, hc, he, ↓reduceIte, wrapLV, Bool.false_eq_true]
          · simp only [gLV, hc, he, ↓reduceIte, wrapLV, Bool.false_eq_true]
      | pap f args hh =>
        by_cases he : extE K E f = true
        · simp only [gLV, he, ↓reduceIte, wrapLV]
        · simp only [gLV, he, ↓reduceIte, wrapLV, Bool.false_eq_true]
      | _ => simp [gLV]
    · have h1 : ∀ y, wrapC (gC K E k) ≠ .return y :=
        fun y e => hr ⟨y, (gC_return_iff K E k y).mp e⟩
      have h2 : ∀ y, wrapC k ≠ .return y := fun y e => hr ⟨y, wrapC_return e⟩
      split <;> split <;> simp_all
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    unfold hasSelfTail
    simp only [FunDecl.value]
    rw [ih v hv, ih k hk]
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, gC]
    rw [gAs_eq_map, wrapAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [hasSelfTail_cases, hasSelfTail_cases]
    simp only [Cases.alts, Array.any_map]
    apply any_congr_mem
    intro a ha
    simp only [Function.comp, getCode_wrapA, getCode_gA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) ha
    simp only [Code.cases.sizeOf_spec] at hcN
    rw [ih _ (by omega)]
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    unfold hasSelfTail
    exact ih k hk
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC]
    unfold hasSelfTail
    exact ih k hk
  | _ => rfl

/-! ## the emitter's source check -/

open SrcCheck in
theorem argsB_gArgs {J : List FVarId} (hJ : ∀ y ∈ J, isG y = false) (K : List Name) :
    argsB J (gArgs K) = true := by
  simp only [argsB, gArgs, List.toList_toArray, List.all_map, List.all_eq_true, Function.comp]
  intro c _
  simp only [argB, Bool.not_eq_true']
  cases e : J.contains (gOf c) with
  | false => rfl
  | true =>
    have := hJ _ (List.contains_iff_mem.mp e)
    rw [isG_gOf] at this; cases this

theorem bOKAl_get : ∀ (l : List (Alt .impure)) (j : Nat) (hj : j < l.length),
    bOKAl l = true → bOKC l[j].getCode = true
  | [], _, hj, _ => by cases hj
  | a :: l, 0, _, h => by
    simp only [bOKAl, Bool.and_eq_true] at h
    cases a <;> simpa [bOKA, Alt.getCode] using h.1
  | a :: l, j + 1, hj, h => by
    simp only [bOKAl, Bool.and_eq_true] at h
    exact bOKAl_get l j (by simp at hj; omega) h.2

open SrcCheck in
theorem srcB_glob (K E : List Name) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (J : List FVarId), (∀ y ∈ J, isG y = false) →
      bOKC c = true → srcB J (wrapC c) = true → srcB J (wrapC (gC K E c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN J hJ hb h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [bOKC, Bool.and_eq_true] at hb
    simp only [wrapC, gC] at h ⊢
    unfold srcB at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨⟨?_, h.1.2⟩, ih k hk J hJ hb.2 h.2⟩
    have h1 := h.1.1
    cases hv : d.value with
    | fap f args hh =>
      rw [hv] at h1
      by_cases hc : (args.isEmpty && K.contains f) = true
      · simp only [gLV, hc, ↓reduceIte, wrapLV, letB, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨?_, rfl⟩
        cases e : J.contains (gOf f) with
        | false => rfl
        | true =>
          have := hJ _ (List.contains_iff_mem.mp e)
          rw [isG_gOf] at this; cases this
      · by_cases he : extE K E f = true
        · simp only [gLV, hc, he, ↓reduceIte, wrapLV, letB, Bool.false_eq_true, argsB_append,
            Bool.and_eq_true]
          simp only [wrapLV, letB] at h1
          exact ⟨argsB_gArgs hJ K, h1⟩
        · simp only [gLV, hc, he, ↓reduceIte, wrapLV, letB, Bool.false_eq_true]
          simpa [wrapLV, letB] using h1
    | pap f args hh =>
      rw [hv] at h1
      by_cases he : extE K E f = true
      · simp only [gLV, he, ↓reduceIte, wrapLV, letB, argsB_append, Bool.and_eq_true]
        simp only [wrapLV, letB] at h1
        exact ⟨argsB_gArgs hJ K, h1⟩
      · simp only [gLV, he, ↓reduceIte, wrapLV, letB, Bool.false_eq_true]
        simpa [wrapLV, letB] using h1
    | _ => rw [hv] at h1; exact h1
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [bOKC, Bool.and_eq_true, Bool.not_eq_true'] at hb
    simp only [wrapC, gC] at h ⊢
    unfold srcB at h ⊢
    simp only [FunDecl.value, FunDecl.fvarId, Bool.and_eq_true] at h ⊢
    refine ⟨⟨by simpa [jpParams, FunDecl.params] using h.1.1, ih v hv J hJ hb.1.2 h.1.2⟩,
      ih k hk _ ?_ hb.2 h.2⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hb.1.1.1
    · exact hJ y hy
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [bOKC] at hb
    simp only [wrapC, gC] at h ⊢
    rw [gAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [wrapAs_eq_map] at h
    unfold srcB at h ⊢
    simp only [Cases.alts] at h ⊢
    refine all_alts_map2 alts (fun j hj hc => ?_) h
    simp only [Function.comp, getCode_wrapA, getCode_gA] at hc ⊢
    have hs := sizeOf_alt_lt ⟨tn, rty, dsc, alts⟩ ⟨j, hj⟩
    simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN
    refine ih _ (by simp [Cases.alts] at hs; omega) J hJ ?_ hc
    rcases alts with ⟨l⟩
    simp only [bOKAs] at hb
    simp only [List.getElem_toArray]
    exact bOKAl_get l j (by simpa using hj) hb
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [bOKC, Bool.and_eq_true] at hb
    simp only [wrapC, gC] at h ⊢
    unfold srcB at h ⊢
    exact ih k hk J hJ hb.2 h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [bOKC, Bool.and_eq_true] at hb
    simp only [wrapC, gC] at h ⊢
    unfold srcB at h ⊢
    exact ih k hk J hJ hb.2 h
  | _ => exact h

/-! ## `codeOK`, stores -/

open Middle.Known.Wf (altsOK_eq) in
theorem codeOK_glob (K E : List Name) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → codeOK c = true →
      codeOK (gC K E c) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [gC, codeOK, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih k hk h.2⟩
    have h1 := h.1
    cases hv : d.value with
    | fap f args hh =>
      rw [hv] at h1
      simp only [gLV]
      split
      · rfl
      · split <;> exact h1
    | pap f args hh =>
      rw [hv] at h1
      simp only [gLV]
      split <;> exact h1
    | _ => rw [hv] at h1; exact h1
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [gC, codeOK, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv h.1, ih k hk h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [gC, codeOK] at h ⊢
    rw [gAs_eq_map, altsOK_eq]
    rw [altsOK_eq] at h
    simp only [Array.toList_map, List.all_map, List.all_eq_true, Function.comp] at h ⊢
    intro a ha
    rw [getCode_gA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) (h a ha)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [gC, codeOK] at h ⊢
    exact ih k hk h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [gC, codeOK] at h ⊢
    exact ih k hk h
  | _ => exact h

theorem noStore_glob (K E : List Name) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → Middle.Known.Wf.noStoreC c = true →
      Middle.Known.Wf.noStoreC (wrapC (gC K E c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC, Middle.Known.Wf.noStoreC] at h ⊢
    exact ih k hk h
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC, Middle.Known.Wf.noStoreC, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv h.1, ih k hk h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, gC, Middle.Known.Wf.noStoreC] at h ⊢
    rw [gAs_eq_map, wrapAs_eq_map, Array.map_map]
    rcases alts with ⟨l⟩
    simp only [List.map_toArray, Middle.Known.Wf.noStoreAs] at h ⊢
    induction l with
    | nil => rfl
    | cons a l ihl =>
      simp only [List.map_cons, Middle.Known.Wf.noStoreAl, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ihl ?_ h.2⟩
      · rw [Middle.Known.Wf.noStoreA_eq, Function.comp, getCode_wrapA, getCode_gA]
        rw [Middle.Known.Wf.noStoreA_eq] at h
        have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨a :: l⟩⟩)
          (by show a ∈ (⟨a :: l⟩ : Array (Alt .impure)); simp)
        simp only [Code.cases.sizeOf_spec] at hcN
        exact ih _ (by omega) h.1
      · simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN ⊢
        simp only [Array.mk.sizeOf_spec, List.cons.sizeOf_spec] at hcN ⊢
        omega
  | sset => simp [Middle.Known.Wf.noStoreC] at h
  | uset => simp [Middle.Known.Wf.noStoreC] at h
  | _ => exact h

/-! ## The entry's prelude -/

/-- The binder of the prelude for the constant `c`. -/
def initDecl (c : Name) : LetDecl .impure :=
  { fvarId := gOf c, binderName := `x, type := LcnfProof.PassB.tobjTy, value := .fap c #[] }

theorem initCode_cons (c : Name) (L : List Name) (k : Code .impure) :
    initCode (c :: L) k = .let (initDecl c) (initCode L k) := rfl

theorem wrapC_initCode (L : List Name) (c : Code .impure) :
    wrapC (initCode L c) = initCode L (wrapC c) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [initCode_cons, initCode_cons, ← ih]; rfl

theorem ctxList_initCode (L : List Name) (c : Code .impure) :
    ctxList (initCode L c) = L.map (fun a => (gOf a, RTy.obj)) ++ ctxList c := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [initCode_cons, ctxList, ih]; rfl

theorem jpList_initCode (L : List Name) (c : Code .impure) :
    jpList (initCode L c) = jpList c := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [initCode_cons, jpList, ih]

theorem hasSelfTail_initCode (self : Name) (L : List Name) (hL : ∀ a ∈ L, a ≠ self)
    (c : Code .impure) : hasSelfTail self (initCode L c) = hasSelfTail self c := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [initCode_cons]
    conv_lhs => unfold hasSelfTail
    rw [ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))]
    have hne : (a == self) = false := beq_eq_false_iff_ne.mpr (hL a (List.mem_cons_self ..))
    simp only [initDecl]
    split <;> simp_all

open SrcCheck in
theorem srcB_initCode (L : List Name) (c : Code .impure) :
    srcB List.nil (initCode L c) = srcB List.nil c := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [initCode_cons]
    conv_lhs => unfold srcB
    rw [ih]
    simp [initDecl, letB, argsB]

theorem codeOK_initCode (L : List Name) (hL : ∀ a ∈ L, bad a = false) (c : Code .impure) :
    codeOK (initCode L c) = codeOK c := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [initCode_cons]
    simp only [codeOK, initDecl, letOK, hL a (List.mem_cons_self ..), Bool.not_false,
      Bool.true_and]
    exact ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))

theorem noStore_initCode (L : List Name) (c : Code .impure) :
    Middle.Known.Wf.noStoreC (initCode L c) = Middle.Known.Wf.noStoreC c := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [initCode_cons]; simp only [Middle.Known.Wf.noStoreC]; exact ih

theorem chk_initCode {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} (L : List Name)
    (hf : ∀ a ∈ L, fapB Pg Γ (initDecl a) a #[] = true)
    (hs : ∀ s ps, sl = some (s, ps) → ∀ a ∈ L, a ≠ s) {c : Code .impure}
    (h : chkB false R Pg sl Δ rt Γ c = true) : chkB false R Pg sl Δ rt Γ (initCode L c) = true := by
  induction L with
  | nil => exact h
  | cons a L ih =>
    rw [initCode_cons]
    have ih' := ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      (fun s ps e b hb => hs s ps e b (List.mem_cons_of_mem _ hb))
    unfold chkB
    simp only [initDecl]
    rcases e : sl with _ | ⟨s, ps⟩
    · rw [e] at ih'
      simp only [Bool.and_eq_true]
      exact ⟨hf a (List.mem_cons_self ..), ih'⟩
    · have hne : a ≠ s := hs s ps e a (List.mem_cons_self ..)
      rw [e] at ih'
      simp only [hne, ↓reduceIte, Bool.and_eq_true]
      exact ⟨hf a (List.mem_cons_self ..), ih'⟩

/-! ## The selected constants -/

theorem extE_of_K {K E : List Name} {f : Name} (h : K.contains f = true) : extE K E f = false := by
  unfold extE ext; rw [h]; simp

theorem chainB_static (K : List Name) (R : RtCtx) (Γ : Ctx) (x : FVarId) (i : CtorInfo)
    (keys : List Nat) : ∀ {c : Code .impure}, staticC K c = true →
      chainB R Γ x i keys (wrapC c) = some (wrapC c)
  | .let _ _, _ => by simp [wrapC, chainB]
  | .return _, _ => by simp [wrapC, chainB]
  | .sset .., h => by simp [staticC] at h
  | .uset .., h => by simp [staticC] at h
  | .jp .., h => by simp [staticC] at h
  | .cases .., h => by simp [staticC] at h
  | .jmp .., h => by simp [staticC] at h
  | .unreach .., h => by simp [staticC] at h
  | .fun .., h => by simp [staticC] at h
  | .oset .., h => by simp [staticC] at h
  | .setTag .., h => by simp [staticC] at h
  | .inc .., h => by simp [staticC] at h
  | .dec .., h => by simp [staticC] at h
  | .del .., h => by simp [staticC] at h

/-- **The body of a selected constant keeps the check in the new program.** -/
theorem chk_static {R : RtCtx} {Pg Pg' : IProg} {K E : List Name} (hPg : PgRelG K E Pg Pg')
    {sl : Option (Name × List RTy)} (hsl0 : ∀ s ps, sl = some (s, ps) → extE K E s = false)
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} :
    ∀ (c : Code .impure), staticC K c = true → chkB false R Pg sl Δ rt Γ (wrapC c) = true →
      chkB false R Pg' sl Δ rt Γ (wrapC c) = true
  | .let d k, hs, h => by
    simp only [staticC, Bool.and_eq_true] at hs
    simp only [wrapC] at h ⊢
    have hsl : sl = sl.map (fun p => (p.1, tysG K E p.1 p.2)) := by
      rcases e : sl with _ | ⟨s, ps⟩
      · rfl
      · simp [tysG, hsl0 s ps e]
    refine chk_let_mono (sl' := sl) hPg (fun _ _ h => h) _ _ _ ?_ ?_ hsl
      (chk_static hPg hsl0 k hs.2) ?_ (fun y hy => hy) h
    · intro f args hh e
      cases hv : d.value with
      | fap f0 args0 hh0 =>
        simp only [hv, wrapLV, LetValue.fap.injEq] at e
        obtain ⟨rfl, -⟩ := e
        have := hs.1; rw [hv] at this
        simp only [staticLV, Bool.and_eq_true] at this
        exact extE_of_K this.2
      | _ => simp [hv, wrapLV] at e
    · intro f args hh e
      cases hv : d.value with
      | pap f0 args0 hh0 =>
        have := hs.1; rw [hv] at this
        simp [staticLV] at this
      | _ => simp [hv, wrapLV] at e
    · intro x i k1 hc1 hk1
      rw [chainB_static K R Γ x i List.nil hs.2] at hc1
      cases hc1
      exact ⟨_, chainB_static K R Γ x i List.nil hs.2, chk_static hPg hsl0 k hs.2 hk1⟩
  | .return y, _, h => by
    simp only [wrapC] at h ⊢; unfold chkB at h ⊢; exact h
  | .sset .., h, _ => by simp [staticC] at h
  | .uset .., h, _ => by simp [staticC] at h
  | .jp .., h, _ => by simp [staticC] at h
  | .cases .., h, _ => by simp [staticC] at h
  | .jmp .., h, _ => by simp [staticC] at h
  | .unreach .., h, _ => by simp [staticC] at h
  | .fun .., h, _ => by simp [staticC] at h
  | .oset .., h, _ => by simp [staticC] at h
  | .setTag .., h, _ => by simp [staticC] at h
  | .inc .., h, _ => by simp [staticC] at h
  | .dec .., h, _ => by simp [staticC] at h
  | .del .., h, _ => by simp [staticC] at h

end Middle.Glob.Wf
