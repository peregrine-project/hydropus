import Middle.Known.WfChk

/-!
# Preservation of `WfPure` by the known-call pass: typings, self tail calls, `srcB`, `codeOK`

The known-call translation changes only `let` values, from `fvar y args` to `fap f (zs ++ args)`.
Hence the representations of the binders (`ctxList`) and of the join points (`jpList`) of the
translated code are those of the source (`ctxList_known`, `jpList_known`), and so are the typings
`declCtx`, `jpCtx` of a declaration; when no entry names the declaration itself, its self tail
calls are those of the source (`hasSelfTail_known`). the emitter's source check `srcB` (no read of
a join-point variable) holds after the translation (`srcB_known`): the arguments `zs` of an entry
were checked at the partial application, and an entry that mentions a join point bound later is
removed (`kill`). The check `codeOK` of `wcheck` holds since the callee of a known call is a
declaration, whose name is not an operation of `natOps` (`codeOK_known`).

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW

namespace Middle.Known.Wf

/-! ## Indexed traversals of alternatives -/

theorem finRange_flatMap {β : Type} (alts : Array (Alt .impure)) (F : Alt .impure → List β) :
    (List.finRange alts.size).flatMap (fun j => F alts[j]) = alts.toList.flatMap F := by
  simp [List.flatMap, ← List.ofFn_eq_map]; congr 1; apply List.ext_getElem <;> simp

theorem flatMap_map_alts {β : Type} {f g : Alt .impure → Alt .impure} (P : Code .impure → List β)
    (alts : Array (Alt .impure)) (h : ∀ a ∈ alts, P (f a).getCode = P (g a).getCode) :
    (List.finRange (alts.map f).size).flatMap (fun j => P (alts.map f)[j].getCode) =
      (List.finRange (alts.map g).size).flatMap (fun j => P (alts.map g)[j].getCode) := by
  rw [finRange_flatMap (alts.map f) (fun a => P a.getCode),
    finRange_flatMap (alts.map g) (fun a => P a.getCode)]
  simp only [Array.toList_map, List.flatMap_map]
  apply List.flatMap_congr
  intro a ha
  exact h a (Array.mem_toList_iff.mp ha)

theorem sizeOf_mem_alt {cs : Cases .impure} {a : Alt .impure} (h : a ∈ cs.alts) :
    sizeOf a.getCode < 1 + sizeOf cs := by
  have := Array.sizeOf_lt_of_mem h
  have := Alt.sizeOf_getCode_lt a
  have := Cases.sizeOf_alts_lt cs
  omega

theorem knownC_return_iff (ar : Name → Option Nat) (K : KEnv) (c : Code .impure) (y : FVarId) :
    wrapC (knownC ar K c) = .return y ↔ c = .return y := by
  constructor
  · intro h
    cases c with
    | jp d k => obtain ⟨⟩ := d; simp [wrapC, knownC] at h
    | cases cs => obtain ⟨⟩ := cs; simp [wrapC, knownC] at h
    | _ => simp_all [wrapC, knownC]
  · rintro rfl; rfl

/-! ## The typings -/

theorem ctxList_known (ar : Name → Option Nat) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K,
      ctxList (wrapC (knownC ar K c)) = ctxList (wrapC c) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC]
    rw [ctxList, ctxList]
    rw [ih k hk]
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC]
    rw [ctxList, ctxList]
    simp only [FunDecl.params, FunDecl.value]
    rw [ih v hv, ih k hk]
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, knownC]
    rw [knownAs_eq_map, wrapAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [ctxList, ctxList]
    simp only [Cases.alts]
    apply flatMap_map_alts
    intro a ha
    simp only [Function.comp, getCode_wrapA, getCode_knownA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) ha
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) K
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC]
    rw [ctxList, ctxList]
    exact ih k hk _
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC]
    rw [ctxList, ctxList]
    exact ih k hk _
  | _ => rfl

theorem jpList_known (ar : Name → Option Nat) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K,
      jpList (wrapC (knownC ar K c)) = jpList (wrapC c) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC]
    rw [jpList, jpList]
    rw [ih k hk]
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC]
    rw [jpList, jpList]
    simp only [FunDecl.params, FunDecl.value, FunDecl.fvarId]
    rw [ih v hv, ih k hk]
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, knownC]
    rw [knownAs_eq_map, wrapAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [jpList, jpList]
    simp only [Cases.alts]
    apply flatMap_map_alts
    intro a ha
    simp only [Function.comp, getCode_wrapA, getCode_knownA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) ha
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) K
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC]
    rw [jpList, jpList]
    exact ih k hk _
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC]
    rw [jpList, jpList]
    exact ih k hk _
  | _ => rfl

/-! ## Self tail calls -/

theorem any_congr_mem {α : Type} {alts : Array α} {p q : α → Bool}
    (h : ∀ a ∈ alts, p a = q a) : alts.any p = alts.any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [Array.any_eq_true']
  constructor
  · rintro ⟨a, ha, e⟩; exact ⟨a, ha, by rw [← h a ha]; exact e⟩
  · rintro ⟨a, ha, e⟩; exact ⟨a, ha, by rw [h a ha]; exact e⟩

theorem hasSelfTail_cases (self : Name) (cs : Cases .impure) :
    hasSelfTail self (.cases cs) = cs.alts.any (fun a => hasSelfTail self a.getCode) := by
  conv_lhs => unfold hasSelfTail
  rw [Array.any_subtype (g := fun a => hasSelfTail self a.getCode)]
  · simp
  · intro a _
    cases a with
    | alt _ _ _ h => cases h
    | ctorAlt i k h => simp [Alt.getCode]
    | default k => simp [Alt.getCode]
  · simp

theorem hasSelfTail_known (ar : Name → Option Nat) (self : Name) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K : KEnv,
      selfHitC ar self K c = false →
      hasSelfTail self (wrapC (knownC ar K c)) = hasSelfTail self (wrapC c) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K hn
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [selfHitC, Bool.or_eq_false_iff] at hn
    simp only [wrapC, knownC]
    unfold hasSelfTail
    simp only
    rw [ih k hk _ hn.2]
    congr 1
    by_cases hr : ∃ y, k = .return y
    · obtain ⟨y, rfl⟩ := hr
      simp only [knownC, wrapC]
      by_cases hfv : ∃ y' args, d.value = .fvar y' args
      · obtain ⟨y', args, hv⟩ := hfv
        rw [hv]
        cases hl : lookupK K y' with
        | none => simp [knownLV, hl, wrapLV]
        | some p =>
          obtain ⟨f, zs⟩ := p
          have h1 := hn.1
          rw [hv] at h1
          by_cases hc : (0 < args.size && ar f == some (zs.size + args.size)) = true
          · simp only [knownLV, hl, hc, ↓reduceIte, wrapLV]
            simp only [selfHitLV, hl, hc, Bool.true_and, beq_eq_false_iff_ne] at h1
            simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_and]
          · simp only [knownLV, hl, hc, Bool.false_eq_true, ↓reduceIte, wrapLV]
      · rw [knownLV_same ar K (fun y args e => hfv ⟨y, args, e⟩)]
    · have h1 : ∀ y, wrapC (knownC ar (extendK K d.fvarId d.value) k) ≠ .return y :=
        fun y e => hr ⟨y, (knownC_return_iff ar _ k y).mp e⟩
      have h2 : ∀ y, wrapC k ≠ .return y := fun y e => hr ⟨y, wrapC_return e⟩
      split <;> split <;> simp_all
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [selfHitC, Bool.or_eq_false_iff] at hn
    simp only [wrapC, knownC]
    unfold hasSelfTail
    simp only [FunDecl.value]
    rw [ih v hv _ hn.1, ih k hk (Known.kill x K) hn.2]
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [selfHitC] at hn
    simp only [wrapC, knownC]
    rw [knownAs_eq_map, wrapAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [hasSelfTail_cases, hasSelfTail_cases]
    simp only [Cases.alts, Array.any_map]
    apply any_congr_mem
    intro a ha
    simp only [Function.comp, getCode_wrapA, getCode_knownA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) ha
    simp only [Code.cases.sizeOf_spec] at hcN
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ha
    rw [ih _ (by omega) K (selfHitAs_get hn j hj)]
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [selfHitC] at hn
    simp only [wrapC, knownC]
    unfold hasSelfTail
    exact ih k hk _ hn
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [selfHitC] at hn
    simp only [wrapC, knownC]
    unfold hasSelfTail
    exact ih k hk _ hn
  | _ => rfl

/-! ## the emitter's source check -/

open SrcCheck in
theorem argsB_append (J : List FVarId) (a b : Array (Arg .impure)) :
    argsB J (a ++ b) = (argsB J a && argsB J b) := by
  simp [argsB, List.all_append]

open SrcCheck in
theorem argsB_cons {J : List FVarId} {x : FVarId} {zs : Array (Arg .impure)}
    (hm : argsMention x zs = false) (h : argsB J zs = true) : argsB (x :: J) zs = true := by
  simp only [argsB, List.all_eq_true] at h ⊢
  simp only [argsMention, List.any_eq_false] at hm
  intro a ha
  have h1 := h a ha
  have h2 := hm a ha
  cases a with
  | fvar y =>
    simp only [argB, List.contains_cons, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
    refine ⟨?_, by simpa using h1⟩
    simp only [beq_eq_false_iff_ne]
    intro e; subst e; simp at h2
  | _ => rfl

open SrcCheck in
/-- The entries' arguments read no join-point variable of `J`. -/
def JOK (J : List FVarId) (K : KEnv) : Prop := ∀ e ∈ K, argsB J e.2.2 = true

open SrcCheck in
/-- **The known-call translation keeps the emitter's source check `srcB`.** -/
theorem srcB_known (ar : Name → Option Nat) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (K : KEnv) (J : List FVarId), JOK J K →
      srcB J (wrapC c) = true → srcB J (wrapC (knownC ar K c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K J hK h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC] at h ⊢
    unfold srcB at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    have hK' : JOK J (extendK K d.fvarId d.value) := by
      intro e he
      unfold extendK at he
      split at he
      · rename_i f zs hh hv
        split at he
        · exact hK e (List.mem_filter.mp he).1
        · rcases List.mem_cons.mp he with rfl | he
          · have := h.1.1; rw [hv] at this; simpa [wrapLV, letB] using this
          · exact hK e (List.mem_filter.mp he).1
      · exact hK e (List.mem_filter.mp he).1
    refine ⟨⟨?_, h.1.2⟩, ih k hk _ J hK' h.2⟩
    by_cases hfv : ∃ y args, d.value = .fvar y args
    · obtain ⟨y, args, hv⟩ := hfv
      have h1 := h.1.1
      rw [hv] at h1 ⊢
      simp only [wrapLV, letB, Bool.and_eq_true] at h1
      cases hl : lookupK K y with
      | none => simp only [knownLV, hl, wrapLV, letB, Bool.and_eq_true]; exact h1
      | some p =>
        obtain ⟨f, zs⟩ := p
        by_cases hc : (0 < args.size && ar f == some (zs.size + args.size)) = true
        · simp only [knownLV, hl, hc, ↓reduceIte, wrapLV, letB, argsB_append, Bool.and_eq_true]
          exact ⟨hK _ (lookupK_mem hl), h1.2⟩
        · simp only [knownLV, hl, hc, Bool.false_eq_true, ↓reduceIte, wrapLV, letB,
            Bool.and_eq_true]
          exact h1
    · rw [knownLV_same ar K (fun y args e => hfv ⟨y, args, e⟩)]
      exact h.1.1
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC] at h ⊢
    unfold srcB at h ⊢
    simp only [FunDecl.value, FunDecl.fvarId, Bool.and_eq_true] at h ⊢
    refine ⟨⟨?_, ih v hv _ J (fun e he => hK e (mem_killAll he).1) h.1.2⟩,
      ih k hk _ (x :: J) ?_ h.2⟩
    · simpa [jpParams, FunDecl.params] using h.1.1
    · intro e he
      obtain ⟨h1, h2, h3⟩ := Known.mem_kill.mp he
      exact argsB_cons h3 (hK e h1)
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, knownC] at h ⊢
    rw [knownAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [wrapAs_eq_map] at h
    unfold srcB at h ⊢
    simp only [Cases.alts] at h ⊢
    refine all_alts_map2 alts (fun j hj hc => ?_) h
    simp only [Function.comp, getCode_wrapA, getCode_knownA] at hc ⊢
    have hs := sizeOf_alt_lt ⟨tn, rty, dsc, alts⟩ ⟨j, hj⟩
    simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN
    exact ih _ (by simp [Cases.alts] at hs; omega) K J hK hc
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC] at h ⊢
    unfold srcB at h ⊢
    exact ih k hk _ J (fun e he => hK e (List.mem_filter.mp he).1) h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [wrapC, knownC] at h ⊢
    unfold srcB at h ⊢
    exact ih k hk _ J (fun e he => hK e (List.mem_filter.mp he).1) h
  | _ => exact h

/-! ## The check `codeOK` of `wcheck` -/

theorem altlOK_eq : ∀ l : List (Alt .impure), altlOK l = l.all (fun a => codeOK a.getCode)
  | [] => rfl
  | a :: l => by
    simp only [altlOK, List.all_cons, altlOK_eq l]
    congr 1
    cases a <;> rfl

theorem altsOK_eq (alts : Array (Alt .impure)) :
    altsOK alts = alts.toList.all (fun a => codeOK a.getCode) := by
  rcases alts with ⟨l⟩
  simp [altsOK, altlOK_eq]

/-- **The known-call translation keeps `codeOK`** when no name with an arity is an excluded
operation. -/
theorem codeOK_known (ar : Name → Option Nat) (har : ∀ f n, ar f = some n → bad f = false) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (K : KEnv),
      codeOK c = true → codeOK (knownC ar K c) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [knownC, codeOK, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih k hk _ h.2⟩
    by_cases hfv : ∃ y args, d.value = .fvar y args
    · obtain ⟨y, args, hv⟩ := hfv
      rw [hv]
      cases hl : lookupK K y with
      | none => simp [knownLV, hl, letOK]
      | some p =>
        obtain ⟨f, zs⟩ := p
        by_cases hc : (0 < args.size && ar f == some (zs.size + args.size)) = true
        · simp only [knownLV, hl, hc, ↓reduceIte, letOK]
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          simp [har f _ hc.2]
        · simp [knownLV, hl, hc, letOK]
    · rw [knownLV_same ar K (fun y args e => hfv ⟨y, args, e⟩)]
      exact h.1
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [knownC, codeOK, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv _ h.1, ih k hk _ h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [knownC, codeOK] at h ⊢
    rw [knownAs_eq_map, altsOK_eq]
    rw [altsOK_eq] at h
    simp only [Array.toList_map, List.all_map, List.all_eq_true, Function.comp] at h ⊢
    intro a ha
    rw [getCode_knownA]
    have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) K (h a ha)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [knownC, codeOK] at h ⊢
    exact ih k hk _ h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [knownC, codeOK] at h ⊢
    exact ih k hk _ h
  | _ => exact h

end Middle.Known.Wf
