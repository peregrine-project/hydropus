import Middle.Known.Wf

/-!
# P1 (known calls) with created self calls outside loops

The condition `selfOK` forbids every call of a declaration that the translation creates in its
own body. It fails for a recursive function: a fixpoint lifted by pass B calls itself through a
partial application, which P1 turns into a known call. The emitter's check refuses a created self
call only when the declaration is checked as a loop, that is when its body (before or after the
translation) has a self tail call. `selfOK2` also admits the created self calls when neither body
has a self tail call. The check is then the call check (`sl = none`), under which a call of the
declaration itself is a call of a global (`chk_known` with a name that has no arity,
`exists_arOf_none`, `selfHitC_none`).

`declB_known2`: under `selfOK2` the translation of a declaration keeps the check `declB`.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW

namespace Middle.Known.Wf

open Middle.Known

/-- The condition of a declaration: the translation creates no call of the declaration itself,
or neither the body nor its translation has a self tail call. -/
def selfOK2 (ar : Name → Option Nat) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => !selfHitC ar d.name List.nil b ||
      (!hasSelfTail d.name (wrapC b) && !hasSelfTail d.name (wrapC (knownC ar List.nil b)))
  | .extern _ => true

/-- **The weaker condition of P1.** -/
def noSelfCallDs2 (ds : Array (Decl .impure)) : Bool := ds.toList.all (selfOK2 (arOf ds))

theorem selfOK2_of {ar : Name → Option Nat} {d : Decl .impure} (h : selfOK ar d = true) :
    selfOK2 ar d = true := by
  unfold selfOK at h
  unfold selfOK2
  split at h <;> simp_all

theorem noSelfCallDs2_of {ds : Array (Decl .impure)} (h : noSelfCallDs ds = true) :
    noSelfCallDs2 ds = true := by
  simp only [noSelfCallDs, noSelfCallDs2, List.all_eq_true] at h ⊢
  exact fun d hd => selfOK2_of (h d hd)

/-- A name without an arity is never hit. -/
theorem selfHitC_none (ar : Name → Option Nat) (s : Name) (hs : ar s = none) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K, selfHitC ar s K c = false := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [selfHitC, Bool.or_eq_false_iff]
    refine ⟨?_, ih k hk _⟩
    unfold selfHitLV
    split
    · split
      · rename_i f zs _
        by_cases hf : f = s
        · subst hf; simp [hs]
        · simp [hf]
      · rfl
    · rfl
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [selfHitC, Bool.or_eq_false_iff]
    exact ⟨ih v hv _, ih k hk _⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [selfHitC]
    rcases alts with ⟨l⟩
    simp only [selfHitAs]
    induction l with
    | nil => rfl
    | cons a l ihl =>
      simp only [selfHitAl, Bool.or_eq_false_iff]
      refine ⟨?_, ihl ?_⟩
      · rw [selfHitA_eq]
        have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨a :: l⟩⟩)
          (by show a ∈ (⟨a :: l⟩ : Array (Alt .impure)); simp)
        simp only [Code.cases.sizeOf_spec] at hcN
        exact ih _ (by omega) K
      · simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN ⊢
        simp only [Array.mk.sizeOf_spec, List.cons.sizeOf_spec] at hcN ⊢
        omega
  | sset x i off y ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [selfHitC]; exact ih k hk _
  | uset x i y k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [selfHitC]; exact ih k hk _
  | _ => rfl

/-- **The known-call translation keeps `declB`** under `selfOK2`, given a name without arity. -/
theorem declB_known2 {R : RtCtx} {Pg Pg' : IProg} (ar : Name → Option Nat) (hPg : PgRel Pg Pg')
    (hrn : ∀ f n, ar f = some n → rn f = f ∧ ∀ dd, objSigB Pg f = some dd → dd.params.size = n)
    (s₀ : Name) (hs₀ : ar s₀ = none)
    (d : Decl .impure) (hn : selfOK2 ar d = true) (h : declB R Pg (wrapDecl d) = true) :
    declB R Pg' (wrapDecl (knownDecl ar d)) = true := by
  cases hv : d.value with
  | extern e => simp [declB, wrapDecl, hv] at h
  | code b =>
    have hn' := hn
    simp only [selfOK2, hv, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hn'
    rcases hn' with hn1 | ⟨hst1, hst2⟩
    · exact declB_known ar hPg hrn d (by simp [selfOK, hv, hn1]) h
    · unfold declB at h ⊢
      simp only [wrapDecl, knownDecl, hv] at h ⊢
      have hc : ctxList (wrapC (knownC ar List.nil b)) = ctxList (wrapC b) :=
        ctxList_known ar _ b (Nat.lt_succ_self _) List.nil
      have hj : jpList (wrapC (knownC ar List.nil b)) = jpList (wrapC b) :=
        jpList_known ar _ b (Nat.lt_succ_self _) List.nil
      simp only [declCtx_eq, jpCtx_eq, declCtxP_congr hc, hj, hst1, hst2] at h ⊢
      split at h
      · simp only [Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        refine ⟨h.1, ?_⟩
        exact chk_known ar (self := s₀) (fun s ps e => by cases e) hPg hrn _ b
          (Nat.lt_succ_self _) List.nil (fun e he => by cases he)
          (selfHitC_none ar s₀ hs₀ _ b (Nat.lt_succ_self _) List.nil) h.2
      · cases h

/-- A name that is no declaration's. -/
theorem exists_arOf_none (ds : Array (Decl .impure)) : ∃ s, arOf ds s = none := by
  let M : Nat := (ds.toList.map fun d => sizeOf d.name).foldr (· + ·) 0
  have hle : ∀ d ∈ ds.toList, sizeOf d.name ≤ M := by
    intro d hd
    show sizeOf d.name ≤ (ds.toList.map fun d => sizeOf d.name).foldr (· + ·) 0
    generalize ds.toList = l at hd
    induction l with
    | nil => cases hd
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hd with rfl | hd
      · omega
      · have := ih hd; omega
  refine ⟨Name.num .anonymous M, ?_⟩
  cases e : arOf ds (Name.num .anonymous M) with
  | none => rfl
  | some n =>
    obtain ⟨d, hd, -⟩ := arOf_some e
    have hm := List.mem_of_find?_eq_some hd
    have hn : d.name = Name.num .anonymous M := by simpa using List.find?_some hd
    have := hle d hm
    rw [hn] at this
    simp only [Name.num.sizeOf_spec, sizeOf_nat] at this
    omega

theorem inFragment_known2 {ds : Array (Decl .impure)} (hw : wcheck ds = true)
    (hn : noSelfCallDs2 ds = true) (R : RtCtx)
    (h : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    InFragment R (IProg.ofDeclsP (wrapDs (knownDs ds))) (wrapDs (knownDs ds)) = true := by
  obtain ⟨s₀, hs₀⟩ := exists_arOf_none ds
  simp only [InFragment, List.all_eq_true] at h ⊢
  intro x hx
  rw [wrapDs_knownDs] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact declB_known2 _ (pgRel_known ds) (hrn_known hw) s₀ hs₀ d (List.all_eq_true.mp hn d hd)
      (h _ (mem_wrapDs_left hd))
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    have := declB_known (R := R) (arOf ds) (pgRel_known ds) (hrn_known hw) (wrapper g)
      (selfOK_wrapper _ g) (by rw [wrapDecl_wrapper]; exact h _ (mem_wrapDs_right ds hg))
    rwa [knownDecl_wrapper, wrapDecl_wrapper] at this

theorem knownDs_wfAt2 (w : List ((Name × Nat) × Nat)) {ds : Array (Decl .impure)}
    (h : WfPureAt w ds) (hn : noSelfCallDs2 ds = true) : WfPureAt w (knownDs ds) where
  wcheck := wcheck_known h.wcheck
  frag := by
    rw [rtOfP_known]
    exact inFragment_known2 h.wcheck hn _ h.frag
  src := srcProgB_known ds h.src
  names := by rw [namesP2_known]; exact h.names
  ar := by rw [arB_known]; exact h.ar
  sig := by rw [sigBP_known]; exact h.sig

/-- **P1, corrected statement with the weaker self-call condition**: the known-call pass keeps
`WfPure` on programs where each declaration either gets no call of itself or is checked without
the self loop before and after the translation (`noSelfCallDs2`), and no body has a store. -/
theorem P1_corrected2 (ds : Array (Decl .impure)) (h : Pipeline.Spec.WfPure ds)
    (hn : noSelfCallDs2 ds = true) (hs : noStoreDs ds = true) :
    Pipeline.Spec.WfPure (knownDs ds) := by
  have h2 := knownDs_wfAt2 _ ((wfPure_iff_at ds).mp h) hn
  exact (wfPure_iff_at _).mpr ⟨h2.wcheck, inFragment_width (noStoreD_wrapDs_known hs) h2.frag,
    h2.src, h2.names, h2.ar, h2.sig⟩

end Middle.Known.Wf
