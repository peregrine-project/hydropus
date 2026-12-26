import Middle.Glob.Wf

/-!
# `noIncDs` follows from `WfPure`

P5's condition `noIncDs` (no `inc`/`dec` in a body) is implied by the emitter's fragment check
without reference counting: `chkB false` refuses `inc` and `dec`, and it visits every
subterm of a body (the stores of a constructor's initialisation chain have no `inc`/`dec`
either). `noIncDs_of_wfPure : WfPure ds → noIncDs ds`.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW E2E.NatE2E
open Middle.Known.Wf (finRange_all_iff sizeOf_mem_alt wrapAs_eq_map getCode_wrapA
  mem_wrapDs_left wfPure_iff_at)

namespace Middle.Glob.Wf

theorem noIncAs_of {alts : Array (Alt .impure)}
    (h : ∀ a ∈ alts, noIncC a.getCode = true) : noIncAs alts = true := by
  rcases alts with ⟨l⟩
  simp only [noIncAs]
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [noIncAl, Bool.and_eq_true]
    refine ⟨?_, ih fun b hb => h b (by simp at hb ⊢; exact .inr hb)⟩
    have := h a (by simp)
    cases a <;> exact this

theorem noInc_chain {R : RtCtx} {Γ : Ctx} {x : FVarId} {i : CtorInfo} :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ keys k,
      chainB R Γ x i keys c = some k → noIncC k = true → noIncC c = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN keys k h hk
  cases c with
  | sset y n off z ty rest hh =>
    have hr : sizeOf rest < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    unfold chainB at h
    simp only [noIncC]
    split at h
    · split at h
      · split at h
        · exact ih rest hr _ _ h hk
        · cases h
      · cases h
    · cases h; simpa [noIncC] using hk
  | uset y j z rest hh =>
    have hr : sizeOf rest < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    unfold chainB at h
    simp only [noIncC]
    split at h
    · split at h
      · exact ih rest hr _ _ h hk
      · cases h
    · cases h; simpa [noIncC] using hk
  | _ => simp only [chainB, Option.some.injEq] at h; subst h; exact hk

/-- **The check without reference counting admits no `inc`/`dec`.** -/
theorem chk_noInc {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N →
      chkB false R Pg sl Δ rt Γ c = true → noIncC c = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [noIncC]
    unfold chkB at h
    revert h
    repeat' split
    all_goals intro h
    all_goals first
      | (simp only [Bool.and_eq_true] at h; exact ih k hk h.2)
      | (rename_i heq
         simp only [Bool.and_eq_true] at h
         have hs := (chainB_sound _ k (Nat.lt_succ_self _) List.nil _ heq).2
         exact noInc_chain _ k (Nat.lt_succ_self _) _ _ heq (ih _ (by omega) h.2))
      | rfl
      | (simp at h)
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [noIncC, Bool.and_eq_true]
    unfold chkB at h
    simp only [FunDecl.params, FunDecl.fvarId, FunDecl.value] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact ⟨ih v hv h.1.2, ih k hk h.2⟩
    · cases h
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [noIncC]
    have hall : (List.finRange alts.size).all
        (fun j => chkB false R Pg sl Δ rt Γ alts[j].getCode) = true → noIncAs alts = true := by
      intro hh
      rw [finRange_all_iff] at hh
      apply noIncAs_of
      intro a ha
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ha
      have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩) ha
      simp only [Code.cases.sizeOf_spec] at hcN
      exact ih _ (by omega) (hh ⟨j, hj⟩)
    unfold chkB at h
    simp only [Cases.discr, Cases.alts, Cases.typeName] at h
    split at h
    · simp only [Bool.and_eq_true] at h; exact hall h.2
    · simp only [Bool.and_eq_true] at h; exact hall h.2
    · cases h
  | sset => unfold chkB at h; cases h
  | uset => unfold chkB at h; cases h
  | inc => unfold chkB at h; simp at h
  | dec => unfold chkB at h; simp at h
  | _ => rfl

theorem noInc_unwrap : ∀ (N : Nat) (c : Code .impure), sizeOf c < N →
    noIncC (wrapC c) = true → noIncC c = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hN h
  cases c with
  | «let» d k =>
    simp only [wrapC, noIncC] at h ⊢
    exact ih k (by simp only [Code.let.sizeOf_spec] at hN; omega) h
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    simp only [wrapC, noIncC, Bool.and_eq_true] at h ⊢
    simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hN
    exact ⟨ih v (by omega) h.1, ih k (by omega) h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, noIncC] at h ⊢
    rw [wrapAs_eq_map] at h
    rcases alts with ⟨l⟩
    simp only [List.map_toArray, noIncAs] at h ⊢
    induction l with
    | nil => rfl
    | cons a l ihl =>
      simp only [List.map_cons, noIncAl, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ihl ?_ h.2⟩
      · have h1 : noIncC (wrapA a).getCode = true := by
          have := h.1; revert this; cases a <;> exact id
        rw [getCode_wrapA] at h1
        have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨a :: l⟩⟩)
          (by show a ∈ (⟨a :: l⟩ : Array (Alt .impure)); simp)
        simp only [Code.cases.sizeOf_spec] at hN
        have := ih _ (by omega) h1
        revert this; cases a <;> exact id
      · simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hN ⊢
        simp only [Array.mk.sizeOf_spec, List.cons.sizeOf_spec] at hN ⊢
        omega
  | sset x i off y ty k hh =>
    simp only [wrapC, noIncC] at h ⊢
    exact ih k (by simp only [Code.sset.sizeOf_spec] at hN; omega) h
  | uset x i y k hh =>
    simp only [wrapC, noIncC] at h ⊢
    exact ih k (by simp only [Code.uset.sizeOf_spec] at hN; omega) h
  | _ => simpa [wrapC] using h

/-- **`noIncDs` from the fragment check**: every declaration of `ds` passes `declB` in
`wrapDs ds`, whose check refuses `inc`/`dec`. -/
theorem noIncDs_of_frag {R : RtCtx} {Pg : IProg} {ds : Array (Decl .impure)}
    (h : InFragment R Pg (wrapDs ds) = true) : noIncDs ds = true := by
  simp only [noIncDs, List.all_eq_true]
  intro d hd
  have hD : declB R Pg (wrapDecl d) = true := by
    simp only [InFragment, List.all_eq_true] at h
    exact h _ (mem_wrapDs_left hd)
  split
  · rename_i b hb
    unfold declB at hD
    simp only [wrapDecl, hb] at hD
    split at hD
    · simp only [Bool.and_eq_true] at hD
      apply noInc_unwrap _ _ (Nat.lt_succ_self _)
      split at hD
      · exact chk_noInc _ _ (Nat.lt_succ_self _) hD.2
      · exact chk_noInc _ _ (Nat.lt_succ_self _) hD.2
    · cases hD
  · rfl

theorem noIncDs_of_wfPure {ds : Array (Decl .impure)} (h : Pipeline.Spec.WfPure ds) :
    noIncDs ds = true :=
  noIncDs_of_frag ((wfPure_iff_at ds).mp h).frag

end Middle.Glob.Wf
