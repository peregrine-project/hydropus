import Middle.Known.WfSelf2
import Middle.Uncurry.WfSpecDecl

/-!
# P1 (known calls) preserves `WfPure`

The condition `selfOK2` fails on pass B's output for a fixpoint whose recursive call is in tail
position outside a `case` (for example `loop n = loop n`): pass B compiles the call as
`let r := fvar self [n]; return r` after `let self := pap loop []`, and P1 makes it the self tail
call `let r := fap loop [n]; return r`. The emitter then checks the declaration as a loop, and
that check admits self calls in tail position only. `selfOK3` holds if `selfOK2` holds, or if the
body has no self tail call and the translated body calls itself in tail position only
(`tailOnlyC`): the translated body passes the call check (`chk_known`) and then the loop check
(`chk_call_loop`).

* `knownDs_wfAt3`: at fixed widths of the emitter, `WfPureAt` carries over from `ds` to
  `knownDs ds` if every declaration satisfies `selfOK3` (`noSelfCallDs3 ds`).
* `P1_corrected3`: `WfPure ds → noSelfCallDs3 ds = true → noStoreDs ds = true →
  WfPure (knownDs ds)`.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW

namespace Middle.Known.Wf

open Middle.Known

/-- Every call `let x := fap s _` of the code is in tail position (`…; return x`). -/
def tailOnlyC (s : Name) : Code .impure → Bool
  | .let d k =>
    (match d.value with
     | .fap f _ _ => !(f == s) || (match k with | .return x => fvEq x d.fvarId | _ => false)
     | _ => true) && tailOnlyC s k
  | .jp d k => tailOnlyC s d.value && tailOnlyC s k
  | .cases cs => (List.finRange cs.alts.size).all fun j => tailOnlyC s cs.alts[j].getCode
  | .sset _ _ _ _ _ k _ => tailOnlyC s k
  | .uset _ _ _ k _ => tailOnlyC s k
  | _ => true
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (apply sizeOf_alt_lt)

theorem tailOnlyC_chain {s : Name} {R : RtCtx} {Γ : Ctx} {x : FVarId} {i : CtorInfo} :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ keys k,
      chainB R Γ x i keys c = some k → tailOnlyC s c = true → tailOnlyC s k = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN keys k h hl
  cases c with
  | sset y n off z ty rest hh =>
    have hr : sizeOf rest < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    unfold chainB at h
    unfold tailOnlyC at hl
    split at h
    · split at h
      · split at h
        · exact ih rest hr _ _ h hl
        · cases h
      · cases h
    · cases h; unfold tailOnlyC; exact hl
  | uset y j z rest hh =>
    have hr : sizeOf rest < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    unfold chainB at h
    unfold tailOnlyC at hl
    split at h
    · split at h
      · exact ih rest hr _ _ h hl
      · cases h
    · cases h; unfold tailOnlyC; exact hl
  | _ => simp only [chainB, Option.some.injEq] at h; subst h; exact hl

/-- **From the call check to the loop check**: code whose calls of `s` are all in tail position
passes the loop check with the name `s` when it passes the call check and `s` has the
parameter representations `tys`. -/
theorem chk_call_loop {R : RtCtx} {Pg : IProg} {Δ : FVarId → Option (List RTy)} {rt : RTy}
    {Γ : Ctx} {s : Name} {tys : List RTy} {dd : Decl .impure} {rt' : RTy}
    (hsig : fsigB Pg s = some (dd, tys, rt')) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → tailOnlyC s c = true →
      chkB false R Pg none Δ rt Γ c = true → chkB false R Pg (some (s, tys)) Δ rt Γ c = true := by
  refine Middle.Uncurry.WfC.chk_sl (tailOnlyC s) ?_ ?_ ?_ ?_ ?_
  · intro d k h
    unfold tailOnlyC at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  · intro d k h
    unfold tailOnlyC at h
    simp only [Bool.and_eq_true] at h
    exact h
  · intro cs h j
    unfold tailOnlyC at h
    exact (finRange_all_iff.mp h) j
  · intro k x i k1 hq hch
    exact tailOnlyC_chain _ k (Nat.lt_succ_self _) _ _ hch hq
  · intro d k f args hh hv hq hrec h
    unfold tailOnlyC at hq
    unfold chkB at h ⊢
    simp only [hv] at h ⊢ hq
    by_cases hfs : f = s
    · subst hfs
      simp only [↓reduceIte, Bool.and_eq_true, beq_self_eq_true, Bool.not_true,
        Bool.false_or] at h hq ⊢
      refine ⟨hq.1, ?_⟩
      have h1 := h.1
      unfold fapB at h1
      rw [hsig] at h1
      simp only [Bool.and_eq_true] at h1
      exact h1.1.1
    · simp only [hfs, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hrec h.2⟩

/-! ## The condition and P1 -/

/-- The condition of a declaration: `selfOK2`, or the body has no self tail call and the
translated body calls the declaration in tail position only. -/
def selfOK3 (ar : Name → Option Nat) (d : Decl .impure) : Bool :=
  selfOK2 ar d ||
    match d.value with
    | .code b => !hasSelfTail d.name (wrapC b) && tailOnlyC d.name (wrapC (knownC ar List.nil b))
    | .extern _ => true

/-- **The third condition of P1.** -/
def noSelfCallDs3 (ds : Array (Decl .impure)) : Bool := ds.toList.all (selfOK3 (arOf ds))

theorem noSelfCallDs3_of {ds : Array (Decl .impure)} (h : noSelfCallDs2 ds = true) :
    noSelfCallDs3 ds = true := by
  simp only [noSelfCallDs2, noSelfCallDs3, List.all_eq_true] at h ⊢
  exact fun d hd => by simp [selfOK3, h d hd]

/-- **The known-call translation keeps `declB`** under `selfOK3`, given a name without arity
and the target's declaration of the name. -/
theorem declB_known3 {R : RtCtx} {Pg Pg' : IProg} (ar : Name → Option Nat) (hPg : PgRel Pg Pg')
    (hrn : ∀ f n, ar f = some n → rn f = f ∧ ∀ dd, objSigB Pg f = some dd → dd.params.size = n)
    (s₀ : Name) (hs₀ : ar s₀ = none)
    (d : Decl .impure) (hd' : Pg'.decl? d.name = some (wrapDecl (knownDecl ar d)))
    (hn : selfOK3 ar d = true) (h : declB R Pg (wrapDecl d) = true) :
    declB R Pg' (wrapDecl (knownDecl ar d)) = true := by
  by_cases h2 : selfOK2 ar d = true
  · exact declB_known2 ar hPg hrn s₀ hs₀ d h2 h
  · simp only [selfOK3, h2, Bool.false_or] at hn
    cases hv : d.value with
    | extern e => simp [declB, wrapDecl, hv] at h
    | code b =>
      simp only [hv, Bool.and_eq_true, Bool.not_eq_true'] at hn
      obtain ⟨hst1, htl⟩ := hn
      unfold declB at h ⊢
      simp only [wrapDecl, knownDecl, hv] at h ⊢
      have hc : ctxList (wrapC (knownC ar List.nil b)) = ctxList (wrapC b) :=
        ctxList_known ar _ b (Nat.lt_succ_self _) List.nil
      have hj : jpList (wrapC (knownC ar List.nil b)) = jpList (wrapC b) :=
        jpList_known ar _ b (Nat.lt_succ_self _) List.nil
      simp only [declCtx_eq, jpCtx_eq, declCtxP_congr hc, hj, hst1] at h ⊢
      split at h
      · rename_i tys rt htys hrt
        simp only [Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        refine ⟨h.1, ?_⟩
        have hcall := chk_known ar (self := s₀) (fun s ps e => by cases e) hPg hrn _ b
          (Nat.lt_succ_self _) List.nil (fun e he => by cases he)
          (selfHitC_none ar s₀ hs₀ _ b (Nat.lt_succ_self _) List.nil) h.2
        split
        · have hsig : sigB Pg' d.name = some (wrapDecl (knownDecl ar d), tys, rt) :=
            Middle.Uncurry.WfC.sigB_of_decl (b := wrapC (knownC ar List.nil b)) hd'
              (by simp [wrapDecl, knownDecl, hv]) (by simpa [wrapDecl, knownDecl] using htys)
              (by simpa [wrapDecl, knownDecl] using hrt)
          have hfs : fsigB Pg' d.name = some (wrapDecl (knownDecl ar d), tys, rt) := by
            unfold fsigB; rw [hsig]
          exact chk_call_loop hfs _ _ (Nat.lt_succ_self _) htl hcall
        · exact hcall
      · cases h

/-- Under distinct names, the program finds a declaration of the list by its name. -/
theorem find?_nodup {l : List (Decl .impure)} (hnd : (l.map (·.name)).Nodup) {d : Decl .impure}
    (hd : d ∈ l) : l.find? (fun x => x.name == d.name) = some d := by
  induction l with
  | nil => cases hd
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hd with rfl | hd
    · simp
    · have hne : a.name ≠ d.name := fun e => hnd.1 (e ▸ List.mem_map_of_mem hd)
      have hb : (a.name == d.name) = false := by simpa using hne
      rw [hb]
      exact ih hnd.2 hd

theorem names_nodup_of {l : List (Decl .impure)} (h : namesP2 l = true) :
    (l.map (·.name)).Nodup := by
  unfold namesP2 namesB2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hnd := (List.nodup_append.mp h.1.1.1.1.1.1).1
  have : l.map (fun d => mangle (nameStr d.name)) =
      (l.map (·.name)).map (fun n => mangle (nameStr n)) := by simp [List.map_map, Function.comp_def]
  rw [this] at hnd
  exact hnd.of_map _

theorem inFragment_known3 {ds : Array (Decl .impure)} (hw : wcheck ds = true)
    (hnm : namesP2 (wrapDs ds) = true)
    (hn : noSelfCallDs3 ds = true) (R : RtCtx)
    (h : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    InFragment R (IProg.ofDeclsP (wrapDs (knownDs ds))) (wrapDs (knownDs ds)) = true := by
  obtain ⟨s₀, hs₀⟩ := exists_arOf_none ds
  have hnd : ((wrapDs (knownDs ds)).map (·.name)).Nodup := by
    rw [← namesP2_known] at hnm
    exact names_nodup_of hnm
  simp only [InFragment, List.all_eq_true] at h ⊢
  intro x hx
  have hx' := hx
  rw [wrapDs_knownDs] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have hd' : (IProg.ofDeclsP (wrapDs (knownDs ds))).decl? d.name =
        some (wrapDecl (knownDecl (arOf ds) d)) := by
      have := find?_nodup hnd hx'
      show (wrapDs (knownDs ds)).find? _ = _
      have hname : (wrapDecl (knownDecl (arOf ds) d)).name = d.name := by
        cases hv : d.value <;> simp [wrapDecl, knownDecl, hv]
      rw [hname] at this
      exact this
    exact declB_known3 _ (pgRel_known ds) (hrn_known hw) s₀ hs₀ d hd'
      (List.all_eq_true.mp hn d hd) (h _ (mem_wrapDs_left hd))
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    have := declB_known (R := R) (arOf ds) (pgRel_known ds) (hrn_known hw) (wrapper g)
      (selfOK_wrapper _ g) (by rw [wrapDecl_wrapper]; exact h _ (mem_wrapDs_right ds hg))
    rwa [knownDecl_wrapper, wrapDecl_wrapper] at this

theorem knownDs_wfAt3 (w : List ((Name × Nat) × Nat)) {ds : Array (Decl .impure)}
    (h : WfPureAt w ds) (hn : noSelfCallDs3 ds = true) : WfPureAt w (knownDs ds) where
  wcheck := wcheck_known h.wcheck
  frag := by
    rw [rtOfP_known]
    exact inFragment_known3 h.wcheck h.names hn _ h.frag
  src := srcProgB_known ds h.src
  names := by rw [namesP2_known]; exact h.names
  ar := by rw [arB_known]; exact h.ar
  sig := by rw [sigBP_known]; exact h.sig

/-- **P1, corrected statement with the third self-call condition**: the known-call pass keeps
`WfPure` when each declaration gets no call of itself, or is checked without the self loop before
and after the translation, or has no self tail call and calls itself in tail position only after
the translation (`noSelfCallDs3`), and no body has a store. -/
theorem P1_corrected3 (ds : Array (Decl .impure)) (h : Pipeline.Spec.WfPure ds)
    (hn : noSelfCallDs3 ds = true) (hs : noStoreDs ds = true) :
    Pipeline.Spec.WfPure (knownDs ds) := by
  have h2 := knownDs_wfAt3 _ ((wfPure_iff_at ds).mp h) hn
  exact (wfPure_iff_at _).mpr ⟨h2.wcheck, inFragment_width (noStoreD_wrapDs_known hs) h2.frag,
    h2.src, h2.names, h2.ar, h2.sig⟩

end Middle.Known.Wf
