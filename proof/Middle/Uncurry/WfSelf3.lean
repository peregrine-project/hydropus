import Middle.Known.WfSelf3
import Middle.Uncurry.Wf

/-!
# Uncurrying P2 preserves `WfPure`, with calls of the declaration itself

`noBadCallDs` refuses every translation that creates a call of the declaration itself. A recursive constant (`nth`, made from a closed
fixpoint by `Middle.Div.fcProg`) has such calls: pass B gives `passB.lam.1`, which reads the constant `nth` and applies it, and P2 makes this
the direct call `passB.lam.1`. The emitter checks a declaration with a self tail call as a loop, and that check admits self calls in tail
position only. `selfOKU3` therefore holds if `selfOKU` holds, or if the translation creates no other refused call, the source has no
self tail call, and the translated body has none either or calls itself in tail position only (`tailOnlyC`). This is the condition
`selfOK3` of P1 (`Middle/Known/WfSelf3.lean`), for P2.

* `uncurryDs_wfAt3`: at fixed widths of the emitter, `WfPureAt` carries over under `noBadCallDs3 ds`;
* `P2_corrected3`: `WfPure ds → noBadCallDs3 ds = true → noStoreDs ds = true → WfPure (uncurryDsP PB false ds)`.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (PgRel declCtx_eq jpCtx_eq declCtxP_congr wrapDecl_wrapper mem_wrapDs_left mem_wrapDs_right WfPureAt
  wfPure_iff_at noStoreDs inFragment_width tailOnlyC chk_call_loop find?_nodup names_nodup_of)

namespace Middle.Uncurry.Wf

open Middle.Uncurry Middle.M4.Uncurry

/-- The condition of a declaration: `selfOKU`, or the only refused calls that the translation creates are calls of the declaration itself, the
source has no self tail call, and the translated body has none or calls itself in tail position only. -/
def selfOKU3 (P : LcnfProof.Impure.IProg) (d : Decl .impure) : Bool :=
  selfOKU P d ||
    match d.value with
    | .code b => !badHitC P Name.anonymous List.nil b && !hasSelfTail d.name (wrapC b) &&
        (!hasSelfTail d.name (wrapC (trC P List.nil List.nil b)) || tailOnlyC d.name (wrapC (trC P List.nil List.nil b)))
    | .extern _ => true

/-- **The third condition of P2.** -/
def noBadCallDs3 (ds : Array (Decl .impure)) : Bool := ds.toList.all (selfOKU3 (PU ds))

theorem noBadCallDs3_of {ds : Array (Decl .impure)} (h : noBadCallDs ds = true) : noBadCallDs3 ds = true := by
  simp only [noBadCallDs, noBadCallDs3, List.all_eq_true] at h ⊢
  exact fun d hd => by simp [selfOKU3, h d hd]

/-- Under the condition the translation creates no refused call, for some name of the self loop. -/
theorem noBad3_mem {ds : Array (Decl .impure)} (hn : noBadCallDs3 ds = true) :
    ∀ d ∈ ds.toList, ∀ b, d.value = .code b → ∃ s, badHitC (PU ds) s List.nil b = false := by
  intro d hd b hv
  have h := List.all_eq_true.mp hn d hd
  simp only [selfOKU3, selfOKU, hv, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h.1.1⟩

/-- **Uncurrying a declaration keeps `declB`** under `selfOKU3`, given the target's declaration of the name. -/
theorem declB_tr3 {R : RtCtx} {Pg Pg' : IProg} (P : LcnfProof.Impure.IProg) (hPg : PgRel Pg Pg')
    (hrn : ∀ f n, (P.decl? f).isSome → P.arity? f = some n →
      rn f = f ∧ ∀ dd, objSigB Pg f = some dd → dd.params.size = n)
    (hW1 : ∀ g w, wrapOf P List.nil g = some w → ∃ dd, objSigB Pg (rn w.g₂) = some dd)
    (hW2 : ∀ (Γ : Ctx) g w (d : LetDecl .impure) act, wrapOf P List.nil g = some w →
      fapB Pg Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true)
    (d : Decl .impure) (hd' : Pg'.decl? d.name = some (wrapDecl (trDecl P List.nil d)))
    (hn : selfOKU3 P d = true) (h : declB R Pg (wrapDecl d) = true) :
    declB R Pg' (wrapDecl (trDecl P List.nil d)) = true := by
  by_cases h2 : selfOKU P d = true
  · exact declB_tr P hPg hrn hW1 hW2 d h2 h
  · simp only [selfOKU3, h2, Bool.false_or] at hn
    cases hv : d.value with
    | extern e => simp [declB, wrapDecl, hv] at h
    | code b =>
      simp only [hv, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hn
      obtain ⟨⟨hbad, hst1⟩, htl⟩ := hn
      unfold declB at h ⊢
      simp only [wrapDecl, trDecl, hv] at h ⊢
      have hc : ctxList (wrapC (trC P List.nil List.nil b)) = ctxList (wrapC b) :=
        ctxList_tr P _ b (Nat.lt_succ_self _) List.nil
      have hj : jpList (wrapC (trC P List.nil List.nil b)) = jpList (wrapC b) :=
        jpList_tr P _ b (Nat.lt_succ_self _) List.nil
      simp only [declCtx_eq, jpCtx_eq, declCtxP_congr hc, hj, hst1] at h ⊢
      split at h
      · rename_i tys rt htys hrt
        simp only [Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        refine ⟨h.1, ?_⟩
        have hcall := chk_tr (self := Name.anonymous) P (fun s ps e => by cases e) hPg hrn hW1 (hW2 _) _ b
          (Nat.lt_succ_self _) List.nil (fun e he => by cases he) hbad h.2
        split
        · rename_i hst
          have htl := htl.resolve_left (by simp [hst])
          have hsig : sigB Pg' d.name = some (wrapDecl (trDecl P List.nil d), tys, rt) :=
            Middle.Uncurry.WfC.sigB_of_decl (b := wrapC (trC P List.nil List.nil b)) hd'
              (by simp [wrapDecl, trDecl, hv]) (by simpa [wrapDecl, trDecl] using htys)
              (by simpa [wrapDecl, trDecl] using hrt)
          have hfs : fsigB Pg' d.name = some (wrapDecl (trDecl P List.nil d), tys, rt) := by
            unfold fsigB; rw [hsig]
          exact chk_call_loop hfs _ _ (Nat.lt_succ_self _) htl hcall
        · exact hcall
      · cases h

theorem inFragment_unc3 {ds : Array (Decl .impure)} (hw : wcheck ds = true) (hnm : namesP2 (wrapDs ds) = true)
    (hn : noBadCallDs3 ds = true) (R : RtCtx)
    (h : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    InFragment R (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB false ds)))
      (wrapDs (uncurryDsP Middle.M4.PB false ds)) = true := by
  have hW1 := wrap_hW1 h
  have hW2 := wrap_hW2 h
  have hnd : ((wrapDs (uncurryDsP Middle.M4.PB false ds)).map (·.name)).Nodup := by
    rw [← namesP2_unc] at hnm
    exact names_nodup_of hnm
  have h' := h
  simp only [InFragment, List.all_eq_true] at h' ⊢
  intro x hx
  have hx' := hx
  rw [wrapDs_unc] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have hd' : (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB false ds))).decl? d.name =
        some (wrapDecl (trDecl (PU ds) List.nil d)) := by
      have := find?_nodup hnd hx'
      show (wrapDs (uncurryDsP Middle.M4.PB false ds)).find? _ = _
      have hname : (wrapDecl (trDecl (PU ds) List.nil d)).name = d.name := by
        cases hv : d.value <;> simp [wrapDecl, trDecl, hv]
      rw [hname] at this
      exact this
    exact declB_tr3 _ (pgRel_unc ds) (hrn_unc hw) hW1 hW2 d hd' (List.all_eq_true.mp hn d hd)
      (h' _ (mem_wrapDs_left hd))
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    have := declB_tr (R := R) (PU ds) (pgRel_unc ds) (hrn_unc hw) hW1 hW2 (wrapper g)
      (selfOKU_wrapper _ hg) (by rw [wrapDecl_wrapper]; exact h' _ (mem_wrapDs_right ds hg))
    rwa [trDecl_wrapper, wrapDecl_wrapper] at this

theorem srcProgB_unc3 (ds : Array (Decl .impure)) (hn : ∀ d ∈ ds.toList, ∀ b, d.value = .code b →
      ∃ s, badHitC (PU ds) s List.nil b = false) (h : srcProgB (wrapDs ds) = true) :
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
      obtain ⟨s, hs⟩ := hn d hd b hv
      exact srcB_tr (PU ds) s _ b (Nat.lt_succ_self _) List.nil List.nil (fun e he => by cases he) hs h1
  · exact h _ (List.mem_append_right _ hx)

theorem wcheck_unc3 {ds : Array (Decl .impure)} (h : wcheck ds = true)
    (hn : ∀ d ∈ ds.toList, ∀ b, d.value = .code b → ∃ s, badHitC (PU ds) s List.nil b = false) :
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
    obtain ⟨s, hs⟩ := hn d hd b hv
    exact codeOK_tr _ s hb _ b (Nat.lt_succ_self _) List.nil (fun e he => by cases he) hs h1

/-- **P2, the width-free part**, under `noBadCallDs3`. -/
theorem uncurryDs_wfAt3 (w : List ((Name × Nat) × Nat)) {ds : Array (Decl .impure)}
    (h : WfPureAt w ds) (hn : noBadCallDs3 ds = true) : WfPureAt w (uncurryDsP Middle.M4.PB false ds) where
  wcheck := wcheck_unc3 h.wcheck (noBad3_mem hn)
  frag := by
    rw [rtOfP_unc]
    exact inFragment_unc3 h.wcheck h.names hn _ h.frag
  src := srcProgB_unc3 ds (noBad3_mem hn) h.src
  names := by rw [namesP2_unc]; exact h.names
  ar := by rw [arB_unc]; exact h.ar
  sig := by rw [sigBP_unc]; exact h.sig

/-- **P2 keeps `WfPure`** when each declaration gets no refused call, or gets only calls of itself, has no self tail call before the
translation, and afterwards has none or calls itself in tail position only (`noBadCallDs3`), and no body has a store. -/
theorem P2_corrected3 (ds : Array (Decl .impure)) (h : Pipeline.Spec.WfPure ds)
    (hn : noBadCallDs3 ds = true) (hs : noStoreDs ds = true) :
    Pipeline.Spec.WfPure (uncurryDsP Middle.M4.PB false ds) := by
  have h2 := uncurryDs_wfAt3 _ ((wfPure_iff_at ds).mp h) hn
  exact (wfPure_iff_at _).mpr ⟨h2.wcheck, inFragment_width (noStoreD_wrapDs_unc hs) h2.frag,
    h2.src, h2.names, h2.ar, h2.sig⟩

end Middle.Uncurry.Wf
