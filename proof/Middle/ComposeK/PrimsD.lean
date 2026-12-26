import Middle.ComposeK.ChainNT
import Middle.Glob.WfNoInc

/-!
# `primsB` from `WfPure` and the absence of `getObjTagNat` calls

`primsB_of_wfPure_noTag : WfPure ds → NoTagDs ds → primsB ds = true`. In the fragment of the
emitter (`InFragment`, part of `WfPure`), the target of a `pap` is a declaration and the target
of a `fap` is a declaration or a builtin of `specPrims` (`CodeOKB`: `LetOK2`, `letFapT` with
`FSig`, `letSelf`). The declared names are not mangled as builtins (`namesP2`, part of
`WfPure`); `wcheck` (part of `WfPure`) refuses the operations of `natOps` outside `goodW`
(`bad`); of `specPrims`, only `getObjTagNat` is neither in `natOps` nor in `goodW`
(`specPrims_gap`), and `NoTagDs` excludes it.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF
open Pipeline Pipeline.Spec PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.EmitWf

namespace Middle.ComposeK

/-- The target is neither an operation refused by `wcheck` nor `getObjTagNat`. -/
def tgtQ (f : Name) : Bool := !bad f && noTag f

/-- A builtin of `specPrims` that is neither refused nor `getObjTagNat` has an `okName`
(kernel). -/
theorem okName_of_prim : ∀ f ∈ specPrims, tgtQ f = true → okName f = true := by
  decide +kernel

theorem lvB_okName_of_letOK2 {Pg : IProg}
    (hdecl : ∀ f dd, Pg.decl? f = some dd → okName f = true)
    {v : LetValue .impure} (h : LetOK2 Pg v) : lvB okName v = true := by
  cases h with
  | base e h0 =>
    cases h0 with
    | fap f args d hs _ => exact hdecl f d hs.1
    | _ => rfl
  | fvar => rfl
  | pap f args d hs _ => exact hdecl f d hs.1

theorem callsB_initChain {R : RtCtx} {Γ : Ctx} {x : FVarId} {i : CtorInfo} {keys : List Nat}
    {c k : Code .impure} (h : InitChain R Γ x i keys c k) (p : Name → Bool) :
    callsB p c = callsB p k := by
  induction h with
  | nil => rfl
  | sset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => rw [callsB]; exact ih
  | uset _ _ _ _ _ _ _ _ _ _ _ ih => rw [callsB]; exact ih

/-- **The targets of fragment code**: from the clause `tgtQ` on the targets, every target has an
`okName`, given that declared names and the loop name have one. -/
theorem callsB_okName_of_codeOKB {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx}
    (hdecl : ∀ f dd, Pg.decl? f = some dd → okName f = true)
    (hsl : ∀ s ps, sl = some (s, ps) → okName s = true) {c : Code .impure}
    (h : CodeOKB false R Pg sl Δ rt Γ c) : callsB tgtQ c = true → callsB okName c = true := by
  induction h with
  | ret => intro _; rw [callsB]
  | «let» d k hl _ _ _ _ ih =>
    intro hq
    rw [callsB_let', Bool.and_eq_true] at hq ⊢
    exact ⟨lvB_okName_of_letOK2 hdecl hl, ih hq.2⟩
  | cases cs _ _ _ _ ih =>
    intro hq
    rw [callsB_cases, List.all_eq_true] at hq ⊢
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp ha)
    exact ih j hj (hq _ ha)
  | jp _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro hq
    rw [callsB_jp, Bool.and_eq_true] at hq ⊢
    exact ⟨ih1 hq.1, ih2 hq.2⟩
  | jmp => intro _; rw [callsB]
  | unreach => intro _; rw [callsB]
  | casesU cs w _ _ _ _ ih =>
    intro hq
    rw [callsB_cases, List.all_eq_true] at hq ⊢
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp ha)
    exact ih j hj (hq _ ha)
  | init d c k i args hv _ _ _ _ _ _ _ hch _ ih =>
    intro hq
    rw [callsB_let', Bool.and_eq_true] at hq ⊢
    rw [callsB_initChain hch] at hq ⊢
    exact ⟨by rw [hv]; rfl, ih hq.2⟩
  | letUproj d k _ _ hv _ _ _ ih =>
    intro hq
    rw [callsB_let', Bool.and_eq_true] at hq ⊢
    exact ⟨by rw [hv]; rfl, ih hq.2⟩
  | letSproj d k _ _ _ _ hv _ _ _ _ ih =>
    intro hq
    rw [callsB_let', Bool.and_eq_true] at hq ⊢
    exact ⟨by rw [hv]; rfl, ih hq.2⟩
  | letLit d k _ _ _ hv _ _ _ _ ih =>
    intro hq
    rw [callsB_let', Bool.and_eq_true] at hq ⊢
    exact ⟨by rw [hv]; rfl, ih hq.2⟩
  | letFapT d k f args dd ps rt' hv hfs _ _ _ _ _ _ ih =>
    intro hq
    rw [callsB_let', Bool.and_eq_true] at hq ⊢
    refine ⟨?_, ih hq.2⟩
    have h1 := hq.1
    rw [hv] at h1 ⊢
    simp only [lvB] at h1 ⊢
    rcases hfs with hs | hs
    · exact hdecl f dd hs.1
    · exact okName_of_prim f hs.2.1 h1
  | inc _ _ _ _ _ _ _ _ _ _ ih => intro hq; rw [callsB] at hq ⊢; exact ih hq
  | dec _ _ _ _ _ _ _ _ _ _ ih => intro hq; rw [callsB] at hq ⊢; exact ih hq
  | letSelf d s ps args hsl' hv _ _ =>
    intro _
    rw [callsB_let', Bool.and_eq_true]
    refine ⟨?_, by rw [callsB]⟩
    rw [hv]
    exact hsl s ps hsl'

/-! ## The program -/

/-- `codeOK` (of `wcheck`) and the call clause `p` give the call clause `!bad ∧ p` (on code
without `inc`/`dec`). -/
theorem callsB_and_codeOK (p : Name → Bool) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → callsB p c = true → codeOK c = true →
      Middle.Glob.Wf.noIncC c = true → callsB (fun f => !bad f && p f) c = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h hc hi
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [callsB_let', codeOK, Middle.Glob.Wf.noIncC, Bool.and_eq_true] at h hc hi ⊢
    refine ⟨?_, ih k hk h.2 hc.2 hi⟩
    have h1 := h.1
    have h2 := hc.1
    cases hv : d.value with
    | fap f args hh => rw [hv] at h1 h2; simp only [lvB, letOK] at h1 h2 ⊢; simp [h1, h2]
    | pap f args hh => rw [hv] at h1 h2; simp only [lvB, letOK] at h1 h2 ⊢; simp [h1, h2]
    | _ => rfl
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [callsB_jp, codeOK, Middle.Glob.Wf.noIncC, Bool.and_eq_true] at h hc hi ⊢
    exact ⟨ih v hv h.1 hc.1 hi.1, ih k hk h.2 hc.2 hi.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, ⟨l⟩⟩ := cs
    simp only [callsB_cases_mk, codeOK, Middle.Glob.Wf.noIncC, Middle.Glob.Wf.noIncAs] at h hc hi ⊢
    rw [Middle.Known.Wf.altsOK_eq] at hc
    simp only [List.all_eq_true] at h hc ⊢
    intro a ha
    have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨l⟩⟩)
      (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact ih _ (by omega) (h _ ha) (hc _ ha) (Middle.Glob.Wf.noIncAl_get l j hj hi)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [codeOK, Middle.Glob.Wf.noIncC] at hc hi
    rw [callsB] at h ⊢
    exact ih k hk h hc hi
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [codeOK, Middle.Glob.Wf.noIncC] at hc hi
    rw [callsB] at h ⊢
    exact ih k hk h hc hi
  | inc => simp [Middle.Glob.Wf.noIncC] at hi
  | dec => simp [Middle.Glob.Wf.noIncC] at hi
  | jmp => rw [callsB]
  | «return» => rw [callsB]
  | unreach => rw [callsB]
  | «fun» _ _ hh => cases hh
  | oset => simp [callsB] at h
  | setTag => simp [callsB] at h
  | del => simp [callsB] at h

theorem callsB_return (p : Name → Bool) (x : FVarId) : callsB p (.return x) = true := by
  rw [callsB]

theorem tgtQ_wname : ∀ g ∈ goodW, tgtQ (wname g) = true := by
  decide +kernel

theorem tgtQ_rn (f : Name) (h : tgtQ f = true) : tgtQ (rn f) = true := by
  unfold rn
  split
  · rename_i hg
    exact tgtQ_wname f (List.contains_iff_mem.mp hg)
  · exact h

/-- The wrappers call builtins of `goodW`. -/
theorem callsB_wrapper (g : Name) (hg : g ∈ goodW) (b : Code .impure)
    (hb : (wrapper g).value = .code b) : callsB okName b = true := by
  simp only [wrapper, LcnfProof.PassB.mkDecl] at hb
  split at hb <;> (simp only [DeclValue.code.injEq] at hb; subst hb) <;>
    simp [wrapBody, wrapBodyB, boolAlt, callsB_let', callsB_cases_mk, lvB, okName_goodW g hg,
      Alt.getCode, callsB_return]

/-- The declared names of a program with `namesP2` have an `okName`. -/
theorem okName_of_namesP2 {ds : List (Decl .impure)} (h : namesP2 ds = true) :
    ∀ d ∈ ds, okName d.name = true := by
  simp only [namesP2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro d hd
  unfold okName
  rw [Bool.not_eq_true']
  by_contra hc
  rw [Bool.not_eq_false, List.contains_iff_mem] at hc
  simp only [badM, List.mem_map, List.mem_filter] at hc
  obtain ⟨g, ⟨hg, -⟩, e⟩ := hc
  exact ((h.1.1.2 g hg).2 d hd).1.1.1 e.symm

/-- **`primsB` from `WfPure` and the absence of `getObjTagNat` calls.** -/
theorem primsB_of_wfPure_noTag {ds : Array (Decl .impure)} (hw : WfPure ds) (hnt : NoTagDs ds) :
    primsB ds = true := by
  apply primsB_of_calls
  intro d hd b hb
  have hnames : ∀ d' ∈ wrapDs ds, okName d'.name = true := okName_of_namesP2 hw.names
  have hdecl : ∀ f dd, (IProg.ofDeclsP (wrapDs ds)).decl? f = some dd → okName f = true :=
    fun f dd h => by
      obtain ⟨hm, rfl⟩ := IProg.ofDeclsP_decl h
      exact hnames dd hm
  have hd' := hd
  simp only [wrapDs, List.mem_append, List.mem_map] at hd'
  rcases hd' with ⟨d0, hd0, rfl⟩ | ⟨g, hg, rfl⟩
  · cases hv0 : d0.value with
    | code b0 =>
      have hb' := hb
      simp only [wrapDecl, hv0, DeclValue.code.injEq] at hb'
      subst hb'
      have hwc := hw.wcheck
      simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at hwc
      have h2 : codeOK b0 = true := by simpa [hv0] using hwc.1 d0 hd0
      have h3 : Middle.Glob.Wf.noIncC b0 = true := by
        have := Middle.Glob.Wf.noIncDs_of_wfPure hw
        simp only [Middle.Glob.Wf.noIncDs, List.all_eq_true] at this
        simpa [hv0] using this d0 hd0
      have hq : callsB tgtQ (wrapC b0) = true :=
        callsB_wrapC tgtQ tgtQ_rn _ _ (Nat.lt_succ_self _)
          (callsB_and_codeOK noTag _ b0 (Nat.lt_succ_self _) (hnt d0 hd0 b0 hv0) h2 h3)
      obtain ⟨body, tys, rt, hv, -, -, Γ, Δ, -, hc⟩ := InFragment.sound hw.frag _ hd
      rw [hb] at hv
      cases hv
      rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩
      · exact callsB_okName_of_codeOKB hdecl
          (fun s ps e => by cases e; exact hnames _ hd) hc hq
      · exact callsB_okName_of_codeOKB hdecl (fun s ps e => by cases e) hc hq
    | extern e => simp [wrapDecl, hv0] at hb
  · exact callsB_wrapper g hg b hb

end Middle.ComposeK
