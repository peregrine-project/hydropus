import Middle.ComposeK.PrimsNames
import Middle.Uncurry.WfDead
import Middle.Glob.WfShape
import Middle.Known.WfShape
import Middle.Uncurry.WfSpecSrc

/-!
# The call clause of `primsB` through the translation, P1, P4 and P5

`callsB p c`: every `fap`/`pap` target of `c` satisfies `p`, and `c` has none of the
code forms the emitter refuses. This module proves that the code translations keep `callsB p`
when every target they create satisfies `p`:

* `callsB_wrapC`: `wrapDs`'s translation (`pap f` becomes `pap (rn f)`), when `p f → p (rn f)`;
* `callsB_knownC` (P1, `knownDs`): the created calls `fap f` come from a known `pap f` of the
  same body, whose target satisfies `p`; the known environment `K` is kept with targets in `p`;
* `callsB_deadC` (P4, `deadDs`): removing `let`s creates no target;
* `callsB_gC`, `callsB_initCode` (P5, `globDsP`): the translation keeps every target, the
  prelude of the entry calls the selected constants.

The proofs follow the `codeOK` proofs (`codeOK_known`, `codeOK_dead`, `codeOK_glob`,
`codeOK_initCode`), with `p f = true` in place of `bad f = false`.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.EmitWf

namespace Middle.ComposeK

/-! ## Equations of `callsB` -/

/-- The value clause of `callsB` at a `let`. -/
def lvB (p : Name → Bool) : LetValue .impure → Bool
  | .fap f _ _ => p f
  | .pap f _ _ => p f
  | _ => true

theorem callsB_let' (p : Name → Bool) (d : LetDecl .impure) (k : Code .impure) :
    callsB p (.let d k) = (lvB p d.value && callsB p k) := by
  obtain ⟨x, n, t, v⟩ := d
  cases v <;> (rw [callsB]; rfl)

theorem callsB_jp (p : Name → Bool) (d : FunDecl .impure) (k : Code .impure) :
    callsB p (.jp d k) = (callsB p d.value && callsB p k) := by
  rw [callsB]

theorem callsB_cases (p : Name → Bool) (cs : Cases .impure) :
    callsB p (.cases cs) = cs.alts.toList.all (fun a => callsB p a.getCode) := by
  rw [callsB]
  simp

theorem callsB_cases_mk (p : Name → Bool) (tn : Name) (rty : Lean.Expr) (dsc : FVarId)
    (alts : Array (Alt .impure)) :
    callsB p (.cases ⟨tn, rty, dsc, alts⟩) = alts.toList.all (fun a => callsB p a.getCode) :=
  callsB_cases p _

/-! ## `wrapDs`'s translation -/

/-- **The translation keeps the call clause** when `p` is closed under `rn`. -/
theorem callsB_wrapC (p : Name → Bool) (hp : ∀ f, p f = true → p (rn f) = true) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → callsB p c = true →
      callsB p (wrapC c) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, callsB_let', Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih k hk h.2⟩
    have h1 := h.1
    cases hv : d.value with
    | fap f args hh => rw [hv] at h1; exact h1
    | pap f args hh => rw [hv] at h1; exact hp f h1
    | _ => rw [hv] at h1; exact h1
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, callsB_jp, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv h.1, ih k hk h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, callsB_cases_mk] at h ⊢
    rw [Middle.Known.Wf.wrapAs_eq_map]
    simp only [Array.toList_map, List.all_map, List.all_eq_true, Function.comp] at h ⊢
    intro a ha
    rw [Middle.Known.Wf.getCode_wrapA]
    have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩)
      (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) (h a ha)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [wrapC]
    rw [callsB] at h ⊢
    exact ih k hk h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [wrapC]
    rw [callsB] at h ⊢
    exact ih k hk h
  | _ => exact h

/-! ## P4: dead `let`s -/

/-- **P4 keeps the call clause.** -/
theorem callsB_deadC (p : Name → Bool) (dr : LetValue .impure → Bool) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → callsB p c = true →
      callsB p (Middle.Dead.deadC dr c) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [callsB_let', Bool.and_eq_true] at h
    simp only [Middle.Dead.deadC]
    split
    · simp only [callsB_let', Bool.and_eq_true]; exact ⟨h.1, ih k hk h.2⟩
    · exact ih k hk h.2
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [Middle.Dead.deadC, callsB_jp, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv h.1, ih k hk h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [Middle.Dead.deadC, callsB_cases_mk] at h ⊢
    rw [Middle.Dead.Wf.deadAs_eq_map]
    simp only [Array.toList_map, List.all_map, List.all_eq_true, Function.comp] at h ⊢
    intro a ha
    rw [Middle.Dead.Wf.getCode_deadA]
    have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩)
      (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) (h a ha)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [Middle.Dead.deadC]
    rw [callsB] at h ⊢
    exact ih k hk h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [Middle.Dead.deadC]
    rw [callsB] at h ⊢
    exact ih k hk h
  | _ => exact h

/-! ## P5: constants as shared values -/

/-- **P5's translation keeps the call clause.** -/
theorem callsB_gC (p : Name → Bool) (K E : List Name) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → callsB p c = true →
      callsB p (Middle.Glob.gC K E c) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [Middle.Glob.gC, callsB_let', Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih k hk h.2⟩
    have h1 := h.1
    cases hv : d.value with
    | fap f args hh =>
      rw [hv] at h1
      simp only [Middle.Glob.gLV]
      split
      · rfl
      · split <;> exact h1
    | pap f args hh =>
      rw [hv] at h1
      simp only [Middle.Glob.gLV]
      split <;> exact h1
    | _ => rw [hv] at h1; exact h1
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [Middle.Glob.gC, callsB_jp, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv h.1, ih k hk h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [Middle.Glob.gC, callsB_cases_mk] at h ⊢
    rw [Middle.Glob.Wf.gAs_eq_map]
    simp only [Array.toList_map, List.all_map, List.all_eq_true, Function.comp] at h ⊢
    intro a ha
    rw [Middle.Glob.Wf.getCode_gA]
    have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩)
      (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) (h a ha)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [Middle.Glob.gC]
    rw [callsB] at h ⊢
    exact ih k hk h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [Middle.Glob.gC]
    rw [callsB] at h ⊢
    exact ih k hk h
  | _ => exact h

/-- **The entry's prelude** calls the selected constants. -/
theorem callsB_initCode (p : Name → Bool) (L : List Name) (hL : ∀ a ∈ L, p a = true)
    (c : Code .impure) : callsB p (Middle.Glob.initCode L c) = callsB p c := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [Middle.Glob.Wf.initCode_cons, callsB_let']
    simp only [Middle.Glob.Wf.initDecl, lvB, hL a (List.mem_cons_self ..), Bool.true_and]
    exact ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))

/-! ## P1: known calls -/

/-- **P1's translation keeps the call clause** when every name with an arity satisfies `p` (the
created calls are of names with an arity). -/
theorem callsB_knownC (p : Name → Bool) (ar : Name → Option Nat)
    (har : ∀ f n, ar f = some n → p f = true) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (K : Middle.Known.KEnv),
      callsB p c = true → callsB p (Middle.Known.knownC ar K c) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [Middle.Known.knownC, callsB_let', Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih k hk _ h.2⟩
    by_cases hfv : ∃ y args, d.value = .fvar y args
    · obtain ⟨y, args, hv⟩ := hfv
      rw [hv]
      cases hl : Middle.Known.lookupK K y with
      | none => simp [Middle.Known.knownLV, hl, lvB]
      | some q =>
        obtain ⟨f, zs⟩ := q
        by_cases hc : (0 < args.size && ar f == some (zs.size + args.size)) = true
        · simp only [Middle.Known.knownLV, hl, hc, ↓reduceIte, lvB]
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact har f _ hc.2
        · simp [Middle.Known.knownLV, hl, hc, lvB]
    · rw [Middle.Known.Wf.knownLV_same ar K (fun y args e => hfv ⟨y, args, e⟩)]
      exact h.1
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [Middle.Known.knownC, callsB_jp, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv _ h.1, ih k hk _ h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [Middle.Known.knownC, callsB_cases_mk] at h ⊢
    rw [Middle.Known.Wf.knownAs_eq_map]
    simp only [Array.toList_map, List.all_map, List.all_eq_true, Function.comp] at h ⊢
    intro a ha
    rw [Middle.Known.Wf.getCode_knownA]
    have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩)
      (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) K (h a ha)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [Middle.Known.knownC]
    rw [callsB] at h ⊢
    exact ih k hk _ h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [Middle.Known.knownC]
    rw [callsB] at h ⊢
    exact ih k hk _ h
  | _ => exact h

/-! ## P2, P3: uncurrying and fixpoint specialization -/

/-- **P2/P3's translation keeps the call clause** when every name with an arity and its
specialized name satisfy `p` (the created calls are `callee f sp` for a name `f` with an
arity). -/
theorem callsB_trC (p : Name → Bool) (P : LcnfProof.Impure.IProg) (S : Middle.Uncurry.STab)
    (har : ∀ f n, P.arity? f = some n → p f = true ∧ p (Middle.Uncurry.specName f) = true) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (K : Middle.Uncurry.KEnv),
      callsB p c = true → callsB p (Middle.Uncurry.trC P S K c) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [Middle.Uncurry.trC, callsB_let', Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih k hk _ h.2⟩
    by_cases hfv : ∃ y args, d.value = .fvar y args
    · obtain ⟨y, args, hv⟩ := hfv
      rw [hv]
      cases hl : Middle.Uncurry.lookupK K y with
      | none => simp [Middle.Uncurry.trLV, hl, lvB]
      | some e0 =>
        by_cases hc : (0 < args.size && P.arity? e0.f == some (e0.zs.size + args.size)) = true
        · simp only [Middle.Uncurry.trLV, hl, hc, ↓reduceIte, lvB]
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨h1, h2⟩ := har _ _ hc.2
          cases hsp : e0.sp with
          | some q => simpa [Middle.Uncurry.callee] using h2
          | none => simpa [Middle.Uncurry.callee] using h1
        · simp [Middle.Uncurry.trLV, hl, hc, lvB]
    · rw [Middle.Uncurry.Wf.trLV_same P K (fun y args e => hfv ⟨y, args, e⟩)]
      exact h.1
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [Middle.Uncurry.trC, callsB_jp, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv _ h.1, ih k hk _ h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [Middle.Uncurry.trC, callsB_cases_mk] at h ⊢
    rw [Middle.Uncurry.Wf.trAs_eq_map]
    simp only [Array.toList_map, List.all_map, List.all_eq_true, Function.comp] at h ⊢
    intro a ha
    rw [Middle.Uncurry.Wf.getCode_trA]
    have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, alts⟩)
      (Array.mem_toList_iff.mp ha)
    simp only [Code.cases.sizeOf_spec] at hcN
    exact ih _ (by omega) K (h a ha)
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [Middle.Uncurry.trC]
    rw [callsB] at h ⊢
    exact ih k hk _ h
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [Middle.Uncurry.trC]
    rw [callsB] at h ⊢
    exact ih k hk _ h
  | _ => exact h

end Middle.ComposeK
