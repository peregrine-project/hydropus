import Middle.M4.UncurrySim
import Middle.LPure.Fuel
import Middle.M4.KnownDiv
import Middle.M4.DeadDiv

/-!
# Uncurrying and fixpoint specialization: divergence

The timeout clause of `uncurryDsP pr spec` (`TStmt`), with the bound of the known calls: a run of
the source out of fuel at `N ≥ 2 n` has a related run of the target out of fuel at `n`. The
translation changes only saturated applications `let r := y args` of a known value of `y`
(`applyVal` then `callDecl` in the source) into calls `fap (callee f sp) (zs ++ args)`
(`callDecl` in the target); the call of a specialized global `g₂°` runs the extra
`let p_i := pap h []` at the level that the source spends in `applyVal`, so the body of `g₂` and
the body of `g₂°` run at the same depth below the application (`tspec_call`).

`uncurryDs_timeout`, `uncurryDs_diverges` (CertiRocq: `uncurry_correct.v`, with the bound of
`bounds.v`'s `simple_bound`-like post-conditions; here the factor is `2`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Uncurry

open Middle.Uncurry Middle.M4

open LcnfProof.Impure
open Middle.Known (argsMention find?_cons_eq find?_cons_ne argVals_cons_ne argVals_length
  argVals_append)
open Middle.M4.Known (evalLet_pap applyVal_sat altForTag_eq ctorSel defSel applyVal_sat_timeout)
open Middle.LPure (bind_eq_timeout bind_timeout_of_ne argVals_ne_timeout setScalar_ne_timeout
  scalarAt_ne_timeout ofOption_ne_timeout ok_ne_timeout evalLet_of_ok callDecl_of_ok)

variable {pr : Prims} {spec : Bool} {ds : Array (Decl .impure)}

/-- The timeout clause at target fuel `n`, for source fuels `N ≥ 2 n`. -/
def TStmt (pr : Prims) (spec : Bool) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ N ρ ρ' K c, 2 * n ≤ N → EnvR (PS pr ds) (stabOfP pr spec ds) ρ ρ' →
      Inv (PS pr ds) (stabOfP pr spec ds) K ρ → evalCode (PS pr ds) N ρ c = .timeout →
      evalCode (PT pr spec ds) n ρ' (trC (PS pr ds) (stabOfP pr spec ds) K c) = .timeout) ∧
  (∀ N ρ ρ' K e, 2 * n ≤ N → EnvR (PS pr ds) (stabOfP pr spec ds) ρ ρ' →
      Inv (PS pr ds) (stabOfP pr spec ds) K ρ → evalLet (PS pr ds) N ρ e = .timeout →
      evalLet (PT pr spec ds) n ρ' (trLV (PS pr ds) K e) = .timeout) ∧
  (∀ N f vs vs', 2 * n ≤ N → VRL (PS pr ds) (stabOfP pr spec ds) vs vs' →
      callDecl (PS pr ds) N f vs = .timeout → callDecl (PT pr spec ds) n f vs' = .timeout) ∧
  (∀ N v v' vs vs', 2 * n ≤ N → VR (PS pr ds) (stabOfP pr spec ds) v v' →
      VRL (PS pr ds) (stabOfP pr spec ds) vs vs' → applyVal (PS pr ds) N v vs = .timeout →
      applyVal (PT pr spec ds) n v' vs' = .timeout)

theorem tstmt_zero (pr : Prims) (spec : Bool) (ds : Array (Decl .impure)) : TStmt pr spec ds 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ => by simp [evalCode], fun _ _ _ _ _ _ _ _ _ => by simp [evalLet],
    fun _ _ _ _ _ _ _ => by simp [callDecl], fun _ _ _ _ _ _ _ _ _ => by simp [applyVal]⟩

section Succ

variable (hpr : UPrims pr) (spec : Bool) (ds : Array (Decl .impure)) (m : Nat)
  (ih : ∀ k, k ≤ m → TStmt pr spec ds k)
include hpr ih

theorem tcall_succ : ∀ N f vs vs', 2 * (m + 1) ≤ N →
    VRL (PS pr ds) (stabOfP pr spec ds) vs vs' → callDecl (PS pr ds) N f vs = .timeout →
    callDecl (PT pr spec ds) (m + 1) f vs' = .timeout := by
  intro N f vs vs' hN hvs h
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [callDecl] at h ⊢
  cases hd : (PS pr ds).decl? f with
  | none =>
    exfalso
    rw [hd] at h
    revert h
    simp only [progP]
    split
    · split
      · exact ofOption_ne_timeout _
      · exact fun h => by cases h
    · exact fun h => by cases h
  | some d =>
    rw [hd] at h
    rw [decl?_T hd]
    simp only at h ⊢
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      have hv' : (trDecl (PS pr ds) (stabOfP pr spec ds) d).value =
          .code (trC (PS pr ds) (stabOfP pr spec ds) [] body) := by
        simp [trDecl, hv]
      rw [hv']
      simp only at h ⊢
      rw [trDecl_params, ← LPure.VL.length hvs]
      split at h
      · rename_i hl
        rw [if_pos hl]
        exact (ih m (Nat.le_refl _)).1 N' _ _ [] body (by omega)
          (EnvR.bindParams EnvR.nil hvs) (Inv.nil _) h
      · cases h

theorem tapply_succ : ∀ N v v' vs vs', 2 * (m + 1) ≤ N →
    VR (PS pr ds) (stabOfP pr spec ds) v v' → VRL (PS pr ds) (stabOfP pr spec ds) vs vs' →
    applyVal (PS pr ds) N v vs = .timeout → applyVal (PT pr spec ds) (m + 1) v' vs' = .timeout := by
  intro N v v' vs vs' hN hv hvs h
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases hvs with
  | nil => simp [applyVal] at h
  | @cons a a' as as' ha has =>
    cases hv with
    | @pap f us us' us'' hus e =>
      cases e
      simp only [applyVal] at h ⊢
      cases har : (PS pr ds).arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        rw [arity?_T hpr.noSpec har]
        simp only at h ⊢
        have hall := LPure.VL.append hus (.cons ha has)
        have hl := LPure.VL.length hall
        split at h
        · cases h
        · rename_i hlt
          rw [if_neg (hl ▸ hlt)]
          rcases bind_eq_timeout h with h1 | ⟨r, h1, h2⟩
          · rw [(ih m (Nat.le_refl _)).2.2.1 N' _ _ _ (by omega) (hall.take a0) h1]; rfl
          · obtain ⟨r', e1, hr⟩ := (stmt_all hpr spec ds N').2.2.1 _ _ _ _ (hall.take a0) h1
            rcases callDecl_of_ok e1 (by omega : m ≤ N') with e2 | e2
            · rw [e2]; rfl
            · rw [e2]
              exact (ih m (Nat.le_refl _)).2.2.2 N' _ _ _ _ (by omega) hr (hall.drop a0) h2
    | _ => simp [applyVal] at h

/-- The call of a specialized global out of fuel. -/
theorem tspec_call {f : Name} {i : Nat} {h : Name}
    (hf : (stabOfP pr spec ds).find? (·.1 == f) = some (f, i, h))
    {a : Nat} (ha : (PS pr ds).arity? h = some a) (ha0 : 0 < a)
    {us us' vs vs' : List IVal} (hi : i < us.length)
    (hus : VRL (PS pr ds) (stabOfP pr spec ds) us us')
    (hvs : VRL (PS pr ds) (stabOfP pr spec ds) vs vs') {N₀ : Nat} (hN : 2 * m ≤ N₀)
    (hc : callDecl (PS pr ds) N₀ f (us.set i (.pap h []) ++ vs) = .timeout) :
    callDecl (PT pr spec ds) m (specName f) (us' ++ vs') = .timeout := by
  obtain ⟨d, b, hd, hb, hip, hlast, hT⟩ := decl?_spec hf
  cases m with
  | zero => simp [callDecl]
  | succ k =>
  obtain ⟨N₁, rfl⟩ : ∃ N₁, N₀ = N₁ + 1 := ⟨N₀ - 1, by omega⟩
  simp only [callDecl, hd, hb] at hc
  split at hc
  · rename_i hl
    have hall := LPure.VL.append hus hvs
    have hlen := LPure.VL.length hall
    simp only [callDecl, hT]
    have hv' : (trDecl (PS pr ds) (stabOfP pr spec ds) (specDecl0 d i h)).value =
        .code (trC (PS pr ds) (stabOfP pr spec ds) [] (specBody d i h b)) := by
      simp [trDecl, specDecl0, hb]
    rw [hv']
    have hl' : ((trDecl (PS pr ds) (stabOfP pr spec ds) (specDecl0 d i h)).params.size ==
        (us' ++ vs').length) = true := by
      show (d.params.size == (us' ++ vs').length) = true
      simp only [List.length_append, List.length_set] at hl hlen ⊢
      simpa [← hlen] using hl
    simp only
    rw [if_pos hl']
    have hdp : declParams (trDecl (PS pr ds) (stabOfP pr spec ds) (specDecl0 d i h)) =
        declParams d := rfl
    rw [hdp]
    let pi : FVarId := (declParams d)[i]?.getD ⟨.anonymous⟩
    have hpi : (d.params[i]?.map (·.fvarId)).getD ⟨.anonymous⟩ = pi := by
      simp [pi, declParams]
    simp only [specBody, trC, hpi, trLV]
    have hK1 : Uncurry.extendK (PS pr ds) (stabOfP pr spec ds) [] pi (.pap h #[] rfl) =
        [⟨pi, h, #[], none⟩] := by
      simp [Uncurry.extendK, entryOf, argsMention, kill]
    rw [hK1]
    cases k with
    | zero => simp [evalCode]
    | succ j =>
    simp only [evalCode]
    have hsrc : evalCode (PS pr ds) N₁
        (LcnfProof.Impure.bindParams [] (declParams d) (us.set i (.pap h []) ++ vs)) b =
          .timeout := hc
    cases j with
    | zero => simp [evalLet]; rfl
    | succ j' =>
    have hpap : evalLet (PT pr spec ds) (j' + 1)
        (LcnfProof.Impure.bindParams [] (declParams d) (us' ++ vs')) (.pap h #[] rfl) =
          .ok (.pap h []) := by
      have hT := arity?_T hpr.noSpec (spec := spec) ha
      simp only [evalLet, argVals, List.mapM_nil]
      show (match (PT pr spec ds).arity? h with
        | some ar => if ([] : List IVal).length < ar then LcnfProof.Res.ok (IVal.pap h [])
          else LcnfProof.Res.stuck
        | none => LcnfProof.Res.stuck) = _
      rw [hT]
      simp [ha0]
    have hpi_get : (declParams d)[i]? = some pi := by
      simp only [pi, declParams]
      rw [List.getElem?_map]
      have : d.params.toList[i]? = some d.params[i] := by
        rw [Array.getElem?_toList]; exact Array.getElem?_eq_getElem hip
      rw [this]; rfl
    have hiL : i < (us ++ vs).length := by simp; omega
    have hset : us.set i (.pap h []) ++ vs = (us ++ vs).set i (.pap h []) := by
      rw [List.set_append_left _ _ hi]
    have hER : EnvR (PS pr ds) (stabOfP pr spec ds)
        (LcnfProof.Impure.bindParams [] (declParams d) (us.set i (.pap h []) ++ vs))
        ((pi, .pap h []) :: LcnfProof.Impure.bindParams [] (declParams d) (us' ++ vs')) := by
      intro x _
      simp only [LcnfProof.Impure.bindParams, List.append_nil, hset]
      by_cases ex : pi = x
      · subst ex
        rw [find?_zip_rev_last hpi_get hlast hiL, find?_cons_eq]
        exact .some (.pap .nil rfl)
      · rw [find?_zip_rev_set hpi_get ex, find?_cons_ne ex]
        exact EnvR.zip_rev hall x id
    have hInv : Inv (PS pr ds) (stabOfP pr spec ds) [⟨pi, h, #[], none⟩]
        (LcnfProof.Impure.bindParams [] (declParams d) (us.set i (.pap h []) ++ vs)) := by
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      refine ⟨[], ?_, rfl, trivial⟩
      simp only [LcnfProof.Impure.bindParams, List.append_nil, hset]
      exact find?_zip_rev_last hpi_get hlast hiL
    rw [hpap]
    exact (ih (j' + 1) (by omega)).1 N₁ _ _ _ _ (by omega) hER hInv hsrc
  · cases hc

theorem tlet_succ : ∀ N ρ ρ' K e, 2 * (m + 1) ≤ N → EnvR (PS pr ds) (stabOfP pr spec ds) ρ ρ' →
    Inv (PS pr ds) (stabOfP pr spec ds) K ρ → evalLet (PS pr ds) N ρ e = .timeout →
    evalLet (PT pr spec ds) (m + 1) ρ' (trLV (PS pr ds) K e) = .timeout := by
  intro N ρ ρ' K e hN hρ hK h
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases e with
  | fap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    simp only [trLV, evalLet]
    rw [e1]
    exact (ih m (Nat.le_refl _)).2.2.1 N' _ _ _ (by omega) hvs h2
  | fvar y args =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      simp only at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some ey
      have dflt : evalLet (PT pr spec ds) (m + 1) ρ' (.fvar y args) = .timeout := by
        simp only [evalLet]
        rw [e1]
        show (match ρ'.find? y with
          | some v => applyVal (PT pr spec ds) m v vs'
          | none => .stuck) = .timeout
        rw [ey']
        exact (ih m (Nat.le_refl _)).2.2.2 N' _ _ _ _ (by omega) hv0 hvs h2
      simp only [trLV]
      cases hk : lookupK K y with
      | none => exact dflt
      | some e =>
        simp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          obtain ⟨hpos, har⟩ := hc
          obtain ⟨hm, hey⟩ := lookupK_mem hk
          obtain ⟨us, hfy, hzs, hsp⟩ := hK e hm
          rw [hey, ey] at hfy
          cases hfy
          have hvl := argVals_length h1
          have hul := argVals_length hzs
          have hne : vs ≠ [] := by
            intro e; rw [e] at hvl; simp at hvl; omega
          obtain ⟨us', ezs, hus⟩ := argVals_rel hρ hzs
          simp only [evalLet]
          rw [argVals_append ezs e1]
          show callDecl (PT pr spec ds) m (callee e.f e.sp) (us' ++ vs') = .timeout
          cases N' with
          | zero => omega
          | succ k =>
            have har' : (PS pr ds).arity? e.f = some ((spv e.sp us).length + vs.length) := by
              rw [spv_length, hul, hvl]; exact har
            obtain ⟨y0, f, zs, sp⟩ := e
            cases sp with
            | none =>
              rcases applyVal_sat_timeout h2 hne har' with hc | hk0
              · exact (ih m (Nat.le_refl _)).2.2.1 k _ _ _ (by omega) (hus.append hvs) hc
              · subst hk0
                have hm0 : m = 0 := by omega
                subst hm0
                simp [callDecl]
            | some ih' =>
              obtain ⟨i, h0⟩ := ih'
              obtain ⟨hi, hf, a, ha, ha0⟩ := hsp
              rcases applyVal_sat_timeout h2 hne har' with hc | hk0
              · exact tspec_call hpr spec ds m ih hf ha ha0 hi hus hvs (by omega) hc
              · subst hk0
                have hm0 : m = 0 := by omega
                subst hm0
                simp [callDecl]
        · exact dflt
  | lit _ => simp [evalLet] at h
  | erased => simp [evalLet] at h
  | ctor _ _ _ => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | oproj _ _ _ => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | uproj _ _ _ => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | sproj _ _ _ _ => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | pap _ _ _ => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem tcode_succ : ∀ N ρ ρ' K c, 2 * (m + 1) ≤ N → EnvR (PS pr ds) (stabOfP pr spec ds) ρ ρ' →
    Inv (PS pr ds) (stabOfP pr spec ds) K ρ → evalCode (PS pr ds) N ρ c = .timeout →
    evalCode (PT pr spec ds) (m + 1) ρ' (trC (PS pr ds) (stabOfP pr spec ds) K c) = .timeout := by
  intro N ρ ρ' K c hN hρ hK h
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have IC := (ih m (Nat.le_refl _)).1
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    simp only [trC, evalCode]
    rcases bind_eq_timeout h with h1 | ⟨a, h1, h2⟩
    · rw [(ih m (Nat.le_refl _)).2.1 N' _ _ _ _ (by omega) hρ hK h1]; rfl
    · obtain ⟨a', e1, ha⟩ := (stmt_all hpr spec ds N').2.1 _ _ _ _ _ hρ hK h1
      have hK' := Inv.extendK (fun e he => mem_stabOf he) hK d.fvarId d.value h1
      rcases evalLet_of_ok e1 (by omega : m ≤ N') with e2 | e2
      · rw [e2]; rfl
      · rw [e2]
        exact IC N' _ _ _ _ (by omega) (hρ.cons ha) hK' h2
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    simp only [trC, evalCode]
    exact IC N' _ _ _ _ (by omega) (hρ.cons (VR.jp hρ hK)) (hK.kill _ _) h
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    simp only [trC, evalCode]
    rw [e1]
    show (match ρ'.find? j with
      | some (.jp ρ'' ps body) =>
        if ps.length == vs'.length then evalCode (PT pr spec ds) m (bindParams ρ'' ps vs') body
        else .stuck
      | _ => .stuck) = .timeout
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some ej
      rw [ej']
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨hG1, K0, hK0, rfl⟩ := hJ
        have hE : EnvR (PS pr ds) (stabOfP pr spec ds) env env' := fun x _ => hE x (hG1 x)
        simp only at h2 ⊢
        split at h2
        · rename_i hl
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact IC N' _ _ _ _ (by omega) (EnvR.bindParams hE hvs) (hK0.killAll ps vs) h2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    simp only [trC, trAs, evalCode]
    rw [LPure.find_bind_tagOf hρ id]
    revert h
    split
    · rename_i t ht
      have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
      have d2 : (Cases.mk tn rt dsc
          ({ toList := trAl (PS pr ds) (stabOfP pr spec ds) K l } : Array _)).discr = dsc := rfl
      rw [d1] at ht
      rw [d2, ht]
      simp only
      have e : (Cases.mk tn rt dsc
          ({ toList := trAl (PS pr ds) (stabOfP pr spec ds) K l } : Array _)).alts.toList =
          trAl (PS pr ds) (stabOfP pr spec ds) K l := rfl
      have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
      rw [e, e', altForTag_tr]
      cases hc : altForTag l t with
      | none => intro h; cases h
      | some code => intro h; exact IC N' _ _ _ _ (by omega) hρ hK h
    · intro h; cases h
  | «return» x => simp only [evalCode] at h; exact absurd h (ofOption_ne_timeout _)
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    simp only [trC, evalCode]
    rw [e1]
    exact IC N' _ _ _ _ (by omega) hρ₁ (hK.kill x u) h2
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    simp only [trC, evalCode]
    rw [e1]
    exact IC N' _ _ _ _ (by omega) hρ₁ (hK.kill x u) h2
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

end Succ

theorem tstmt_all (hpr : UPrims pr) (spec : Bool) (ds : Array (Decl .impure)) :
    ∀ n, TStmt pr spec ds n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact tstmt_zero pr spec ds
    | succ m =>
      have ih' : ∀ k, k ≤ m → TStmt pr spec ds k := fun k hk => ih k (Nat.lt_succ_of_le hk)
      exact ⟨tcode_succ hpr spec ds m ih', tlet_succ hpr spec ds m ih', tcall_succ hpr spec ds m ih',
        tapply_succ hpr spec ds m ih'⟩

/-- **The timeout clause of uncurrying and fixpoint specialization**: the entry of the source out
of fuel at `2 n` gives the entry of the target out of fuel at `n`. -/
theorem uncurryDs_timeout (hpr : UPrims pr) {spec : Bool} {ds : Array (Decl .impure)} {n : Nat}
    {c : Name} (h : evalDecl (PS pr ds) (2 * n) c = .timeout) :
    evalDecl (PT pr spec ds) n c = .timeout := by
  unfold evalDecl at h ⊢
  cases hd : (PS pr ds).decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    rw [decl?_T hd]
    simp only at h ⊢
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      have hv' : (trDecl (PS pr ds) (stabOfP pr spec ds) d).value =
          .code (trC (PS pr ds) (stabOfP pr spec ds) [] body) := by
        simp [trDecl, hv]
      rw [hv', trDecl_params]
      simp only at h ⊢
      split at h
      · rename_i he
        rw [if_pos he]
        exact (tstmt_all hpr spec ds n).1 _ _ _ [] body (Nat.le_refl _) EnvR.nil (Inv.nil _) h
      · cases h

/-- **Uncurrying and fixpoint specialization preserve divergence.** -/
theorem uncurryDs_diverges (hpr : UPrims pr) {spec : Bool} {ds : Array (Decl .impure)} {c : Name}
    (h : ∀ N, evalDecl (PS pr ds) N c = .timeout) : ∀ n, evalDecl (PT pr spec ds) n c = .timeout :=
  fun n => uncurryDs_timeout hpr (h (2 * n))

end Middle.M4.Uncurry
