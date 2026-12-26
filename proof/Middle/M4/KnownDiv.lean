import Middle.M4.KnownSim
import Middle.LPure.Fuel

/-!
# Known-function calls: divergence

The timeout clause of the known-call pass (`TStmt`): a run of the source that is out of fuel at
a fuel `N ≥ 2 n` has a related run of the target that is out of fuel at `n`. The bound: a known
call `let r := y args` (`applyVal` then `callDecl`) is one level deeper than its translation
`let r := fap f (zs ++ args)` (`callDecl`), and every level of the target is a level of the source,
so the source needs at most twice the target's fuel. This is the form of CertiRocq's
post-conditions on fuel (`bounds.v`: the source fuel is bounded by a function of the target
fuel), with which `preord_exp` relates a source out of fuel to a target out of fuel
(`logical_relations.v`, `preord_exp_preserves_divergence`).

`knownDs_timeout`: the entry of the source out of fuel at `2 n` gives the entry of the target out
of fuel at `n`; `knownDs_diverges`: a diverging source has a diverging target.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Known

open Middle.Known Middle.M4

open LcnfProof.Impure
open Middle.LPure (bind_eq_timeout bind_timeout_of_ne argVals_ne_timeout setScalar_ne_timeout
  scalarAt_ne_timeout ofOption_ne_timeout ok_ne_timeout evalLet_of_ok callDecl_of_ok)

variable {pr : Prims} {ds : Array (Decl .impure)}

/-- A saturating application of a partial application that is out of fuel: the call is out of
fuel, or the fuel left after the call is zero. -/
theorem applyVal_sat_timeout {P : IProg} {k : Nat} {f : Name} {us vs : List IVal}
    (h : applyVal P (k + 1) (.pap f us) vs = .timeout) (hvs : vs ≠ [])
    (har : P.arity? f = some (us.length + vs.length)) :
    callDecl P k f (us ++ vs) = .timeout ∨ k = 0 := by
  obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hvs
  simp only [applyVal, har] at h
  rw [if_neg (by simp)] at h
  have e1 : (us ++ v :: vs).take (us.length + (v :: vs).length) = us ++ v :: vs := by
    apply List.take_of_length_le; simp
  have e2 : (us ++ v :: vs).drop (us.length + (v :: vs).length) = [] := by
    apply List.drop_of_length_le; simp
  rw [e1, e2] at h
  rcases bind_eq_timeout h with h1 | ⟨r, _, h2⟩
  · exact .inl h1
  · cases k with
    | zero => exact .inr rfl
    | succ k => simp [applyVal] at h2

/-- The timeout clause at target fuel `n`, for source fuels `N ≥ 2 n`. -/
def TStmt (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ N ρ ρ' K c, 2 * n ≤ N → VRE (arOf ds) ρ ρ' → Inv K ρ →
      evalCode (PS pr ds) N ρ c = .timeout →
      evalCode (PT pr ds) n ρ' (knownC (arOf ds) K c) = .timeout) ∧
  (∀ N ρ ρ' K e, 2 * n ≤ N → VRE (arOf ds) ρ ρ' → Inv K ρ →
      evalLet (PS pr ds) N ρ e = .timeout →
      evalLet (PT pr ds) n ρ' (knownLV (arOf ds) K e) = .timeout) ∧
  (∀ N f vs vs', 2 * n ≤ N → VRL (arOf ds) vs vs' → callDecl (PS pr ds) N f vs = .timeout →
      callDecl (PT pr ds) n f vs' = .timeout) ∧
  (∀ N v v' vs vs', 2 * n ≤ N → VR (arOf ds) v v' → VRL (arOf ds) vs vs' →
      applyVal (PS pr ds) N v vs = .timeout → applyVal (PT pr ds) n v' vs' = .timeout)

theorem tstmt_zero (pr : Prims) (ds : Array (Decl .impure)) : TStmt pr ds 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ => by simp [evalCode], fun _ _ _ _ _ _ _ _ _ => by simp [evalLet],
    fun _ _ _ _ _ _ _ => by simp [callDecl], fun _ _ _ _ _ _ _ _ _ => by simp [applyVal]⟩

section Succ

variable (hpr : NumPrims pr) (ds : Array (Decl .impure)) (m : Nat) (ih : ∀ k, k ≤ m → TStmt pr ds k)
include hpr ih

theorem tcall_succ : ∀ N f vs vs', 2 * (m + 1) ≤ N → VRL (arOf ds) vs vs' →
    callDecl (PS pr ds) N f vs = .timeout → callDecl (PT pr ds) (m + 1) f vs' = .timeout := by
  intro N f vs vs' hN hvs h
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [callDecl] at h ⊢
  rw [decl?_knownDs]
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
    simp only [Option.map_some] at h ⊢
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      have hv' : (knownDecl (arOf ds) d).value = .code (knownC (arOf ds) [] body) := by
        simp [knownDecl, hv]
      rw [hv']
      simp only at h ⊢
      rw [knownDecl_params, ← LPure.VL.length hvs]
      split at h
      · rename_i hl
        rw [if_pos hl]
        exact (ih m (Nat.le_refl _)).1 N' _ _ [] body (by omega)
          (LPure.EnvV.bindParams LPure.EnvV.nil hvs) (Inv.nil _) h
      · cases h

theorem tapply_succ : ∀ N v v' vs vs', 2 * (m + 1) ≤ N → VR (arOf ds) v v' →
    VRL (arOf ds) vs vs' → applyVal (PS pr ds) N v vs = .timeout →
    applyVal (PT pr ds) (m + 1) v' vs' = .timeout := by
  intro N v v' vs vs' hN hv hvs h
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases hvs with
  | nil => simp [applyVal] at h
  | @cons a a' as as' ha has =>
    cases hv with
    | @pap f us us' us'' hus e =>
      cases e
      simp only [applyVal] at h ⊢
      rw [arity?_knownDs]
      cases har : (PS pr ds).arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        simp only at h ⊢
        have hall := LPure.VL.append hus (LPure.VL.cons ha has)
        have hl := LPure.VL.length hall
        split at h
        · cases h
        · rename_i hlt
          rw [if_neg (hl ▸ hlt)]
          rcases bind_eq_timeout h with h1 | ⟨r, h1, h2⟩
          · rw [(ih m (Nat.le_refl _)).2.2.1 N' _ _ _ (by omega) (hall.take a0) h1]; rfl
          · obtain ⟨r', e1, hr⟩ := (stmt_all hpr ds N').2.2.1 _ _ _ _ (hall.take a0) h1
            rcases callDecl_of_ok e1 (by omega : m ≤ N') with e2 | e2
            · rw [e2]; rfl
            · rw [e2]
              exact (ih m (Nat.le_refl _)).2.2.2 N' _ _ _ _ (by omega) hr (hall.drop a0) h2
    | _ => simp [applyVal] at h

theorem tlet_succ : ∀ N ρ ρ' K e, 2 * (m + 1) ≤ N → VRE (arOf ds) ρ ρ' → Inv K ρ →
    evalLet (PS pr ds) N ρ e = .timeout →
    evalLet (PT pr ds) (m + 1) ρ' (knownLV (arOf ds) K e) = .timeout := by
  intro N ρ ρ' K e hN hρ hK h
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases e with
  | fap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [knownLV, evalLet]
    rw [e1]
    exact (ih m (Nat.le_refl _)).2.2.1 N' _ _ _ (by omega) hvs h2
  | fvar y args =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      simp only at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some id ey
      have dflt : evalLet (PT pr ds) (m + 1) ρ' (.fvar y args) = .timeout := by
        simp only [evalLet]
        rw [e1]
        show (match ρ'.find? y with
          | some v => applyVal (PT pr ds) m v vs'
          | none => .stuck) = .timeout
        rw [ey']
        exact (ih m (Nat.le_refl _)).2.2.2 N' _ _ _ _ (by omega) hv0 hvs h2
      simp only [knownLV]
      cases hk : lookupK K y with
      | none => exact dflt
      | some fz =>
        obtain ⟨f, zs⟩ := fz
        simp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          obtain ⟨hpos, har⟩ := hc
          obtain ⟨us, hfy, hzs⟩ := hK y f zs (lookupK_mem hk)
          rw [hfy] at ey
          cases ey
          have hvl := argVals_length h1
          have hul := argVals_length hzs
          have hne : vs ≠ [] := by
            intro e; rw [e] at hvl; simp at hvl; omega
          obtain ⟨us', ezs, hus⟩ := LPure.argVals_rel₀ hρ hzs
          simp only [evalLet]
          rw [argVals_append ezs e1]
          show callDecl (PT pr ds) m f (us' ++ vs') = .timeout
          cases N' with
          | zero => omega
          | succ k =>
            have har' : (PS pr ds).arity? f = some (us.length + vs.length) := by
              rw [hul, hvl]; exact progP_arity_of har
            rcases applyVal_sat_timeout h2 hne har' with hc | hk0
            · exact (ih m (Nat.le_refl _)).2.2.1 k _ _ _ (by omega) (hus.append hvs) hc
            · subst hk0
              have hm0 : m = 0 := by omega
              subst hm0
              simp [callDecl]
        · exact dflt
  | lit l => simp [evalLet] at h
  | erased => simp [evalLet] at h
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i args hp =>
    exfalso
    simp only [evalLet] at h
    obtain ⟨vs, _, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    revert h2; split <;> exact fun h => by cases h
  | oproj i x hp =>
    exfalso
    simp only [evalLet] at h
    revert h; split
    · exact ofOption_ne_timeout _
    · exact fun h => by cases h
  | uproj i x hp => simp only [evalLet] at h; exact absurd h (scalarAt_ne_timeout _ _)
  | sproj n off x hp => simp only [evalLet] at h; exact absurd h (scalarAt_ne_timeout _ _)
  | pap f args hp =>
    exfalso
    simp only [evalLet] at h
    obtain ⟨vs, _, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    revert h2; split
    · split <;> exact fun h => by cases h
    · exact fun h => by cases h
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem tcode_succ : ∀ N ρ ρ' K c, 2 * (m + 1) ≤ N → VRE (arOf ds) ρ ρ' → Inv K ρ →
    evalCode (PS pr ds) N ρ c = .timeout →
    evalCode (PT pr ds) (m + 1) ρ' (knownC (arOf ds) K c) = .timeout := by
  intro N ρ ρ' K c hN hρ hK h
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have IC := (ih m (Nat.le_refl _)).1
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    simp only [knownC, evalCode]
    rcases bind_eq_timeout h with h1 | ⟨a, h1, h2⟩
    · rw [(ih m (Nat.le_refl _)).2.1 N' _ _ _ _ (by omega) hρ hK h1]; rfl
    · obtain ⟨a', e1, ha⟩ := (stmt_all hpr ds N').2.1 _ _ _ _ _ hρ hK h1
      have hK' := hK.extendK d.fvarId d.value a (fun f zs hp e => by
        rw [e] at h1; exact evalLet_pap h1)
      rcases evalLet_of_ok e1 (by omega : m ≤ N') with e2 | e2
      · rw [e2]; rfl
      · rw [e2]
        exact IC N' _ _ _ _ (by omega) (hρ.cons ha) hK' h2
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    simp only [knownC, evalCode]
    exact IC N' _ _ _ _ (by omega) (hρ.cons (VR.jp hρ hK)) (hK.kill _ _) h
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [knownC, evalCode]
    rw [e1]
    show (match ρ'.find? j with
      | some (.jp ρ'' ps body) =>
        if ps.length == vs'.length then evalCode (PT pr ds) m (bindParams ρ'' ps vs') body
        else .stuck
      | _ => .stuck) = .timeout
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some id ej
      rw [ej']
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨hG1, K0, hK0, rfl⟩ := hJ
        have hE : VRE (arOf ds) env env' := fun x _ => hE x (hG1 x)
        simp only at h2 ⊢
        split at h2
        · rename_i hl
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact IC N' _ _ _ _ (by omega) (LPure.EnvV.bindParams hE hvs) (hK0.killAll ps vs) h2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    simp only [knownC, knownAs, evalCode]
    rw [LPure.find_bind_tagOf hρ id]
    revert h
    split
    · rename_i t ht
      have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
      have d2 : (Cases.mk tn rt dsc ({ toList := knownAl (arOf ds) K l } : Array _)).discr =
          dsc := rfl
      rw [d1] at ht
      rw [d2, ht]
      simp only
      have e : (Cases.mk tn rt dsc ({ toList := knownAl (arOf ds) K l } : Array _)).alts.toList =
          knownAl (arOf ds) K l := rfl
      have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
      rw [e, e', altForTag_known]
      cases hc : altForTag l t with
      | none => intro h; cases h
      | some code => intro h; exact IC N' _ _ _ _ (by omega) hρ hK h
    · intro h; cases h
  | «return» x => simp only [evalCode] at h; exact absurd h (ofOption_ne_timeout _)
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    simp only [knownC, evalCode]
    rw [e1]
    exact IC N' _ _ _ _ (by omega) hρ₁ (hK.kill x u) h2
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    simp only [knownC, evalCode]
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

theorem tstmt_all (hpr : NumPrims pr) (ds : Array (Decl .impure)) : ∀ n, TStmt pr ds n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact tstmt_zero pr ds
    | succ m =>
      have ih' : ∀ k, k ≤ m → TStmt pr ds k := fun k hk => ih k (Nat.lt_succ_of_le hk)
      exact ⟨tcode_succ hpr ds m ih', tlet_succ hpr ds m ih', tcall_succ hpr ds m ih',
        tapply_succ hpr ds m ih'⟩

/-- **The timeout clause of known calls**: the entry of the source out of fuel at `2 n` gives the
entry of the target out of fuel at `n`. -/
theorem knownDs_timeout (hpr : NumPrims pr) {ds : Array (Decl .impure)} {n : Nat} {c : Name}
    (h : evalDecl (PS pr ds) (2 * n) c = .timeout) : evalDecl (PT pr ds) n c = .timeout := by
  unfold evalDecl at h ⊢
  rw [decl?_knownDs]
  cases hd : (PS pr ds).decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Option.map_some] at h ⊢
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      have hv' : (knownDecl (arOf ds) d).value = .code (knownC (arOf ds) [] body) := by
        simp [knownDecl, hv]
      rw [hv', knownDecl_params]
      simp only at h ⊢
      split at h
      · rename_i he
        rw [if_pos he]
        exact (tstmt_all hpr ds n).1 _ _ _ [] body (Nat.le_refl _) LPure.EnvV.nil (Inv.nil _) h
      · cases h

/-- **Known calls preserve divergence.** -/
theorem knownDs_diverges (hpr : NumPrims pr) {ds : Array (Decl .impure)} {c : Name}
    (h : ∀ N, evalDecl (PS pr ds) N c = .timeout) : ∀ n, evalDecl (PT pr ds) n c = .timeout :=
  fun n => knownDs_timeout hpr (h (2 * n))

end Middle.M4.Known
