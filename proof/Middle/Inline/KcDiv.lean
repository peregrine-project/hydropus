import Middle.Inline.KcSim
import Middle.M4.DeadDiv

/-!
# Projection and case of a known constructor: the timeout clause

A `cases` of a known value costs the source one level of fuel that the target does not spend; a
projection of a known constructor costs the target one level more than the source (a copy), which
the timeout clause does not need. The clause (`TStmt`) has the bound `N ≥ A n + casesC c` for code
`c` at target fuel `n`, `A = maxCases ds + 5` (`kA`): the `cases` of the current body that the
target skips are paid by `casesC c`, and every call or jump of the target costs one level, against
at most `A` levels of the source (a body has at most `maxCases ds` `cases`; the join points carry
this bound in `JC`). This is the bound of the dead-let pass (`Middle/M4/DeadDiv.lean`) with
`cases` in place of `let`s, the form of CertiRocq's bound for its shrinker (`bounds.v`).

`kcDs_timeout`: the entry of the source out of fuel at `kA ds * n + maxCases ds` gives the entry of
the target out of fuel at `n`; `kcDs_diverges`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline

open LcnfProof.Impure
open Middle.M4
open Middle.LPure (bind_eq_timeout bind_timeout_of_ne argVals_ne_timeout setScalar_ne_timeout
  ofOption_ne_timeout evalLet_of_ok callDecl_of_ok)

variable {pr : Prims} {ds : Array (Decl .impure)}

/-- The factor of the bound. -/
def kA (ds : Array (Decl .impure)) : Nat := maxCases ds + 5

/-- The timeout clause at target fuel `n`. -/
def TStmt (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ N ρ ρ' K c, kA ds * n + casesC c ≤ N → VCE (maxCases ds) ρ ρ' → KInv K ρ →
      casesC c ≤ maxCases ds → evalCode (PS pr ds) N ρ c = .timeout →
      evalCode (PT pr ds) n ρ' (kcC K c) = .timeout) ∧
  (∀ N ρ ρ' K e, kA ds * n ≤ N → VCE (maxCases ds) ρ ρ' → KInv K ρ →
      evalLet (PS pr ds) N ρ e = .timeout → evalLet (PT pr ds) n ρ' (kcLV K e) = .timeout) ∧
  (∀ N f vs vs', kA ds * n ≤ N → VCL (maxCases ds) vs vs' →
      callDecl (PS pr ds) N f vs = .timeout → callDecl (PT pr ds) n f vs' = .timeout) ∧
  (∀ N v v' vs vs', kA ds * n ≤ N → VC (maxCases ds) v v' → VCL (maxCases ds) vs vs' →
      applyVal (PS pr ds) N v vs = .timeout → applyVal (PT pr ds) n v' vs' = .timeout)

theorem tstmt_zero (pr : Prims) (ds : Array (Decl .impure)) : TStmt pr ds 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => by simp [evalCode], fun _ _ _ _ _ _ _ _ _ => by simp [evalLet],
    fun _ _ _ _ _ _ _ => by simp [callDecl], fun _ _ _ _ _ _ _ _ _ => by simp [applyVal]⟩

/-- The simulation of terminating runs at the pass's bound. -/
theorem okSim (hpr : NumPrims pr) (ds : Array (Decl .impure)) (n : Nat) :
    Stmt pr (maxCases ds) ds n :=
  stmt_allF (Middle.MachineFrag.NumPrims.fo hpr _) ds (Nat.le_refl _) n

section Succ

variable (hpr : NumPrims pr) (ds : Array (Decl .impure)) (m : Nat)
  (ih : ∀ k, k ≤ m → TStmt pr ds k)
include hpr ih

theorem tcall_succ : ∀ N f vs vs', kA ds * (m + 1) ≤ N → VCL (maxCases ds) vs vs' →
    callDecl (PS pr ds) N f vs = .timeout → callDecl (PT pr ds) (m + 1) f vs' = .timeout := by
  intro N f vs vs' hN hvs h
  have hA : kA ds * (m + 1) = kA ds * m + kA ds := Nat.mul_succ _ _
  have hA5 : kA ds = maxCases ds + 5 := rfl
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [callDecl] at h ⊢
  rw [decl?_kcDs]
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
      have hv' : (kcDecl d).value = .code (kcC [] body) := by simp [kcDecl, hv]
      rw [hv']
      simp only at h ⊢
      rw [kcDecl_params, ← LPure.VL.length hvs]
      have hlb := casesC_le_maxCases hd hv
      split at h
      · rename_i hl
        rw [if_pos hl]
        exact (ih m (Nat.le_refl _)).1 N' _ _ [] body (by omega)
          (LPure.EnvV.bindParams LPure.EnvV.nil hvs) (KInv.nil _) hlb h
      · cases h

theorem tapply_succ : ∀ N v v' vs vs', kA ds * (m + 1) ≤ N → VC (maxCases ds) v v' →
    VCL (maxCases ds) vs vs' → applyVal (PS pr ds) N v vs = .timeout →
    applyVal (PT pr ds) (m + 1) v' vs' = .timeout := by
  intro N v v' vs vs' hN hv hvs h
  have hA : kA ds * (m + 1) = kA ds * m + kA ds := Nat.mul_succ _ _
  have hA5 : kA ds = maxCases ds + 5 := rfl
  have hAm : m ≤ kA ds * m := Nat.le_mul_of_pos_left m (by omega)
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases hvs with
  | nil => simp [applyVal] at h
  | @cons a a' as as' ha has =>
    cases hv with
    | @pap f us us' us'' hus e =>
      cases e
      simp only [applyVal] at h ⊢
      rw [arity?_kcDs]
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
          · obtain ⟨r', e1, hr⟩ := (okSim hpr ds N').2.2.1 _ _ _ _ (hall.take a0) h1
            rcases callDecl_of_ok e1 (by omega : m ≤ N' + 1) with e2 | e2
            · rw [e2]; rfl
            · rw [e2]
              exact (ih m (Nat.le_refl _)).2.2.2 N' _ _ _ _ (by omega) hr (hall.drop a0) h2
    | _ => simp [applyVal] at h

theorem tlet_succ : ∀ N ρ ρ' K e, kA ds * (m + 1) ≤ N → VCE (maxCases ds) ρ ρ' → KInv K ρ →
    evalLet (PS pr ds) N ρ e = .timeout → evalLet (PT pr ds) (m + 1) ρ' (kcLV K e) = .timeout := by
  intro N ρ ρ' K e hN hρ hK h
  have hA : kA ds * (m + 1) = kA ds * m + kA ds := Nat.mul_succ _ _
  have hA5 : kA ds = maxCases ds + 5 := rfl
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases e with
  | fap f args hp =>
    simp only [evalLet] at h
    simp only [kcLV, evalLet]
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    rw [e1]
    exact (ih m (Nat.le_refl _)).2.2.1 N' _ _ _ (by omega) hvs h2
  | fvar y args =>
    simp only [evalLet] at h
    simp only [kcLV, evalLet]
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    rw [e1]
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      simp only at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some id ey
      show (match ρ'.find? y with
        | some v => applyVal (PT pr ds) m v vs'
        | none => .stuck) = .timeout
      rw [ey']
      exact (ih m (Nat.le_refl _)).2.2.2 N' _ _ _ _ (by omega) hv0 hvs h2
  | lit _ => exact absurd h (Dead.evalLet_simple_ne_timeout trivial)
  | erased => exact absurd h (Dead.evalLet_simple_ne_timeout trivial)
  | ctor _ _ _ => exact absurd h (Dead.evalLet_simple_ne_timeout trivial)
  | oproj _ _ _ => exact absurd h (Dead.evalLet_simple_ne_timeout trivial)
  | uproj _ _ _ => exact absurd h (Dead.evalLet_simple_ne_timeout trivial)
  | sproj _ _ _ _ => exact absurd h (Dead.evalLet_simple_ne_timeout trivial)
  | pap _ _ _ => exact absurd h (Dead.evalLet_simple_ne_timeout trivial)
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

/-- The code clause, by induction on the number of `cases` (a removed `cases` keeps the target
fuel). -/
theorem tcode_succ (L : Nat) : ∀ N ρ ρ' K c, casesC c = L → kA ds * (m + 1) + casesC c ≤ N →
    VCE (maxCases ds) ρ ρ' → KInv K ρ → casesC c ≤ maxCases ds →
    evalCode (PS pr ds) N ρ c = .timeout →
    evalCode (PT pr ds) (m + 1) ρ' (kcC K c) = .timeout := by
  induction L using Nat.strongRecOn with
  | _ L ihL =>
  intro N ρ ρ' K c hL hN hρ hK hl h
  have hA : kA ds * (m + 1) = kA ds * m + kA ds := Nat.mul_succ _ _
  have hA5 : kA ds = maxCases ds + 5 := rfl
  have hAm : m ≤ kA ds * m := Nat.le_mul_of_pos_left m (by omega)
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have IC := (ih m (Nat.le_refl _)).1
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    have hlk : casesC (.let d k) = casesC k := rfl
    simp only [kcC, evalCode]
    rcases bind_eq_timeout h with h1 | ⟨a, h1, h2⟩
    · rw [(ih m (Nat.le_refl _)).2.1 N' _ _ _ _ (by omega) hρ hK h1]; rfl
    · obtain ⟨a', e1, ha⟩ := (okSim hpr ds N').2.1 _ _ _ _ _ hρ hK h1
      have hK' := hK.extendK d.fvarId d.value a
        (fun i args hp e => by rw [e] at h1; exact evalLet_ctor h1)
        (fun l e => by rw [e] at h1; exact evalLet_lit h1)
      rcases evalLet_of_ok e1 (by omega : m ≤ N' + 1) with e2 | e2
      · rw [e2]; rfl
      · rw [e2]
        exact IC N' _ _ _ _ (by omega) (hρ.cons ha) hK' (by omega) h2
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    simp only [kcC, evalCode]
    have hl' : casesC v + casesC k = casesC (.jp ⟨x, nm, ps, t, v⟩ k) := rfl
    exact IC N' _ _ _ _ (by omega) (hρ.cons (VC.jp hρ hK (by omega))) (hK.kill _ _) (by omega) h
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [kcC, evalCode]
    rw [e1]
    show (match ρ'.find? j with
      | some (.jp ρ'' ps body) =>
        if ps.length == vs'.length then
          evalCode (PT pr ds) m (bindParams ρ'' ps vs') body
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
        obtain ⟨hG1, K0, hK0, rfl, hb⟩ := hJ
        have hE : VCE (maxCases ds) env env' := fun x _ => hE x (hG1 x)
        simp only at h2 ⊢
        split at h2
        · rename_i hl
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact IC N' _ _ _ _ (by omega) (LPure.EnvV.bindParams hE hvs) (hK0.killAll ps vs) hb h2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    have hcl : casesC (.cases ⟨tn, rt, dsc, ⟨l⟩⟩) = casesAl l + 1 := rfl
    simp only [evalCode] at h
    have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
    have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
    rw [d1, e'] at h
    cases hk : lookupK K dsc with
    | some kv =>
      have ht := hK.tag hk
      rw [ht] at h
      simp only at h
      cases hc' : altForTag l kv.tagOf with
      | none => rw [hc'] at h; cases h
      | some code =>
        rw [hc'] at h
        simp only at h
        have := casesC_alt hc'
        simp only [kcC, hk]
        rw [altForTag_kc, hc']
        exact ihL (casesC code) (by omega) N' _ _ _ code rfl (by omega) hρ hK (by omega) h
    | none =>
      simp only [kcC, hk, kcAs, evalCode]
      rw [LPure.find_bind_tagOf hρ id]
      revert h
      split
      · rename_i t ht
        have d2 : (Cases.mk tn rt dsc ({ toList := kcAl K l } : Array _)).discr = dsc := rfl
        rw [d2, ht]
        simp only
        have e : (Cases.mk tn rt dsc ({ toList := kcAl K l } : Array _)).alts.toList =
            kcAl K l := rfl
        rw [e, altForTag_kc]
        cases hc' : altForTag l t with
        | none => intro h; cases h
        | some code =>
          intro h
          have := casesC_alt hc'
          exact IC N' _ _ _ _ (by omega) hρ hK (by omega) h
      · intro h; cases h
  | «return» x => simp only [evalCode] at h; exact absurd h (ofOption_ne_timeout _)
  | uset x i y k hp =>
    have hlk : casesC (.uset x i y k hp) = casesC k := rfl
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    simp only [kcC, evalCode]
    rw [e1]
    exact IC N' _ _ _ _ (by omega) hρ₁ (hK.kill x u) (by omega) h2
  | sset x i off y ty k hp =>
    have hlk : casesC (.sset x i off y ty k hp) = casesC k := rfl
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    simp only [kcC, evalCode]
    rw [e1]
    exact IC N' _ _ _ _ (by omega) hρ₁ (hK.kill x u) (by omega) h2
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
      exact ⟨fun N ρ ρ' K c => tcode_succ hpr ds m ih' (casesC c) N ρ ρ' K c rfl,
        tlet_succ hpr ds m ih', tcall_succ hpr ds m ih', tapply_succ hpr ds m ih'⟩

/-- **The timeout clause of the known-constructor rules**: the entry of the source out of fuel at
`kA ds * n + maxCases ds` gives the entry of the target out of fuel at `n`. -/
theorem kcDs_timeout (hpr : NumPrims pr) {ds : Array (Decl .impure)} {n : Nat} {c : Name}
    (h : evalDecl (PS pr ds) (kA ds * n + maxCases ds) c = .timeout) :
    evalDecl (progP pr (kcDs ds)) n c = .timeout := by
  show evalDecl (PT pr ds) n c = .timeout
  unfold evalDecl at h ⊢
  rw [decl?_kcDs]
  cases hd : (PS pr ds).decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Option.map_some] at h ⊢
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      have hv' : (kcDecl d).value = .code (kcC [] body) := by simp [kcDecl, hv]
      rw [hv', kcDecl_params]
      simp only at h ⊢
      have hlb := casesC_le_maxCases hd hv
      split at h
      · rename_i he
        rw [if_pos he]
        exact (tstmt_all hpr ds n).1 _ [] [] [] body (by omega) LPure.EnvV.nil (KInv.nil _) hlb h
      · cases h

/-- **The known-constructor rules preserve divergence.** -/
theorem kcDs_diverges (hpr : NumPrims pr) {ds : Array (Decl .impure)} {c : Name}
    (h : ∀ N, evalDecl (PS pr ds) N c = .timeout) :
    ∀ n, evalDecl (progP pr (kcDs ds)) n c = .timeout :=
  fun n => kcDs_timeout hpr (h _)

end Middle.Inline
