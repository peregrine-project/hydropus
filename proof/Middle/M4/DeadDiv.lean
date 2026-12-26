import Middle.M4.DeadSim
import Middle.LPure.Fuel

/-!
# Dead-let elimination: divergence

The pass drops only lets whose value runs in bounded fuel (`dropOf ds`): a value that is
not a call (literals, `□`, constructors, projections, partial applications) is evaluated with one
level of fuel, a call of a name without declaration with two, and a call of a declaration whose
body is a flat chain (`flatC`) with at most `maxLets ds + 4` (`dropV_ne_timeout`). A dropped let
costs the source one level that the target does not spend, so the timeout clause (`TStmt`) has the
bound `N ≥ A n + letsC c` for code `c` at target fuel `n`, `A = maxLets ds + 5` (`dA`): the
lets of the current body that the target skips are paid by `letsC c`, and every call or jump of
the target costs one level, against at most `A` levels of the source (a body has at most
`maxLets ds` lets; the join points carry this bound in `JD`).

This is the form of CertiRocq's bound for its shrinker (`bounds.v`, `inline_bound`: the source
fuel is at most a linear function of the target fuel, with a constant for the local steps). A
dead call is never dropped, as CertiRocq's shrinker keeps a dead `Eletapp`: a dropped diverging
call would leave a terminating target.

`deadDs_timeout`: the entry of the source out of fuel at `A n + maxLets ds` gives the entry of the
target out of fuel at `n`; `deadDs_diverges`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Dead

open Middle.Dead Middle.M4

open LcnfProof.Impure
open Middle.Known (argsMention argVals_length)
open Middle.LPure (bind_eq_timeout bind_timeout_of_ne argVals_ne_timeout setScalar_ne_timeout
  scalarAt_ne_timeout ofOption_ne_timeout ok_ne_timeout evalLet_of_ok callDecl_of_ok)

variable {pr : Prims} {ds : Array (Decl .impure)}

/-! ## Values that run in bounded fuel -/

/-- A call of a name without declaration is a builtin call or stuck. -/
theorem callDecl_none_ne_timeout {f : Name} (hd : (progP pr ds).decl? f = none) (k : Nat)
    (vs : List IVal) : callDecl (progP pr ds) (k + 1) f vs ≠ .timeout := by
  simp only [callDecl, hd]
  simp only [progP]
  split
  · split
    · exact ofOption_ne_timeout _
    · exact fun h => by cases h
  · exact fun h => by cases h

/-- The values that are not calls run in one level of fuel. -/
theorem evalLet_simple_ne_timeout {P : IProg} {k : Nat} {ρ : IEnv} {e : LetValue .impure}
    (he : match e with
      | .lit _ | .erased | .ctor _ _ _ | .oproj _ _ _ | .uproj _ _ _ | .sproj _ _ _ _
      | .pap _ _ _ => True
      | _ => False) :
    evalLet P (k + 1) ρ e ≠ .timeout := by
  intro h
  cases e with
  | lit l => simp [evalLet] at h
  | erased => simp [evalLet] at h
  | ctor i args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, _, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    revert h2; split <;> exact fun h => by cases h
  | oproj i x hp =>
    simp only [evalLet] at h
    revert h; split
    · exact ofOption_ne_timeout _
    · exact fun h => by cases h
  | uproj i x hp => simp only [evalLet] at h; exact scalarAt_ne_timeout _ _ h
  | sproj n off x hp => simp only [evalLet] at h; exact scalarAt_ne_timeout _ _ h
  | pap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, _, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    revert h2; split
    · split <;> exact fun h => by cases h
    · exact fun h => by cases h
  | _ => simp at he

theorem hasDecl_false {f : Name} (h : hasDecl ds f = false) : (progP pr ds).decl? f = none := by
  simp only [hasDecl, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  exact h

theorem flatV_ne_timeout {k : Nat} {ρ : IEnv} {e : LetValue .impure}
    (he : flatV (hasDecl ds) e = true) (hk : 2 ≤ k) : evalLet (progP pr ds) k ρ e ≠ .timeout := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  cases e with
  | fap f args hp =>
    simp only [flatV, Bool.not_eq_true'] at he
    simp only [evalLet]
    intro h
    obtain ⟨vs, _, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    exact callDecl_none_ne_timeout (hasDecl_false he) k'' vs h2
  | lit _ => exact evalLet_simple_ne_timeout trivial
  | erased => exact evalLet_simple_ne_timeout trivial
  | ctor _ _ _ => exact evalLet_simple_ne_timeout trivial
  | oproj _ _ _ => exact evalLet_simple_ne_timeout trivial
  | uproj _ _ _ => exact evalLet_simple_ne_timeout trivial
  | sproj _ _ _ _ => exact evalLet_simple_ne_timeout trivial
  | pap _ _ _ => exact evalLet_simple_ne_timeout trivial
  | _ => simp [flatV] at he

/-- A flat chain runs in `letsC c + 2` levels of fuel. -/
theorem flatC_ne_timeout : ∀ (k : Nat) (ρ : IEnv) (c : Code .impure), flatC (hasDecl ds) c = true →
    letsC c + 2 ≤ k → evalCode (progP pr ds) k ρ c ≠ .timeout
  | 0, _, _, _, hk => by omega
  | k + 1, ρ, c, hf, hk => by
    cases c with
    | «let» d c2 =>
      simp only [flatC, Bool.and_eq_true] at hf
      simp only [letsC] at hk
      simp only [evalCode]
      intro h
      rcases bind_eq_timeout h with h1 | ⟨a, _, h2⟩
      · exact flatV_ne_timeout hf.1 (by omega) h1
      · exact flatC_ne_timeout k _ c2 hf.2 (by omega) h2
    | «return» x => simp only [evalCode]; exact ofOption_ne_timeout _
    | _ => simp [flatC] at hf

/-- **The values that dead-let elimination drops run in bounded fuel.** -/
theorem dropV_ne_timeout {k : Nat} {ρ : IEnv} {e : LetValue .impure}
    (he : dropOf ds e = true) (hk : maxLets ds + 4 ≤ k) :
    evalLet (progP pr ds) k ρ e ≠ .timeout := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  cases e with
  | fap f args hp =>
    simp only [dropOf, dropV] at he
    simp only [evalLet]
    intro h
    obtain ⟨vs, _, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    cases hd : (progP pr ds).decl? f with
    | none => exact callDecl_none_ne_timeout hd k'' vs h2
    | some d =>
      simp only [callDecl, hd] at h2
      have ht : totName ds f = true := he
      simp only [totName] at ht
      have hd' : ds.find? (·.name == f) = some d := hd
      rw [hd'] at ht
      simp only at ht
      revert h2
      cases hv : d.value with
      | extern _ => exact fun h => by cases h
      | code b =>
        rw [hv] at ht
        simp only at ht ⊢
        split
        · exact flatC_ne_timeout _ _ b ht
            (by have := letsC_le_maxLets hd' hv; omega)
        · exact fun h => by cases h
  | lit _ => exact evalLet_simple_ne_timeout trivial
  | erased => exact evalLet_simple_ne_timeout trivial
  | ctor _ _ _ => exact evalLet_simple_ne_timeout trivial
  | oproj _ _ _ => exact evalLet_simple_ne_timeout trivial
  | uproj _ _ _ => exact evalLet_simple_ne_timeout trivial
  | sproj _ _ _ _ => exact evalLet_simple_ne_timeout trivial
  | pap _ _ _ => exact evalLet_simple_ne_timeout trivial
  | _ => simp [dropOf, dropV] at he

/-! ## The timeout clause -/

/-- The factor of the bound: a call or jump of the target costs one level, the source at most
`dA ds` levels. -/
def dA (ds : Array (Decl .impure)) : Nat := maxLets ds + 5

/-- The timeout clause at target fuel `n`: code `c` for source fuels `N ≥ dA ds * n + letsC c`,
the other forms for `N ≥ dA ds * n`. -/
def TStmt (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ N G ρ ρ' c, dA ds * n + letsC c ≤ N → EnvD (dropOf ds) (maxLets ds) G ρ ρ' →
      (∀ x ∈ G, mentionsC x (deadC (dropOf ds) c) = false) → letsC c ≤ maxLets ds →
      evalCode (PS pr ds) N ρ c = .timeout →
      evalCode (PD pr (dropOf ds) ds) n ρ' (deadC (dropOf ds) c) = .timeout) ∧
  (∀ N G ρ ρ' e, dA ds * n ≤ N → EnvD (dropOf ds) (maxLets ds) G ρ ρ' →
      (∀ x ∈ G, mentionsV x e = false) → evalLet (PS pr ds) N ρ e = .timeout →
      evalLet (PD pr (dropOf ds) ds) n ρ' e = .timeout) ∧
  (∀ N f vs vs', dA ds * n ≤ N → VDL (dropOf ds) (maxLets ds) vs vs' →
      callDecl (PS pr ds) N f vs = .timeout → callDecl (PD pr (dropOf ds) ds) n f vs' = .timeout) ∧
  (∀ N v v' vs vs', dA ds * n ≤ N → VD (dropOf ds) (maxLets ds) v v' →
      VDL (dropOf ds) (maxLets ds) vs vs' → applyVal (PS pr ds) N v vs = .timeout →
      applyVal (PD pr (dropOf ds) ds) n v' vs' = .timeout)

theorem tstmt_zero (pr : Prims) (ds : Array (Decl .impure)) : TStmt pr ds 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => by simp [evalCode], fun _ _ _ _ _ _ _ _ _ => by simp [evalLet],
    fun _ _ _ _ _ _ _ => by simp [callDecl], fun _ _ _ _ _ _ _ _ _ => by simp [applyVal]⟩

/-- The simulation of terminating runs at the pass's criterion and bound. -/
theorem okSim (hpr : NumPrims pr) (ds : Array (Decl .impure)) (n : Nat) :
    Stmt pr (dropOf ds) (maxLets ds) ds n :=
  stmt_all hpr ds (Nat.le_refl _) n

section Succ

variable (hpr : NumPrims pr) (ds : Array (Decl .impure)) (m : Nat)
  (ih : ∀ k, k ≤ m → TStmt pr ds k)
include hpr ih

theorem tcall_succ : ∀ N f vs vs', dA ds * (m + 1) ≤ N → VDL (dropOf ds) (maxLets ds) vs vs' →
    callDecl (PS pr ds) N f vs = .timeout →
    callDecl (PD pr (dropOf ds) ds) (m + 1) f vs' = .timeout := by
  intro N f vs vs' hN hvs h
  have hA : dA ds * (m + 1) = dA ds * m + dA ds := Nat.mul_succ _ _
  have hA5 : dA ds = maxLets ds + 5 := rfl
  have hAm : m ≤ dA ds * m := Nat.le_mul_of_pos_left m (by omega)
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [callDecl] at h ⊢
  rw [decl?_deadDs]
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
      have hv' : (deadDecl (dropOf ds) d).value = .code (deadC (dropOf ds) body) := by
        simp [deadDecl, hv]
      rw [hv']
      simp only at h ⊢
      have hp : (deadDecl (dropOf ds) d).params = d.params := rfl
      rw [hp, ← LPure.VL.length hvs]
      have hlb := letsC_le_maxLets hd hv
      split at h
      · rename_i hl
        rw [if_pos hl]
        exact (ih m (Nat.le_refl _)).1 N' [] _ _ body (by omega)
          (LPure.EnvV.bindParams (ρ := []) (ρ' := [])
            (fun _ _ => by show OptD (dropOf ds) (maxLets ds) none none; exact .none) hvs)
          (fun _ h => by cases h) hlb h
      · cases h

theorem tapply_succ : ∀ N v v' vs vs', dA ds * (m + 1) ≤ N → VD (dropOf ds) (maxLets ds) v v' →
    VDL (dropOf ds) (maxLets ds) vs vs' → applyVal (PS pr ds) N v vs = .timeout →
    applyVal (PD pr (dropOf ds) ds) (m + 1) v' vs' = .timeout := by
  intro N v v' vs vs' hN hv hvs h
  have hA : dA ds * (m + 1) = dA ds * m + dA ds := Nat.mul_succ _ _
  have hA5 : dA ds = maxLets ds + 5 := rfl
  have hAm : m ≤ dA ds * m := Nat.le_mul_of_pos_left m (by omega)
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases hvs with
  | nil => simp [applyVal] at h
  | @cons a a' as as' ha has =>
    cases hv with
    | @pap f us us' us'' hus e =>
      cases e
      simp only [applyVal] at h ⊢
      rw [arity?_deadDs]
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
          · rw [(ih m (Nat.le_refl _)).2.2.1 N' _ _ _ (by omega)
              (hall.take a0) h1]; rfl
          · obtain ⟨r', e1, hr⟩ := (okSim hpr ds N').2.2.1 _ _ _ _ (hall.take a0) h1
            rcases callDecl_of_ok e1 (by omega : m ≤ N') with e2 | e2
            · rw [e2]; rfl
            · rw [e2]
              exact (ih m (Nat.le_refl _)).2.2.2 N' _ _ _ _ (by omega) hr
                (hall.drop a0) h2
    | _ => simp [applyVal] at h

theorem tlet_succ : ∀ N G ρ ρ' e, dA ds * (m + 1) ≤ N → EnvD (dropOf ds) (maxLets ds) G ρ ρ' →
    (∀ x ∈ G, mentionsV x e = false) → evalLet (PS pr ds) N ρ e = .timeout →
    evalLet (PD pr (dropOf ds) ds) (m + 1) ρ' e = .timeout := by
  intro N G ρ ρ' e hN hρ hm h
  have hA : dA ds * (m + 1) = dA ds * m + dA ds := Nat.mul_succ _ _
  have hA5 : dA ds = maxLets ds + 5 := rfl
  have hAm : m ≤ dA ds * m := Nat.le_mul_of_pos_left m (by omega)
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases e with
  | fap f args hp =>
    simp only [evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel' hρ (fun x hx => by simpa [mentionsV] using hm x hx) h1
    rw [e1]
    exact (ih m (Nat.le_refl _)).2.2.1 N' _ _ _ (by omega) hvs h2
  | fvar y args =>
    have hy : y ∉ G := fun hm' => by have := hm y hm'; simp [mentionsV] at this
    simp only [evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel' hρ (fun x hx => by
      have := hm x hx; simp only [mentionsV, Bool.or_eq_false_iff] at this; exact this.2) h1
    rw [e1]
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      simp only at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some hy ey
      show (match ρ'.find? y with
        | some v => applyVal (PD pr (dropOf ds) ds) m v vs'
        | none => .stuck) = .timeout
      rw [ey']
      exact (ih m (Nat.le_refl _)).2.2.2 N' _ _ _ _ (by omega) hv0 hvs h2
  | lit _ => exact absurd h (evalLet_simple_ne_timeout trivial)
  | erased => exact absurd h (evalLet_simple_ne_timeout trivial)
  | ctor _ _ _ => exact absurd h (evalLet_simple_ne_timeout trivial)
  | oproj _ _ _ => exact absurd h (evalLet_simple_ne_timeout trivial)
  | uproj _ _ _ => exact absurd h (evalLet_simple_ne_timeout trivial)
  | sproj _ _ _ _ => exact absurd h (evalLet_simple_ne_timeout trivial)
  | pap _ _ _ => exact absurd h (evalLet_simple_ne_timeout trivial)
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

/-- The code clause, by induction on the number of lets (a dropped let keeps the target fuel). -/
theorem tcode_succ (L : Nat) : ∀ N G ρ ρ' c, letsC c = L → dA ds * (m + 1) + letsC c ≤ N →
    EnvD (dropOf ds) (maxLets ds) G ρ ρ' →
    (∀ x ∈ G, mentionsC x (deadC (dropOf ds) c) = false) → letsC c ≤ maxLets ds →
    evalCode (PS pr ds) N ρ c = .timeout →
    evalCode (PD pr (dropOf ds) ds) (m + 1) ρ' (deadC (dropOf ds) c) = .timeout := by
  induction L using Nat.strongRecOn with
  | _ L ihL =>
  intro N G ρ ρ' c hL hN hρ hm hl h
  have hA : dA ds * (m + 1) = dA ds * m + dA ds := Nat.mul_succ _ _
  have hA5 : dA ds = maxLets ds + 5 := rfl
  have hAm : m ≤ dA ds * m := Nat.le_mul_of_pos_left m (by omega)
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have IC := (ih m (Nat.le_refl _)).1
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    have hlk : letsC (.let d k) = letsC k + 1 := rfl
    simp only [deadC] at hm ⊢
    split
    · rename_i hk
      rw [if_pos hk] at hm
      simp only [mentionsC] at hm
      simp only [evalCode]
      rcases bind_eq_timeout h with h1 | ⟨a, h1, h2⟩
      · rw [(ih m (Nat.le_refl _)).2.1 N' _ _ _ _ (by omega) hρ (first_of hm) h1]; rfl
      · obtain ⟨a', e1, ha⟩ := (okSim hpr ds N').2.1 _ _ _ _ _ hρ (first_of hm) h1
        rcases evalLet_of_ok e1 (by omega : m ≤ N') with e2 | e2
        · rw [e2]; rfl
        · rw [e2]
          exact IC N' _ _ _ _ (by omega) (hρ.cons ha) (rest_of hm) (by omega) h2
    · rename_i hk
      rw [if_neg hk] at hm
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hk
      have hm' : ∀ x ∈ d.fvarId :: G, mentionsC x (deadC (dropOf ds) k) = false := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hk.1
        · exact hm x hx
      rcases bind_eq_timeout h with h1 | ⟨a, h1, h2⟩
      · exact absurd h1 (dropV_ne_timeout hk.2 (by omega))
      · exact ihL (letsC k) (by omega) N' _ _ _ k rfl (by omega) (hρ.ghost d.fvarId a) hm'
          (by omega) h2
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    simp only [deadC, evalCode]
    simp only [deadC, mentionsC] at hm
    have hl' : letsC v + letsC k = letsC (.jp ⟨x, nm, ps, t, v⟩ k) := rfl
    exact IC N' _ _ _ _ (by omega) (hρ.cons (LPure.V.jp (G := (· ∈ G)) (fun y hy => hρ y hy)
      ⟨G, rfl, first_of hm, rfl, by omega⟩)) (rest_of hm) (by omega) h
  | jmp j as =>
    have hm' : ∀ x ∈ G, (j == x || argsMention x as) = false := by
      intro x hx; have := hm x hx; simp only [deadC, mentionsC] at this; exact this
    have hj : j ∉ G := notin_of hm'
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel' hρ (fun x hx => by
      have := hm x hx; simp only [deadC, mentionsC, Bool.or_eq_false_iff] at this; exact this.2) h1
    simp only [deadC, evalCode]
    rw [e1]
    show (match ρ'.find? j with
      | some (.jp ρ'' ps body) =>
        if ps.length == vs'.length then
          evalCode (PD pr (dropOf ds) ds) m (bindParams ρ'' ps vs') body
        else .stuck
      | _ => .stuck) = .timeout
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some hj ej
      rw [ej']
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨G0, rfl, hG0, rfl, hlb⟩ := hJ
        simp only at h2 ⊢
        split at h2
        · rename_i hl
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact IC N' _ _ _ _ (by omega) (LPure.EnvV.bindParams hE hvs) hG0 hlb h2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [deadC, deadAs, mentionsC, mentionsAs] at hm
    have hd : dsc ∉ G := notin_of hm
    have hal := rest_of hm
    have hll : letsC (.cases ⟨tn, rt, dsc, ⟨l⟩⟩) = letsAl l := rfl
    simp only [evalCode] at h
    simp only [deadC, deadAs, evalCode]
    have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
    have d2 : (Cases.mk tn rt dsc ({ toList := deadAl (dropOf ds) l } : Array _)).discr = dsc := rfl
    rw [d2, LPure.find_bind_tagOf hρ hd]
    rw [d1] at h
    revert h
    split
    · rename_i t ht
      have e : (Cases.mk tn rt dsc ({ toList := deadAl (dropOf ds) l } : Array _)).alts.toList =
          deadAl (dropOf ds) l := rfl
      have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
      rw [e, e', altForTag_dead]
      cases hc : altForTag l t with
      | none => intro h; cases h
      | some code =>
        intro h
        have := letsC_alt hc
        exact IC N' _ _ _ _ (by omega) hρ (fun x hx => mentions_alt (hal x hx) hc) (by omega) h
    · intro h; cases h
  | «return» x => simp only [evalCode] at h; exact absurd h (ofOption_ne_timeout _)
  | uset x i y k hp =>
    simp only [deadC, mentionsC] at hm
    have hx : x ∉ G := fun hm' => by have := hm x hm'; simp at this
    have hy : y ∉ G := fun hm' => by have := hm y hm'; simp at this
    have hlk : letsC (.uset x i y k hp) = letsC k := rfl
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ hx hy h1
    simp only [deadC, evalCode]
    rw [e1]
    exact IC N' _ _ _ _ (by omega) (hρ.cons hu) (rest_of hm) (by omega) h2
  | sset x i off y ty k hp =>
    simp only [deadC, mentionsC] at hm
    have hx : x ∉ G := fun hm' => by have := hm x hm'; simp at this
    have hy : y ∉ G := fun hm' => by have := hm y hm'; simp at this
    have hlk : letsC (.sset x i off y ty k hp) = letsC k := rfl
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ hx hy h1
    simp only [deadC, evalCode]
    rw [e1]
    exact IC N' _ _ _ _ (by omega) (hρ.cons hu) (rest_of hm) (by omega) h2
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
      exact ⟨fun N G ρ ρ' c => tcode_succ hpr ds m ih' (letsC c) N G ρ ρ' c rfl,
        tlet_succ hpr ds m ih', tcall_succ hpr ds m ih', tapply_succ hpr ds m ih'⟩

/-- **The timeout clause of dead-let elimination**: the entry of the source out of fuel at
`dA ds * n + maxLets ds` gives the entry of the target out of fuel at `n`. -/
theorem deadDs_timeout (hpr : NumPrims pr) {ds : Array (Decl .impure)} {n : Nat} {c : Name}
    (h : evalDecl (PS pr ds) (dA ds * n + maxLets ds) c = .timeout) :
    evalDecl (progP pr (deadDs ds)) n c = .timeout := by
  show evalDecl (PD pr (dropOf ds) ds) n c = .timeout
  unfold evalDecl at h ⊢
  rw [decl?_deadDs]
  cases hd : (PS pr ds).decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Option.map_some] at h ⊢
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      have hv' : (deadDecl (dropOf ds) d).value = .code (deadC (dropOf ds) body) := by
        simp [deadDecl, hv]
      have hp : (deadDecl (dropOf ds) d).params = d.params := rfl
      rw [hv', hp]
      simp only at h ⊢
      have hlb := letsC_le_maxLets hd hv
      split at h
      · rename_i he
        rw [if_pos he]
        exact (tstmt_all hpr ds n).1 _ [] [] [] body (by omega)
          (fun _ _ => by show OptD (dropOf ds) (maxLets ds) none none; exact .none)
          (fun _ h => by cases h) hlb h
      · cases h

/-- **Dead-let elimination preserves divergence.** -/
theorem deadDs_diverges (hpr : NumPrims pr) {ds : Array (Decl .impure)} {c : Name}
    (h : ∀ N, evalDecl (PS pr ds) N c = .timeout) :
    ∀ n, evalDecl (progP pr (deadDs ds)) n c = .timeout :=
  fun n => deadDs_timeout hpr (h _)

end Middle.M4.Dead
