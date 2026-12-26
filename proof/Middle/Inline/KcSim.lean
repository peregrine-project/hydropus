import Middle.Inline.KcRel
import Middle.M4.KnownSim

/-!
# Projection and case of a known constructor: simulation of terminating runs

For the programs `progP pr ds` with builtins on first-order values (`FOPrims`, in particular
`NumPrims` and pass B's `Nat` builtins), the translated program `progP pr (kcDs ds)` returns a
related value (`VC`) one level of fuel later: a projection of a known constructor becomes a copy
`fvar a #[]`, which the interpreter evaluates with one more level than the projection; a `cases`
of a known value is replaced by its alternative, which needs one level less. `Stmt pr B ds n`:
a terminating run of the source at fuel `n` (code, `let` value, call, application) gives a
terminating run of the target at fuel `n + 1`; `kcDs_evalDecl`: the entry.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline

open LcnfProof.Impure
open Middle.M4
open Middle.Known (argsMention find?_cons_eq find?_cons_ne)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

variable {pr : Prims} {ds : Array (Decl .impure)}

/-! ## The translated program -/

theorem kcDecl_params (d : Decl .impure) : (kcDecl d).params = d.params := rfl

theorem decl?_kcDs (f : Name) :
    (progP pr (kcDs ds)).decl? f = ((progP pr ds).decl? f).map kcDecl := by
  simp only [progP, kcDs, Array.find?_map]
  congr 1

theorem arity?_kcDs (f : Name) : (progP pr (kcDs ds)).arity? f = (progP pr ds).arity? f := by
  unfold IProg.arity?
  rw [decl?_kcDs]
  cases (progP pr ds).decl? f <;> rfl

/-! ## Alternatives -/

theorem findSome?_ctorSel_kc (K : KEnv) (t : Nat) : ∀ l : List (Alt .impure),
    (kcAl K l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (kcC K)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [kcAl, kcA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact findSome?_ctorSel_kc K t l
    | default c =>
      simp only [kcAl, kcA, List.findSome?_cons, ctorSel]
      exact findSome?_ctorSel_kc K t l

theorem findSome?_defSel_kc (K : KEnv) : ∀ l : List (Alt .impure),
    (kcAl K l).findSome? defSel = (l.findSome? defSel).map (kcC K)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [kcAl, kcA, List.findSome?_cons, defSel]
      exact findSome?_defSel_kc K l
    | default c => simp only [kcAl, kcA, List.findSome?_cons, defSel, Option.map_some]

/-- The alternative of a tag in the translated alternatives. -/
theorem altForTag_kc (K : KEnv) (l : List (Alt .impure)) (t : Nat) :
    altForTag (kcAl K l) t = (altForTag l t).map (kcC K) := by
  rw [altForTag_eq, altForTag_eq, findSome?_ctorSel_kc, findSome?_defSel_kc]
  cases l.findSome? (ctorSel t) <;> rfl

theorem casesC_ctorSel {t : Nat} : ∀ {l : List (Alt .impure)} {code : Code .impure},
    l.findSome? (ctorSel t) = some code → casesC code ≤ casesAl l
  | [], _, h => by cases h
  | a :: l, code, h => by
    simp only [List.findSome?_cons] at h
    simp only [casesAl]
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c hp =>
      simp only [ctorSel] at h
      by_cases e : (i.cidx == t) = true
      · simp only [e, ite_true] at h; cases h; simp only [casesA]; omega
      · simp only [e] at h; have := casesC_ctorSel h; omega
    | default c => simp only [ctorSel] at h; have := casesC_ctorSel h; omega

theorem casesC_defSel : ∀ {l : List (Alt .impure)} {code : Code .impure},
    l.findSome? defSel = some code → casesC code ≤ casesAl l
  | [], _, h => by cases h
  | a :: l, code, h => by
    simp only [List.findSome?_cons] at h
    simp only [casesAl]
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c hp => simp only [defSel] at h; have := casesC_defSel h; omega
    | default c => simp only [defSel] at h; cases h; simp only [casesA]; omega

theorem casesC_alt {l : List (Alt .impure)} {t : Nat} {code : Code .impure}
    (h : altForTag l t = some code) : casesC code ≤ casesAl l := by
  rw [altForTag_eq] at h
  cases e : l.findSome? (ctorSel t) with
  | some c => rw [e] at h; cases h; exact casesC_ctorSel e
  | none => rw [e] at h; exact casesC_defSel h

/-! ## Values of `let`s -/

theorem evalLet_ctor {P : IProg} {n : Nat} {ρ : IEnv} {i : CtorInfo} {args : Array (Arg .impure)}
    {hp : (.impure : Purity) = .impure} {a : IVal} (h : evalLet P n ρ (.ctor i args hp) = .ok a) :
    ∃ vs, a = .ctor i vs [] ∧ argVals ρ args = .ok vs := by
  cases n with
  | zero => simp [evalLet] at h
  | succ m =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    refine ⟨vs, ?_, h1⟩
    revert h2
    split
    · intro h2; cases h2; rfl
    · intro h2; cases h2

theorem evalLet_lit {P : IProg} {n : Nat} {ρ : IEnv} {l : LitValue} {a : IVal}
    (h : evalLet P n ρ (.lit l) = .ok a) : a = litVal l := by
  cases n with
  | zero => simp [evalLet] at h
  | succ m => simp only [evalLet] at h; cases h; rfl

abbrev PS (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr ds
abbrev PT (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr (kcDs ds)

/-- A projection in related environments (the target keeps it). -/
theorem oproj_rel {B : Nat} {P P' : IProg} {n n' : Nat} {ρ ρ' : IEnv} (hρ : VCE B ρ ρ')
    {i : Nat} {x : FVarId} {hp : (.impure : Purity) = .impure} {w : IVal}
    (h : evalLet P (n + 1) ρ (.oproj i x hp) = .ok w) :
    ∃ w', evalLet P' (n' + 1) ρ' (.oproj i x hp) = .ok w' ∧ VC B w w' := by
  simp only [evalLet] at h ⊢
  cases ex : ρ.find? x with
  | none => rw [ex] at h; cases h
  | some v =>
    rw [ex] at h
    obtain ⟨v', ex', hv⟩ := hρ.find_some id ex
    rw [ex']
    cases hv with
    | @ctor ci objs objs' sc hobjs =>
      simp only at h ⊢
      cases eg : objs[i]? with
      | none => rw [eg] at h; cases h
      | some u =>
        rw [eg] at h
        cases h
        obtain ⟨u', eg', hu⟩ := LPure.VL.get hobjs eg
        rw [eg']
        exact ⟨u', rfl, hu⟩
    | _ => cases h

/-! ## The simulation -/

/-- The simulation at source fuel `n` and target fuel `n + 1`. -/
def Stmt (pr : Prims) (B : Nat) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ ρ ρ' K c w, VCE B ρ ρ' → KInv K ρ → casesC c ≤ B → evalCode (PS pr ds) n ρ c = .ok w →
      ∃ w', evalCode (PT pr ds) (n + 1) ρ' (kcC K c) = .ok w' ∧ VC B w w') ∧
  (∀ ρ ρ' K e w, VCE B ρ ρ' → KInv K ρ → evalLet (PS pr ds) n ρ e = .ok w →
      ∃ w', evalLet (PT pr ds) (n + 1) ρ' (kcLV K e) = .ok w' ∧ VC B w w') ∧
  (∀ f vs vs' w, VCL B vs vs' → callDecl (PS pr ds) n f vs = .ok w →
      ∃ w', callDecl (PT pr ds) (n + 1) f vs' = .ok w' ∧ VC B w w') ∧
  (∀ v v' vs vs' w, VC B v v' → VCL B vs vs' → applyVal (PS pr ds) n v vs = .ok w →
      ∃ w', applyVal (PT pr ds) (n + 1) v' vs' = .ok w' ∧ VC B w w')

theorem stmt_zero (pr : Prims) (B : Nat) (ds : Array (Decl .impure)) : Stmt pr B ds 0 :=
  ⟨fun _ _ _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ _ _ h => by simp [evalLet] at h,
    fun _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩

section Succ

variable {B : Nat}
  (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr)
  (ds : Array (Decl .impure)) (hB : maxCases ds ≤ B) (n : Nat)
  (ih : ∀ m, m ≤ n → Stmt pr B ds m)
include hpr hB ih

theorem call_succ : ∀ f vs vs' w, VCL B vs vs' → callDecl (PS pr ds) (n + 1) f vs = .ok w →
    ∃ w', callDecl (PT pr ds) (n + 1 + 1) f vs' = .ok w' ∧ VC B w w' := by
  intro f vs vs' w hvs h
  simp only [callDecl] at h ⊢
  rw [decl?_kcDs]
  cases hd : (PS pr ds).decl? f with
  | none =>
    rw [hd] at h
    simp only [Option.map_none]
    simp only [progP] at h ⊢
    cases hp : pr f with
    | none => rw [hp] at h; cases h
    | some ag =>
      obtain ⟨a, g⟩ := ag
      rw [hp] at h
      simp only at h ⊢
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨hfo, hwo⟩ := hpr f a g hp _ w hg
        have e := LPure.VL.fo_eq hfo hvs
        subst e
        rw [if_pos hl, hg]
        exact ⟨_, rfl, LPure.V.fo_refl hwo⟩
      · cases h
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
      split at h
      · rename_i hl
        rw [if_pos hl]
        exact (ih n (Nat.le_refl _)).1 _ _ [] body w
          (LPure.EnvV.bindParams LPure.EnvV.nil hvs) (KInv.nil _)
          (Nat.le_trans (casesC_le_maxCases hd hv) hB) h
      · cases h

theorem apply_succ : ∀ v v' vs vs' w, VC B v v' → VCL B vs vs' →
    applyVal (PS pr ds) (n + 1) v vs = .ok w →
    ∃ w', applyVal (PT pr ds) (n + 1 + 1) v' vs' = .ok w' ∧ VC B w w' := by
  intro v v' vs vs' w hv hvs h
  cases hvs with
  | nil =>
    simp only [applyVal] at h ⊢
    cases h
    exact ⟨v', rfl, hv⟩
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
        have hall := LPure.VL.append hus (.cons ha has)
        have hl := LPure.VL.length hall
        split at h
        · rename_i hlt
          cases h
          rw [if_pos (hl ▸ hlt)]
          exact ⟨_, rfl, .pap hall rfl⟩
        · rename_i hlt
          rw [if_neg (hl ▸ hlt)]
          obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
          obtain ⟨r', e1, hr⟩ := (ih n (Nat.le_refl _)).2.2.1 _ _ _ _ (hall.take a0) h1
          obtain ⟨w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.2 _ _ _ _ _ hr (hall.drop a0) h2
          exact ⟨w', bind_eq_ok.mpr ⟨r', e1, e2⟩, hw⟩
    | _ => simp [applyVal] at h

theorem let_succ : ∀ ρ ρ' K e w, VCE B ρ ρ' → KInv K ρ →
    evalLet (PS pr ds) (n + 1) ρ e = .ok w →
    ∃ w', evalLet (PT pr ds) (n + 1 + 1) ρ' (kcLV K e) = .ok w' ∧ VC B w w' := by
  intro ρ ρ' K e w hρ hK h
  cases e with
  | lit l =>
    simp only [evalLet] at h; cases h
    exact ⟨_, by simp only [kcLV, evalLet], LPure.V.litVal l⟩
  | erased =>
    simp only [evalLet] at h; cases h
    exact ⟨_, by simp only [kcLV, evalLet], .erased⟩
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [kcLV, evalLet]
    refine ⟨.ctor i vs' [], bind_eq_ok.mpr ⟨vs', e1, ?_⟩, ?_⟩
    · rw [← LPure.VL.length hvs]
      revert h2; split
      · intro _; rfl
      · intro h2; cases h2
    · revert h2; split
      · intro h2; cases h2; exact .ctor hvs
      · intro h2; cases h2
  | oproj i x hp =>
    simp only [kcLV]
    cases hk : lookupK K x with
    | none => exact oproj_rel hρ h
    | some kv =>
      cases kv with
      | tag t => exact oproj_rel hρ h
      | ctor ci args =>
        simp only
        obtain ⟨vs, sc, ex, hargs⟩ := hK x _ (lookupK_mem hk)
        have hw : vs[i]? = some w := by
          simp only [evalLet, ex] at h
          exact ofOption_eq_ok h
        cases hai : args[i]? with
        | none => exact oproj_rel hρ h
        | some a =>
          obtain ⟨v, hav, hvi⟩ := argVals_get hargs hai
          rw [hw] at hvi
          cases hvi
          cases a with
          | fvar y =>
            simp only [argVal] at hav
            have ey := ofOption_eq_ok hav
            obtain ⟨w', ey', hw'⟩ := hρ.find_some id ey
            refine ⟨w', ?_, hw'⟩
            simp only [evalLet]
            show (do let vs ← argVals ρ' #[]; match ρ'.find? y with
              | some v => applyVal (PT pr ds) (n + 1) v vs
              | none => .stuck) = _
            rw [ey']
            rfl
          | erased =>
            simp only [argVal] at hav; cases hav
            exact ⟨_, by simp only [evalLet], .erased⟩
          | type _ hp' =>
            simp only [argVal] at hav; cases hav
            exact ⟨_, by simp only [evalLet], .erased⟩
  | uproj i x hp =>
    simp only [evalLet] at h
    simp only [kcLV, evalLet]
    exact LPure.scalarAt_rel hρ id h
  | sproj m off x hp =>
    simp only [evalLet] at h
    simp only [kcLV, evalLet]
    exact LPure.scalarAt_rel hρ id h
  | fap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    obtain ⟨w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.1 _ _ _ _ hvs h2
    simp only [kcLV, evalLet]
    exact ⟨w', bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  | pap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [kcLV, evalLet]
    rw [arity?_kcDs]
    cases har : (PS pr ds).arity? f with
    | none => rw [har] at h2; cases h2
    | some a0 =>
      rw [har] at h2
      simp only at h2
      by_cases hlt : vs.length < a0
      · rw [if_pos hlt] at h2
        cases h2
        refine ⟨.pap f vs', bind_eq_ok.mpr ⟨vs', e1, ?_⟩, .pap hvs rfl⟩
        simp only
        rw [if_pos (by rwa [← LPure.VL.length hvs])]
      · rw [if_neg hlt] at h2; cases h2
  | fvar y args =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      simp only at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some id ey
      obtain ⟨w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.2 _ _ _ _ _ hv0 hvs h2
      simp only [kcLV, evalLet]
      exact ⟨w', bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩, hw⟩
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem code_succ : ∀ ρ ρ' K c w, VCE B ρ ρ' → KInv K ρ → casesC c ≤ B →
    evalCode (PS pr ds) (n + 1) ρ c = .ok w →
    ∃ w', evalCode (PT pr ds) (n + 1 + 1) ρ' (kcC K c) = .ok w' ∧ VC B w w' := by
  intro ρ ρ' K c w hρ hK hc h
  have IC := (ih n (Nat.le_refl _)).1
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨a', e1, ha⟩ := (ih n (Nat.le_refl _)).2.1 _ _ _ _ _ hρ hK h1
    have hK' := hK.extendK d.fvarId d.value a
      (fun i args hp e => by rw [e] at h1; exact evalLet_ctor h1)
      (fun l e => by rw [e] at h1; exact evalLet_lit h1)
    obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ (hρ.cons ha) hK' (by simpa only [casesC] using hc) h2
    refine ⟨w', ?_, hw⟩
    simp only [kcC, evalCode]
    exact bind_eq_ok.mpr ⟨a', e1, e2⟩
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    simp only [kcC, evalCode]
    have hc' : casesC v + casesC k ≤ B := by simpa only [casesC] using hc
    exact IC _ _ _ _ _ (hρ.cons (VC.jp hρ hK (by omega))) (hK.kill _ _) (by omega) h
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [kcC, evalCode]
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some id ej
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨hG1, K0, hK0, rfl, hb⟩ := hJ
        have hE : VCE B env env' := fun x _ => hE x (hG1 x)
        simp only at h2
        split at h2
        · rename_i hl
          obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ (LPure.EnvV.bindParams hE hvs)
            (hK0.killAll ps vs) hb h2
          refine ⟨w', bind_eq_ok.mpr ⟨vs', e1, ?_⟩, hw⟩
          simp only [ej']
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact e2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    have hcl : casesAl l + 1 ≤ B := by simpa only [casesC, casesAs] using hc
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
        obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ hρ hK
          (Nat.le_trans (casesC_alt hc') (by omega)) h
        refine ⟨w', ?_, hw⟩
        simp only [kcC, hk]
        rw [altForTag_kc, hc']
        exact LcnfProof.Impure.evalCode_mono e2 (Nat.le_succ _)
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
          exact IC _ _ _ _ _ hρ hK (Nat.le_trans (casesC_alt hc') (by omega)) h
      · intro h; cases h
  | «return» x =>
    simp only [evalCode] at h ⊢
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      cases h
      obtain ⟨v', ex', hv⟩ := hρ.find_some id ex
      simp only [kcC, evalCode, ex']
      exact ⟨v', rfl, hv⟩
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ hρ₁ (hK.kill x u) (by simpa only [casesC] using hc) h2
    simp only [kcC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨ρ₁', e1, e2⟩, hw⟩
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ hρ₁ (hK.kill x u) (by simpa only [casesC] using hc) h2
    simp only [kcC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨ρ₁', e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

end Succ

theorem stmt_allF {B : Nat}
    (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr)
    (ds : Array (Decl .impure)) (hB : maxCases ds ≤ B) : ∀ n, Stmt pr B ds n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact stmt_zero pr B ds
    | succ n =>
      have ih' : ∀ m, m ≤ n → Stmt pr B ds m := fun m hm => ih m (Nat.lt_succ_of_le hm)
      exact ⟨code_succ hpr ds hB n ih', let_succ hpr ds hB n ih', call_succ hpr ds hB n ih',
        apply_succ hpr ds hB n ih'⟩

/-- **Projection and case of known constructors preserve the result of the entry**: if the entry
`c` of the source program returns `w` at fuel `n`, the entry of the translated program returns a
related value at fuel `n + 1`. -/
theorem kcDs_evalDeclF (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr)
    {ds : Array (Decl .impure)} {n : Nat} {c : Name} {w : IVal}
    (h : evalDecl (PS pr ds) n c = .ok w) :
    ∃ w', evalDecl (PT pr ds) (n + 1) c = .ok w' ∧ VC (maxCases ds) w w' := by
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
      split at h
      · rename_i he
        rw [if_pos he]
        exact (stmt_allF hpr ds (Nat.le_refl _) n).1 _ _ [] body w LPure.EnvV.nil (KInv.nil _)
          (casesC_le_maxCases hd hv) h
      · rename_i he
        rw [if_neg he]
        cases h
        exact ⟨_, rfl, .pap .nil rfl⟩

theorem kcDs_evalDecl (hpr : NumPrims pr) {ds : Array (Decl .impure)} {n : Nat} {c : Name}
    {w : IVal} (h : evalDecl (PS pr ds) n c = .ok w) :
    ∃ w', evalDecl (PT pr ds) (n + 1) c = .ok w' ∧ VC (maxCases ds) w w' :=
  kcDs_evalDeclF (Middle.MachineFrag.NumPrims.fo hpr _) h

end Middle.Inline
