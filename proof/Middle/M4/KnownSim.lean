import Middle.Known.Val
import Middle.M4.Prims
import Middle.MachineFrag.FOPrims

/-!
# Known-function calls with builtins: simulation

The simulation of the pass `knownDs` for the programs `progP pr ds` with
builtins `pr` that read and return numbers (`NumPrims`), in particular pass B's programs with
`Nat` builtins (`progP natPrimsB ds = LcnfProof.PassB.N.progOfDecls ds`). The translation
`knownDs` uses the arities of the declarations (`arOf`): a partial application of a
builtin is never turned into a call. A builtin call of the source (`callDecl` of a name without
declaration) is the same builtin call on the same numbers in the target.

`knownDs_evalDecl`: the entry of `progP pr ds` and the entry of `progP pr (knownDs ds)` return
related values (`VR (arOf ds)`, the identity on numbers).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Known

open Middle.Known Middle.M4

open LcnfProof.Impure

variable {pr : Prims} {ds : Array (Decl .impure)}

/-! ## The translated program -/

theorem knownDecl_name (ar : Name → Option Nat) (d : Decl .impure) :
    (knownDecl ar d).name = d.name := rfl

theorem knownDecl_params (ar : Name → Option Nat) (d : Decl .impure) :
    (knownDecl ar d).params = d.params := rfl

theorem decl?_knownDs (f : Name) :
    (progP pr (knownDs ds)).decl? f =
      ((progP pr ds).decl? f).map (knownDecl (arOf ds)) := by
  simp only [progP, knownDs, Array.find?_map]
  congr 1

theorem arity?_knownDs (f : Name) :
    (progP pr (knownDs ds)).arity? f =
      (progP pr ds).arity? f := by
  unfold IProg.arity?
  rw [decl?_knownDs]
  cases (progP pr ds).decl? f <;> rfl

theorem lookupK_mem {K : KEnv} {y : FVarId} {f : Name} {zs : Array (Arg .impure)}
    (h : lookupK K y = some (f, zs)) : (y, f, zs) ∈ K := by
  unfold lookupK at h
  obtain ⟨e, he, he2⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some he
  have h2 := List.find?_some he
  simp only [beq_iff_eq] at h2
  obtain ⟨y', f', zs'⟩ := e
  simp only [Prod.mk.injEq] at h2 he2
  obtain ⟨rfl, rfl⟩ := he2
  subst h2
  exact h1

/-! ## Values -/

/-- The selection of `altForTag` by tag. -/
def ctorSel (t : Nat) : Alt .impure → Option (Code .impure)
  | .ctorAlt i code _ => if i.cidx == t then some code else none
  | _ => none

/-- The selection of `altForTag` of the default alternative. -/
def defSel : Alt .impure → Option (Code .impure)
  | .default code => some code
  | _ => none

theorem altForTag_eq (l : List (Alt .impure)) (t : Nat) :
    altForTag l t = (l.findSome? (ctorSel t)).orElse (fun _ => l.findSome? defSel) := rfl

theorem findSome?_ctorSel (ar : Name → Option Nat) (K : KEnv) (t : Nat) :
    ∀ l : List (Alt .impure),
      (knownAl ar K l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (knownC ar K)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [knownAl, knownA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact findSome?_ctorSel ar K t l
    | default c =>
      simp only [knownAl, knownA, List.findSome?_cons, ctorSel]
      exact findSome?_ctorSel ar K t l

theorem findSome?_defSel (ar : Name → Option Nat) (K : KEnv) :
    ∀ l : List (Alt .impure),
      (knownAl ar K l).findSome? defSel = (l.findSome? defSel).map (knownC ar K)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [knownAl, knownA, List.findSome?_cons, defSel]
      exact findSome?_defSel ar K l
    | default c => simp only [knownAl, knownA, List.findSome?_cons, defSel, Option.map_some]

/-- The alternative of a tag in the translated alternatives. -/
theorem altForTag_known (ar : Name → Option Nat) (K : KEnv) (l : List (Alt .impure)) (t : Nat) :
    altForTag (knownAl ar K l) t = (altForTag l t).map (knownC ar K) := by
  rw [altForTag_eq, altForTag_eq, findSome?_ctorSel, findSome?_defSel]
  cases l.findSome? (ctorSel t) <;> rfl

/-! ## Steps of the interpreter -/

abbrev PS (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr ds
abbrev PT (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr (knownDs ds)

theorem evalLet_pap {P : IProg} {n : Nat} {ρ : IEnv} {f : Name} {zs : Array (Arg .impure)}
    {hp : (.impure : Purity) = .impure} {a : IVal} (h : evalLet P n ρ (.pap f zs hp) = .ok a) :
    ∃ us, a = .pap f us ∧ argVals ρ zs = .ok us := by
  cases n with
  | zero => simp [evalLet] at h
  | succ m =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    refine ⟨vs, ?_, h1⟩
    revert h2
    split
    · split
      · intro h2; cases h2; rfl
      · intro h2; cases h2
    · intro h2; cases h2

/-- A saturating application of a partial application is a call. -/
theorem applyVal_sat {P : IProg} {m : Nat} {f : Name} {us vs : List IVal} {w : IVal}
    (h : applyVal P (m + 1) (.pap f us) vs = .ok w) (hvs : vs ≠ [])
    (har : P.arity? f = some (us.length + vs.length)) : callDecl P m f (us ++ vs) = .ok w := by
  obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hvs
  simp only [applyVal, har] at h
  rw [if_neg (by simp)] at h
  obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
  have e1 : (us ++ v :: vs).take (us.length + (v :: vs).length) = us ++ v :: vs := by
    apply List.take_of_length_le; simp
  have e2 : (us ++ v :: vs).drop (us.length + (v :: vs).length) = [] := by
    apply List.drop_of_length_le; simp
  rw [e1] at h1
  rw [e2] at h2
  cases m with
  | zero => simp [applyVal] at h2
  | succ m' =>
    simp only [applyVal] at h2
    cases h2
    exact h1

/-! ## The simulation -/

/-- The simulation at fuel `n`. -/
def Stmt (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ ρ ρ' K c w, VRE (arOf ds) ρ ρ' → Inv K ρ → evalCode (PS pr ds) n ρ c = .ok w →
      ∃ w', evalCode (PT pr ds) n ρ' (knownC (arOf ds) K c) = .ok w' ∧ VR (arOf ds) w w') ∧
  (∀ ρ ρ' K e w, VRE (arOf ds) ρ ρ' → Inv K ρ → evalLet (PS pr ds) n ρ e = .ok w →
      ∃ w', evalLet (PT pr ds) n ρ' (knownLV (arOf ds) K e) = .ok w' ∧ VR (arOf ds) w w') ∧
  (∀ f vs vs' w, VRL (arOf ds) vs vs' → callDecl (PS pr ds) n f vs = .ok w →
      ∃ w', callDecl (PT pr ds) n f vs' = .ok w' ∧ VR (arOf ds) w w') ∧
  (∀ v v' vs vs' w, VR (arOf ds) v v' → VRL (arOf ds) vs vs' → applyVal (PS pr ds) n v vs = .ok w →
      ∃ w', applyVal (PT pr ds) n v' vs' = .ok w' ∧ VR (arOf ds) w w')

theorem stmt_zero (pr : Prims) (ds : Array (Decl .impure)) : Stmt pr ds 0 :=
  ⟨fun _ _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ _ _ h => by simp [evalLet] at h,
    fun _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩

section Succ

variable (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr) (ds : Array (Decl .impure)) (n : Nat) (ih : ∀ m, m ≤ n → Stmt pr ds m)
include hpr ih

theorem call_succ : ∀ f vs vs' w, VRL (arOf ds) vs vs' → callDecl (PS pr ds) (n + 1) f vs = .ok w →
    ∃ w', callDecl (PT pr ds) (n + 1) f vs' = .ok w' ∧ VR (arOf ds) w w' := by
  intro f vs vs' w hvs h
  simp only [callDecl] at h ⊢
  rw [decl?_knownDs]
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
      have hv' : (knownDecl (arOf ds) d).value = .code (knownC (arOf ds) [] body) := by
        simp [knownDecl, hv]
      rw [hv']
      simp only at h ⊢
      rw [knownDecl_params, ← LPure.VL.length hvs]
      split at h
      · rename_i hl
        rw [if_pos hl]
        obtain ⟨w', e, hw⟩ := (ih n (Nat.le_refl _)).1 _ _ [] body w
          (LPure.EnvV.bindParams LPure.EnvV.nil hvs) (Inv.nil _) h
        exact ⟨w', e, hw⟩
      · cases h

theorem apply_succ : ∀ v v' vs vs' w, VR (arOf ds) v v' → VRL (arOf ds) vs vs' →
    applyVal (PS pr ds) (n + 1) v vs = .ok w →
    ∃ w', applyVal (PT pr ds) (n + 1) v' vs' = .ok w' ∧ VR (arOf ds) w w' := by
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
      rw [arity?_knownDs]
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

theorem let_succ : ∀ ρ ρ' K e w, VRE (arOf ds) ρ ρ' → Inv K ρ →
    evalLet (PS pr ds) (n + 1) ρ e = .ok w →
    ∃ w', evalLet (PT pr ds) (n + 1) ρ' (knownLV (arOf ds) K e) = .ok w' ∧ VR (arOf ds) w w' := by
  intro ρ ρ' K e w hρ hK h
  cases e with
  | lit l =>
    simp only [evalLet] at h; cases h
    exact ⟨_, by simp only [knownLV, evalLet], LPure.V.litVal l⟩
  | erased =>
    simp only [evalLet] at h; cases h
    exact ⟨_, by simp only [knownLV, evalLet], .erased⟩
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [knownLV, evalLet]
    refine ⟨.ctor i vs' [], bind_eq_ok.mpr ⟨vs', e1, ?_⟩, ?_⟩
    · rw [← LPure.VL.length hvs]
      revert h2; split
      · intro _; rfl
      · intro h2; cases h2
    · revert h2; split
      · intro h2; cases h2; exact .ctor hvs
      · intro h2; cases h2
  | oproj i x hp =>
    simp only [evalLet] at h
    simp only [knownLV, evalLet]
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
  | uproj i x hp =>
    simp only [evalLet] at h
    simp only [knownLV, evalLet]
    exact LPure.scalarAt_rel hρ id h
  | sproj m off x hp =>
    simp only [evalLet] at h
    simp only [knownLV, evalLet]
    exact LPure.scalarAt_rel hρ id h
  | fap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    obtain ⟨w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.1 _ _ _ _ hvs h2
    simp only [knownLV, evalLet]
    exact ⟨w', bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  | pap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [knownLV, evalLet]
    rw [arity?_knownDs]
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
      have dflt : ∃ w', evalLet (PT pr ds) (n + 1) ρ' (.fvar y args) = .ok w' ∧ VR (arOf ds) w w' := by
        obtain ⟨w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.2 _ _ _ _ _ hv0 hvs h2
        refine ⟨w', ?_, hw⟩
        simp only [evalLet]
        exact bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩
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
          cases n with
          | zero => simp [applyVal] at h2
          | succ m =>
            have har' : (PS pr ds).arity? f = some (us.length + vs.length) := by
              rw [hul, hvl]; exact progP_arity_of har
            have hc := applyVal_sat h2 hne har'
            obtain ⟨us', ezs, hus⟩ := LPure.argVals_rel₀ hρ hzs
            obtain ⟨w', e2, hw⟩ := (ih m (Nat.le_succ _)).2.2.1 _ _ _ _ (hus.append hvs) hc
            refine ⟨w', ?_, hw⟩
            simp only [evalLet]
            exact bind_eq_ok.mpr ⟨us' ++ vs', argVals_append ezs e1,
              LcnfProof.Impure.callDecl_mono e2 (Nat.le_succ _)⟩
        · exact dflt
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem code_succ : ∀ ρ ρ' K c w, VRE (arOf ds) ρ ρ' → Inv K ρ →
    evalCode (PS pr ds) (n + 1) ρ c = .ok w →
    ∃ w', evalCode (PT pr ds) (n + 1) ρ' (knownC (arOf ds) K c) = .ok w' ∧ VR (arOf ds) w w' := by
  intro ρ ρ' K c w hρ hK h
  have IC := (ih n (Nat.le_refl _)).1
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨a', e1, ha⟩ := (ih n (Nat.le_refl _)).2.1 _ _ _ _ _ hρ hK h1
    have hK' := hK.extendK d.fvarId d.value a (fun f zs hp e => by
      rw [e] at h1; exact evalLet_pap h1)
    obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ (hρ.cons ha) hK' h2
    refine ⟨w', ?_, hw⟩
    simp only [knownC, evalCode]
    exact bind_eq_ok.mpr ⟨a', e1, e2⟩
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    simp only [knownC, evalCode]
    exact IC _ _ _ _ _ (hρ.cons (VR.jp hρ hK)) (hK.kill _ _) h
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [knownC, evalCode]
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some id ej
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨hG1, K0, hK0, rfl⟩ := hJ
        have hE : VRE (arOf ds) env env' := fun x _ => hE x (hG1 x)
        simp only at h2
        split at h2
        · rename_i hl
          obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ (LPure.EnvV.bindParams hE hvs) (hK0.killAll ps vs) h2
          refine ⟨w', bind_eq_ok.mpr ⟨vs', e1, ?_⟩, hw⟩
          simp only [ej']
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact e2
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
      | some code => intro h; exact IC _ _ _ _ _ hρ hK h
    · intro h; cases h
  | «return» x =>
    simp only [evalCode] at h ⊢
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      cases h
      obtain ⟨v', ex', hv⟩ := hρ.find_some id ex
      simp only [knownC, evalCode, ex']
      exact ⟨v', rfl, hv⟩
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ hρ₁ (hK.kill x u) h2
    simp only [knownC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨ρ₁', e1, e2⟩, hw⟩
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ hρ₁ (hK.kill x u) h2
    simp only [knownC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨ρ₁', e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

end Succ

theorem stmt_allF (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr) (ds : Array (Decl .impure)) :
    ∀ n, Stmt pr ds n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact stmt_zero pr ds
    | succ n =>
      have ih' : ∀ m, m ≤ n → Stmt pr ds m := fun m hm => ih m (Nat.lt_succ_of_le hm)
      exact ⟨code_succ hpr ds n ih', let_succ hpr ds n ih', call_succ hpr ds n ih', apply_succ hpr ds n ih'⟩

theorem stmt_all (hpr : NumPrims pr) (ds : Array (Decl .impure)) : ∀ n, Stmt pr ds n :=
  stmt_allF (Middle.MachineFrag.NumPrims.fo hpr _) ds

/-- **Known-function calls preserve the result of the entry**: if the entry `c` of the source
program returns `w` at fuel `n`, the entry of the translated program returns a related value at
the same fuel. -/
theorem knownDs_evalDeclF (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr) {ds : Array (Decl .impure)} {n : Nat}
    {c : Name}
    {w : IVal} (h : evalDecl (PS pr ds) n c = .ok w) :
    ∃ w', evalDecl (PT pr ds) n c = .ok w' ∧ VR (arOf ds) w w' := by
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
        exact (stmt_allF hpr ds n).1 _ _ [] body w LPure.EnvV.nil (Inv.nil _) h
      · rename_i he
        rw [if_neg he]
        cases h
        exact ⟨_, rfl, .pap .nil rfl⟩

theorem knownDs_evalDecl (hpr : NumPrims pr) {ds : Array (Decl .impure)} {n : Nat} {c : Name}
    {w : IVal} (h : evalDecl (PS pr ds) n c = .ok w) :
    ∃ w', evalDecl (PT pr ds) n c = .ok w' ∧ VR (arOf ds) w w' :=
  knownDs_evalDeclF (Middle.MachineFrag.NumPrims.fo hpr _) h

end Middle.M4.Known
