import Middle.Uncurry.Dead
import Middle.M4.KnownSim
import Middle.LPure.Rel

/-!
# Dead-let elimination with builtins: simulation

The simulation of dead-let elimination for the programs `progP pr ds` with builtins `pr`
that read and return numbers (`NumPrims`), for every drop criterion `dr` (`deadC dr`). The
relations: `EnvD dr B G ρ ρ'` (the environments agree up to `VD dr` outside the ghost list `G` of
dropped variables), `VD dr` (values equal except that the body of a join point is translated by
`deadC dr`). A builtin call of the source is the same builtin call on the same numbers in the
target. `deadDr_evalDecl`: the entry of the translated program returns a related
value at the same fuel; `deadDs_evalDecl`: the pass's criterion `dropOf ds`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Dead

open Middle.Dead
open Middle.M4

open LcnfProof.Impure
open Middle.Known (argsMention find?_cons_eq find?_cons_ne argVals_length)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

/-- The invariant of a join point of the dead-let pass: the ghost set is a list of variables that
the translated body does not mention, the body is translated by `deadC dr`, and it has at most
`B` lets (the bound of the divergence clause, `Middle/M4/DeadDiv.lean`). -/
def JD (dr : LetValue .impure → Bool) (B : Nat) : LPure.JInv := fun G _ _ _ body body' =>
  ∃ L : List FVarId, G = (· ∈ L) ∧ (∀ x ∈ L, mentionsC x (deadC dr body) = false) ∧
    body' = deadC dr body ∧ letsC body ≤ B

/-- The value relation of the dead-let pass: `LPure.V` with the same arguments of partial
applications and the invariant `JD dr`. -/
abbrev VD (dr : LetValue .impure → Bool) (B : Nat) : IVal → IVal → Prop :=
  LPure.V LPure.eqP (JD dr B)
abbrev VDL (dr : LetValue .impure → Bool) (B : Nat) : List IVal → List IVal → Prop :=
  LPure.VL LPure.eqP (JD dr B)
abbrev OptD (dr : LetValue .impure → Bool) (B : Nat) : Option IVal → Option IVal → Prop :=
  LPure.OptV LPure.eqP (JD dr B)

variable {dr : LetValue .impure → Bool} {B : Nat}

/-- The environments agree outside the ghost list `G`. -/
abbrev EnvD (dr : LetValue .impure → Bool) (B : Nat) (G : List FVarId) (ρ ρ' : IEnv) : Prop :=
  LPure.EnvV LPure.eqP (JD dr B) (· ∈ G) ρ ρ'

theorem EnvD.ghost {G : List FVarId} {ρ ρ' : IEnv} (h : EnvD dr B G ρ ρ') (x : FVarId) (v : IVal) :
    EnvD dr B (x :: G) ((x, v) :: ρ) ρ' :=
  LPure.EnvV.ghost h List.mem_cons_self (fun _ hy hm => hy (List.mem_cons_of_mem _ hm)) v

theorem argVals_rel' {G : List FVarId} {ρ ρ' : IEnv} (hρ : EnvD dr B G ρ ρ') {args : Array (Arg .impure)}
    (hm : ∀ x ∈ G, argsMention x args = false) {vs : List IVal}
    (h : argVals ρ args = .ok vs) : ∃ vs', argVals ρ' args = .ok vs' ∧ VDL dr B vs vs' :=
  LPure.argVals_rel hρ hm h

/-! ## The translated program -/

abbrev PS (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr ds
abbrev PD (pr : Prims) (dr : LetValue .impure → Bool) (ds : Array (Decl .impure)) : IProg :=
  progP pr (ds.map (deadDecl dr))

variable {pr : Prims} {ds : Array (Decl .impure)}

theorem decl?_deadDs (f : Name) :
    (PD pr dr ds).decl? f = ((PS pr ds).decl? f).map (deadDecl dr) := by
  simp only [progP, Array.find?_map]
  congr 1

theorem arity?_deadDs (f : Name) : (PD pr dr ds).arity? f = (PS pr ds).arity? f := by
  unfold IProg.arity?
  rw [decl?_deadDs]
  cases (PS pr ds).decl? f <;> rfl


/-! ## Alternatives -/

theorem findSome?_ctorSel_dead (t : Nat) : ∀ l : List (Alt .impure),
    (deadAl dr l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (deadC dr)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [deadAl, deadA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact findSome?_ctorSel_dead t l
    | default c =>
      simp only [deadAl, deadA, List.findSome?_cons, ctorSel]
      exact findSome?_ctorSel_dead t l

theorem findSome?_defSel_dead : ∀ l : List (Alt .impure),
    (deadAl dr l).findSome? defSel = (l.findSome? defSel).map (deadC dr)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [deadAl, deadA, List.findSome?_cons, defSel]
      exact findSome?_defSel_dead l
    | default c => simp only [deadAl, deadA, List.findSome?_cons, defSel, Option.map_some]

theorem altForTag_dead (l : List (Alt .impure)) (t : Nat) :
    altForTag (deadAl dr l) t = (altForTag l t).map (deadC dr) := by
  rw [altForTag_eq, altForTag_eq, findSome?_ctorSel_dead, findSome?_defSel_dead]
  cases l.findSome? (ctorSel t) <;> rfl

theorem mentions_ctorSel {x : FVarId} {t : Nat} : ∀ {l : List (Alt .impure)} {code : Code .impure},
    mentionsAl x (deadAl dr l) = false → l.findSome? (ctorSel t) = some code →
    mentionsC x (deadC dr code) = false
  | [], _, _, h => by simp at h
  | a :: l, code, hm, h => by
    simp only [deadAl, mentionsAl, Bool.or_eq_false_iff] at hm
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c hp =>
      simp only [List.findSome?_cons, ctorSel] at h
      by_cases e : (i.cidx == t) = true
      · simp only [e, if_true] at h; cases h
        simpa [deadA, mentionsA] using hm.1
      · simp only [e] at h; exact mentions_ctorSel hm.2 h
    | default c =>
      simp only [List.findSome?_cons, ctorSel] at h
      exact mentions_ctorSel hm.2 h

theorem mentions_defSel {x : FVarId} : ∀ {l : List (Alt .impure)} {code : Code .impure},
    mentionsAl x (deadAl dr l) = false → l.findSome? defSel = some code →
    mentionsC x (deadC dr code) = false
  | [], _, _, h => by simp at h
  | a :: l, code, hm, h => by
    simp only [deadAl, mentionsAl, Bool.or_eq_false_iff] at hm
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c hp =>
      simp only [List.findSome?_cons, defSel] at h
      exact mentions_defSel hm.2 h
    | default c =>
      simp only [List.findSome?_cons, defSel, Option.some.injEq] at h
      subst h
      simpa [deadA, mentionsA] using hm.1

theorem mentions_alt {x : FVarId} {l : List (Alt .impure)} {t : Nat} {code : Code .impure}
    (hm : mentionsAl x (deadAl dr l) = false) (h : altForTag l t = some code) :
    mentionsC x (deadC dr code) = false := by
  rw [altForTag_eq] at h
  cases e : l.findSome? (ctorSel t) with
  | some c => rw [e] at h; cases h; exact mentions_ctorSel hm e
  | none => rw [e] at h; exact mentions_defSel hm h

/-! ## Steps -/

theorem notin_of {G : List FVarId} {y : FVarId} {g : FVarId → Bool}
    (h : ∀ x ∈ G, ((y == x) || g x) = false) :
    y ∉ G := fun hm => by
  have := h y hm
  simp at this

theorem rest_of {G : List FVarId} {f : FVarId → Bool} {g : FVarId → Bool}
    (h : ∀ x ∈ G, (f x || g x) = false) : ∀ x ∈ G, g x = false := fun x hx => by
  have := h x hx; simp only [Bool.or_eq_false_iff] at this; exact this.2

theorem first_of {G : List FVarId} {f : FVarId → Bool} {g : FVarId → Bool}
    (h : ∀ x ∈ G, (f x || g x) = false) : ∀ x ∈ G, f x = false := fun x hx => by
  have := h x hx; simp only [Bool.or_eq_false_iff] at this; exact this.1

theorem letsC_ctorSel {t : Nat} : ∀ {l : List (Alt .impure)} {code : Code .impure},
    l.findSome? (ctorSel t) = some code → letsC code ≤ letsAl l
  | [], _, h => by cases h
  | a :: l, code, h => by
    simp only [List.findSome?_cons] at h
    simp only [letsAl]
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c hp =>
      simp only [ctorSel] at h
      by_cases e : (i.cidx == t) = true
      · simp only [e, ite_true] at h; cases h; simp only [letsA]; omega
      · simp only [e] at h; have := letsC_ctorSel h; omega
    | default c => simp only [ctorSel] at h; have := letsC_ctorSel h; omega

theorem letsC_defSel : ∀ {l : List (Alt .impure)} {code : Code .impure},
    l.findSome? defSel = some code → letsC code ≤ letsAl l
  | [], _, h => by cases h
  | a :: l, code, h => by
    simp only [List.findSome?_cons] at h
    simp only [letsAl]
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c hp => simp only [defSel] at h; have := letsC_defSel h; omega
    | default c => simp only [defSel] at h; cases h; simp only [letsA]; omega

theorem letsC_alt {l : List (Alt .impure)} {t : Nat} {code : Code .impure}
    (h : altForTag l t = some code) : letsC code ≤ letsAl l := by
  rw [altForTag_eq] at h
  cases e : l.findSome? (ctorSel t) with
  | some c => rw [e] at h; cases h; exact letsC_ctorSel e
  | none => rw [e] at h; exact letsC_defSel h

/-! ## The simulation -/

def Stmt (pr : Prims) (dr : LetValue .impure → Bool) (B : Nat) (ds : Array (Decl .impure)) (n : Nat) :
    Prop :=
  (∀ G ρ ρ' c w, EnvD dr B G ρ ρ' → (∀ x ∈ G, mentionsC x (deadC dr c) = false) → letsC c ≤ B →
      evalCode (PS pr ds) n ρ c = .ok w →
      ∃ w', evalCode (PD pr dr ds) n ρ' (deadC dr c) = .ok w' ∧ VD dr B w w') ∧
  (∀ G ρ ρ' e w, EnvD dr B G ρ ρ' → (∀ x ∈ G, mentionsV x e = false) →
      evalLet (PS pr ds) n ρ e = .ok w →
      ∃ w', evalLet (PD pr dr ds) n ρ' e = .ok w' ∧ VD dr B w w') ∧
  (∀ f vs vs' w, VDL dr B vs vs' → callDecl (PS pr ds) n f vs = .ok w →
      ∃ w', callDecl (PD pr dr ds) n f vs' = .ok w' ∧ VD dr B w w') ∧
  (∀ v v' vs vs' w, VD dr B v v' → VDL dr B vs vs' → applyVal (PS pr ds) n v vs = .ok w →
      ∃ w', applyVal (PD pr dr ds) n v' vs' = .ok w' ∧ VD dr B w w')

theorem stmt_zero (pr : Prims) (dr : LetValue .impure → Bool) (B : Nat) (ds : Array (Decl .impure)) :
    Stmt pr dr B ds 0 :=
  ⟨fun _ _ _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ _ _ h => by simp [evalLet] at h,
    fun _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩

section Succ

variable (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr) (ds : Array (Decl .impure))
  (hB : maxLets ds ≤ B) (n : Nat)
  (ih : ∀ m, m ≤ n → Stmt pr dr B ds m)
include hpr hB ih

theorem call_succ : ∀ f vs vs' w, VDL dr B vs vs' → callDecl (PS pr ds) (n + 1) f vs = .ok w →
    ∃ w', callDecl (PD pr dr ds) (n + 1) f vs' = .ok w' ∧ VD dr B w w' := by
  intro f vs vs' w hvs h
  simp only [callDecl] at h ⊢
  rw [decl?_deadDs]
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
      have hv' : (deadDecl dr d).value = .code (deadC dr body) := by simp [deadDecl, hv]
      rw [hv']
      simp only at h ⊢
      have hp : (deadDecl dr d).params = d.params := rfl
      rw [hp, ← LPure.VL.length hvs]
      split at h
      · rename_i hl
        rw [if_pos hl]
        exact (ih n (Nat.le_refl _)).1 [] _ _ body w
          (LPure.EnvV.bindParams (ρ := []) (ρ' := []) (fun _ _ => by show OptD dr B none none; exact .none) hvs)
          (fun _ h => by cases h) (Nat.le_trans (letsC_le_maxLets hd hv) hB) h
      · cases h

theorem apply_succ : ∀ v v' vs vs' w, VD dr B v v' → VDL dr B vs vs' →
    applyVal (PS pr ds) (n + 1) v vs = .ok w →
    ∃ w', applyVal (PD pr dr ds) (n + 1) v' vs' = .ok w' ∧ VD dr B w w' := by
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
      rw [arity?_deadDs]
      cases har : (PS pr ds).arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        simp only at h ⊢
        have hall := LPure.VL.append hus (LPure.VL.cons ha has)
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

theorem let_succ : ∀ G ρ ρ' e w, EnvD dr B G ρ ρ' → (∀ x ∈ G, mentionsV x e = false) →
    evalLet (PS pr ds) (n + 1) ρ e = .ok w →
    ∃ w', evalLet (PD pr dr ds) (n + 1) ρ' e = .ok w' ∧ VD dr B w w' := by
  intro G ρ ρ' e w hρ hm h
  cases e with
  | lit l =>
    simp only [evalLet] at h; cases h
    exact ⟨_, by simp only [evalLet], LPure.V.litVal l⟩
  | erased =>
    simp only [evalLet] at h; cases h
    exact ⟨_, by simp only [evalLet], .erased⟩
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel' hρ (fun x hx => by simpa [mentionsV] using hm x hx) h1
    simp only [evalLet]
    refine ⟨.ctor i vs' [], bind_eq_ok.mpr ⟨vs', e1, ?_⟩, ?_⟩
    · rw [← LPure.VL.length hvs]
      revert h2; split
      · intro _; rfl
      · intro h2; cases h2
    · revert h2; split
      · intro h2; cases h2; exact .ctor hvs
      · intro h2; cases h2
  | oproj i x hp =>
    have hx : x ∉ G := fun hm' => by have := hm x hm'; simp [mentionsV] at this
    simp only [evalLet] at h ⊢
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      obtain ⟨v', ex', hv⟩ := hρ.find_some hx ex
      rw [ex']
      cases hv with
      | @ctor ci objs objs' sc hobjs =>
        simp only at h ⊢
        cases eg : objs[i]? with
        | none => rw [eg] at h; cases h
        | some u =>
          rw [eg] at h
          cases h
          obtain ⟨u', eg', hu⟩ := hobjs.get eg
          rw [eg']
          exact ⟨u', rfl, hu⟩
      | _ => cases h
  | uproj i x hp =>
    have hx : x ∉ G := fun hm' => by have := hm x hm'; simp [mentionsV] at this
    simp only [evalLet] at h ⊢
    exact LPure.scalarAt_rel hρ hx h
  | sproj m off x hp =>
    have hx : x ∉ G := fun hm' => by have := hm x hm'; simp [mentionsV] at this
    simp only [evalLet] at h ⊢
    exact LPure.scalarAt_rel hρ hx h
  | fap f args hp =>
    simp only [evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel' hρ (fun x hx => by simpa [mentionsV] using hm x hx) h1
    obtain ⟨w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.1 _ _ _ _ hvs h2
    exact ⟨w', bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  | pap f args hp =>
    simp only [evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel' hρ (fun x hx => by simpa [mentionsV] using hm x hx) h1
    rw [arity?_deadDs]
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
    have hy : y ∉ G := fun hm' => by have := hm y hm'; simp [mentionsV] at this
    simp only [evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel' hρ (fun x hx => by
      have := hm x hx; simp only [mentionsV, Bool.or_eq_false_iff] at this; exact this.2) h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      simp only at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some hy ey
      obtain ⟨w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.2 _ _ _ _ _ hv0 hvs h2
      exact ⟨w', bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩, hw⟩
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem code_succ : ∀ G ρ ρ' c w, EnvD dr B G ρ ρ' → (∀ x ∈ G, mentionsC x (deadC dr c) = false) →
    letsC c ≤ B → evalCode (PS pr ds) (n + 1) ρ c = .ok w →
    ∃ w', evalCode (PD pr dr ds) (n + 1) ρ' (deadC dr c) = .ok w' ∧ VD dr B w w' := by
  intro G ρ ρ' c w hρ hm hl h
  have IC := (ih n (Nat.le_refl _)).1
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    simp only [deadC] at hm ⊢
    split
    · rename_i hk
      rw [if_pos hk] at hm
      simp only [mentionsC] at hm
      obtain ⟨a', e1, ha⟩ := (ih n (Nat.le_refl _)).2.1 _ _ _ _ _ hρ (first_of hm) h1
      obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ (hρ.cons ha) (rest_of hm)
        (by simp only [letsC] at hl; omega) h2
      exact ⟨w', by simp only [evalCode]; exact bind_eq_ok.mpr ⟨a', e1, e2⟩, hw⟩
    · rename_i hk
      rw [if_neg hk] at hm
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hk
      have hm' : ∀ x ∈ d.fvarId :: G, mentionsC x (deadC dr k) = false := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hk.1
        · exact hm x hx
      obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ (hρ.ghost d.fvarId a) hm'
        (by simp only [letsC] at hl; omega) h2
      exact ⟨w', LcnfProof.Impure.evalCode_mono e2 (Nat.le_succ _), hw⟩
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    simp only [deadC, evalCode]
    simp only [deadC, mentionsC] at hm
    have hl' : letsC v + letsC k ≤ B := by simpa only [letsC] using hl
    exact IC _ _ _ _ _ (hρ.cons (LPure.V.jp (G := (· ∈ G)) (fun y hy => hρ y hy)
      ⟨G, rfl, first_of hm, rfl, by omega⟩)) (rest_of hm) (by omega) h
  | jmp j as =>
    have hm' : ∀ x ∈ G, (j == x || argsMention x as) = false := by
      intro x hx; have := hm x hx; simp only [deadC, mentionsC] at this; exact this
    have hj : j ∉ G := notin_of hm'
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel' hρ (fun x hx => by
      have := hm x hx; simp only [deadC, mentionsC, Bool.or_eq_false_iff] at this; exact this.2) h1
    simp only [deadC, evalCode]
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some hj ej
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨G0, rfl, hG0, rfl, hlb⟩ := hJ
        simp only at h2
        split at h2
        · rename_i hl
          obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ (LPure.EnvV.bindParams hE hvs) hG0 hlb h2
          refine ⟨w', bind_eq_ok.mpr ⟨vs', e1, ?_⟩, hw⟩
          simp only [ej']
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact e2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [deadC, deadAs, mentionsC, mentionsAs] at hm
    have hd : dsc ∉ G := notin_of hm
    have hal := rest_of hm
    simp only [evalCode] at h
    simp only [deadC, deadAs, evalCode]
    have tg : (ρ'.find? dsc).bind tagOf = (ρ.find? dsc).bind tagOf := by
      cases e : ρ.find? dsc with
      | none =>
        have := hρ dsc hd
        rw [e] at this
        generalize ρ'.find? dsc = o at this ⊢
        cases this; rfl
      | some v =>
        obtain ⟨v', e', hv⟩ := hρ.find_some hd e
        rw [e']
        exact hv.tagOf
    have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
    have d2 : (Cases.mk tn rt dsc ({ toList := deadAl dr l } : Array _)).discr = dsc := rfl
    rw [d2, tg]
    rw [d1] at h
    revert h
    split
    · rename_i t ht
      have e : (Cases.mk tn rt dsc ({ toList := deadAl dr l } : Array _)).alts.toList = deadAl dr l := rfl
      have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
      rw [e, e', altForTag_dead]
      cases hc : altForTag l t with
      | none => intro h; cases h
      | some code =>
        intro h
        have hl' : letsAl l ≤ B := by simpa only [letsC, letsAs] using hl
        exact IC _ _ _ _ _ hρ (fun x hx => mentions_alt (hal x hx) hc)
          (Nat.le_trans (letsC_alt hc) hl') h
    · intro h; cases h
  | «return» x =>
    have hx : x ∉ G := fun hm' => by have := hm x hm'; simp [deadC, mentionsC] at this
    simp only [evalCode] at h ⊢
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      cases h
      obtain ⟨v', ex', hv⟩ := hρ.find_some hx ex
      simp only [deadC, evalCode, ex']
      exact ⟨v', rfl, hv⟩
  | uset x i y k hp =>
    simp only [deadC, mentionsC] at hm
    have hx : x ∉ G := fun hm' => by have := hm x hm'; simp at this
    have hy : y ∉ G := fun hm' => by have := hm y hm'; simp at this
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ hx hy h1
    obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ (hρ.cons hu) (rest_of hm)
      (by simpa only [letsC] using hl) h2
    simp only [deadC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | sset x i off y ty k hp =>
    simp only [deadC, mentionsC] at hm
    have hx : x ∉ G := fun hm' => by have := hm x hm'; simp at this
    have hy : y ∉ G := fun hm' => by have := hm y hm'; simp at this
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ hx hy h1
    obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ (hρ.cons hu) (rest_of hm)
      (by simpa only [letsC] using hl) h2
    simp only [deadC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

end Succ

theorem stmt_allF (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr) (ds : Array (Decl .impure))
    (hB : maxLets ds ≤ B) : ∀ n, Stmt pr dr B ds n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact stmt_zero pr dr B ds
    | succ n =>
      have ih' : ∀ m, m ≤ n → Stmt pr dr B ds m := fun m hm => ih m (Nat.lt_succ_of_le hm)
      exact ⟨code_succ hpr ds hB n ih', let_succ hpr ds hB n ih', call_succ hpr ds hB n ih',
        apply_succ hpr ds hB n ih'⟩

theorem stmt_all (hpr : NumPrims pr) (ds : Array (Decl .impure)) (hB : maxLets ds ≤ B) :
    ∀ n, Stmt pr dr B ds n :=
  stmt_allF (Middle.MachineFrag.NumPrims.fo hpr _) ds hB

/-- Dead-let elimination with any drop criterion `dr` preserves the result of the entry (at the
same fuel, up to `VD dr`): a dropped computation of a terminating source succeeded. -/
theorem deadDr_evalDeclF (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr) {ds : Array (Decl .impure)} {n : Nat}
    {c : Name}
    {w : IVal} (h : evalDecl (PS pr ds) n c = .ok w) :
    ∃ w', evalDecl (PD pr dr ds) n c = .ok w' ∧ VD dr (maxLets ds) w w' := by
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
      have hv' : (deadDecl dr d).value = .code (deadC dr body) := by simp [deadDecl, hv]
      have hp : (deadDecl dr d).params = d.params := rfl
      rw [hv', hp]
      simp only at h ⊢
      split at h
      · rename_i he
        rw [if_pos he]
        exact (stmt_allF hpr ds (Nat.le_refl _) n).1 [] [] [] body w
          (fun _ _ => by show OptD dr (maxLets ds) none none; exact .none)
          (fun _ h => by cases h) (letsC_le_maxLets hd hv) h
      · rename_i he
        rw [if_neg he]
        cases h
        exact ⟨_, rfl, .pap .nil rfl⟩

theorem deadDr_evalDecl (hpr : NumPrims pr) {ds : Array (Decl .impure)} {n : Nat} {c : Name}
    {w : IVal} (h : evalDecl (PS pr ds) n c = .ok w) :
    ∃ w', evalDecl (PD pr dr ds) n c = .ok w' ∧ VD dr (maxLets ds) w w' :=
  deadDr_evalDeclF (Middle.MachineFrag.NumPrims.fo hpr _) h

/-- **Dead-let elimination preserves the result of the entry**: the pass's criterion
(`dropOf ds`: values that run in bounded fuel). -/
theorem deadDs_evalDecl (hpr : NumPrims pr) {ds : Array (Decl .impure)} {n : Nat} {c : Name}
    {w : IVal} (h : evalDecl (PS pr ds) n c = .ok w) :
    ∃ w', evalDecl (progP pr (deadDs ds)) n c = .ok w' ∧ VD (dropOf ds) (maxLets ds) w w' :=
  deadDr_evalDecl (dr := dropOf ds) hpr h

/-- `deadDs_evalDecl` for builtins on first-order values. -/
theorem deadDs_evalDeclF (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr) {ds : Array (Decl .impure)} {n : Nat}
    {c : Name} {w : IVal} (h : evalDecl (PS pr ds) n c = .ok w) :
    ∃ w', evalDecl (progP pr (deadDs ds)) n c = .ok w' ∧ VD (dropOf ds) (maxLets ds) w w' :=
  deadDr_evalDeclF (dr := dropOf ds) hpr h

end Middle.M4.Dead
