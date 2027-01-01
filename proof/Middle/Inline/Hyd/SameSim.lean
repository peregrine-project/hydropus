import Middle.Inline.Hyd.SameDefs
import Middle.Inline.Hyd.Rel
import Middle.M4.KnownSim

/-!
# A constructor of all fields of a known object is the object: the program returns the same number

* `W v v'`: the relation of a value of the source and one of the target. A constructor object of the target has the tag, at least the fields, and at least
  the scalar fields of that of the source; the `CtorInfo` can differ. Numbers and strings are equal.
* `FOK F ρ`: what `F` says is true in the environment `ρ` of the source.
* `sm_all`: a source run with the result `v` gives a target run with a related result, for code, `let` values, calls and applications.
* `sameDs_num`: the program returns the same number.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Same

open LcnfProof (Res)
open LcnfProof.Impure
open Middle.M4 (Prims NumPrims progP ofOption_eq_ok)
open Middle.Known (find?_cons_eq find?_cons_ne)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

/-! ## What is known -/

def EntOK (ρ : IEnv) (x : FVarId) : Ent → Prop
  | .tag i => ∃ u, ρ.find? x = some u ∧ tagOf u = some i.cidx
  | .fld z j => ∃ i os sc u, ρ.find? z = some (.ctor i os sc) ∧ os[j]? = some u ∧ ρ.find? x = some u

def FOK (F : Ents) (ρ : IEnv) : Prop := ∀ e ∈ F, EntOK ρ e.1 e.2

theorem FOK.nil (ρ : IEnv) : FOK [] ρ := fun _ h => by cases h

theorem FOK.drop {F : Ents} {ρ : IEnv} (h : FOK F ρ) (x : FVarId) (v : IVal) : FOK (Same.drop x F) ((x, v) :: ρ) := by
  intro e he
  simp only [Same.drop, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at he
  obtain ⟨h1, h2, h3⟩ := he
  have h4 := h e h1
  obtain ⟨y, t⟩ := e
  cases t with
  | tag i =>
    simp only [EntOK] at h4 ⊢
    rw [find?_cons_ne (Ne.symm h2)]; exact h4
  | fld z j =>
    simp only [Ent.on, beq_eq_false_iff_ne] at h3
    simp only [EntOK] at h4 ⊢
    rw [find?_cons_ne (Ne.symm h2), find?_cons_ne (Ne.symm h3)]; exact h4

theorem FOK.dropAll : ∀ {ps : List FVarId} {vs : List IVal} {F : Ents} {ρ : IEnv}, ps.length = vs.length → FOK F ρ →
    FOK (Same.dropAll ps F) (bindParams ρ ps vs)
  | [], _, _, _, _, h => by rw [bindParams_nil]; exact h
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | p :: ps, v :: vs, F, ρ, hl, h => by
    rw [bindParams_cons]
    exact FOK.dropAll (by simpa using hl) (h.drop p v)

theorem isTag_ok {F : Ents} {ρ : IEnv} {z : FVarId} {i : CtorInfo} (hF : FOK F ρ) (h : isTag F z i = true) :
    ∃ u, ρ.find? z = some u ∧ tagOf u = some i.cidx := by
  simp only [isTag, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨y, t⟩, h1, h2, h3⟩ := h
  have h2 := eq_of_beq h2
  subst h2
  have h4 := hF _ h1
  cases t with
  | tag i' =>
    simp only [Bool.and_eq_true] at h3
    rw [← eq_of_beq h3.1]; exact h4
  | fld _ _ => cases h3

theorem isFld_ok {F : Ents} {ρ : IEnv} {z y : FVarId} {j : Nat} (hF : FOK F ρ) (h : isFld F z j y = true) :
    ∃ i os sc u, ρ.find? z = some (.ctor i os sc) ∧ os[j]? = some u ∧ ρ.find? y = some u := by
  simp only [isFld, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨x, t⟩, h1, h2, h3⟩ := h
  have h2 := eq_of_beq h2
  subst h2
  have h4 := hF _ h1
  cases t with
  | tag _ => cases h3
  | fld z' j' =>
    simp only [Bool.and_eq_true] at h3
    obtain ⟨h5, h6⟩ := h3
    have h5 := eq_of_beq h5
    have h6 := eq_of_beq h6
    subst h5 h6
    exact h4

/-- The values of the arguments are fields of `z`. -/
theorem isFlds_ok {F : Ents} {ρ : IEnv} {z : FVarId} {i : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} (hF : FOK F ρ)
    (hz : ρ.find? z = some (.ctor i os sc)) : ∀ {as : List (Arg .impure)} {j : Nat} {vs : List IVal}, isFlds F z j as = true →
      as.mapM (argVal ρ) = .ok vs → vs <+: os.drop j
  | [], _, vs, _, h => by cases h; exact List.nil_prefix
  | .fvar y :: l, j, vs, hf, h => by
    simp only [isFlds, Bool.and_eq_true] at hf
    obtain ⟨i', os', sc', u, h1, h2, h3⟩ := isFld_ok hF hf.1
    rw [hz] at h1; cases h1
    rw [List.mapM_cons] at h
    obtain ⟨v, h4, h5⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h6, h7⟩ := bind_eq_ok.mp h5
    cases h7
    have := ofOption_eq_ok (show Res.ofOption (ρ.find? y) = .ok v from h4)
    rw [h3] at this; cases this
    have ih := isFlds_ok hF hz hf.2 h6
    obtain ⟨hj, hu⟩ := List.getElem?_eq_some_iff.mp h2
    rw [List.drop_eq_getElem_cons hj, hu]
    exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩
  | .erased :: _, _, _, hf, _ => by simp [isFlds] at hf
  | .type _ _ :: _, _, _, hf, _ => by simp [isFlds] at hf

theorem orig_ok {F : Ents} {ρ : IEnv} {i : CtorInfo} {as : List (Arg .impure)} {vs : List IVal} {z : FVarId} (hF : FOK F ρ)
    (h : orig F i as = some z) (ha : as.mapM (argVal ρ) = .ok vs) :
    ∃ i' os sc, ρ.find? z = some (.ctor i' os sc) ∧ i'.cidx = i.cidx ∧ vs <+: os := by
  unfold orig at h
  split at h
  · rename_i y l
    split at h
    · rename_i z' _
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨_, ht⟩, hf⟩ := hc
        have hf0 := hf
        simp only [isFlds, Bool.and_eq_true] at hf0
        obtain ⟨i', os, sc, _, h1, _, _⟩ := isFld_ok hF hf0.1
        obtain ⟨u, h2, h3⟩ := isTag_ok hF ht
        rw [h1] at h2; cases h2
        simp only [tagOf, Option.some.injEq] at h3
        exact ⟨i', os, sc, h1, h3, by simpa using isFlds_ok hF h1 hf ha⟩
      · cases h
    · cases h
  · cases h

/-! ## The relation of values -/

mutual
/-- The value `v'` of the target stands for `v`. -/
inductive W : IVal → IVal → Prop
  | erased : W .erased .erased
  | num (n : Nat) : W (.num n) (.num n)
  | str (s : String) : W (.str s) (.str s)
  | ctor {i i' : CtorInfo} {os os' : List IVal} {sc sc' : List (Nat × Nat)} : i'.cidx = i.cidx → WP os os' →
      (∀ key p, sc.find? (·.1 == key) = some p → sc'.find? (·.1 == key) = some p) → W (.ctor i os sc) (.ctor i' os' sc')
  | pap {f : Name} {as as' : List IVal} : WL as as' → W (.pap f as) (.pap f as')
  | jp {on : Bool} {env env' : IEnv} {F : Ents} {ps : List FVarId} {b : Code .impure} : (∀ x, WO (env.find? x) (env'.find? x)) → FOK F env →
      W (.jp env ps b) (.jp env' ps (smC on (Same.dropAll ps F) b))
/-- `W` on lists of the same length. -/
inductive WL : List IVal → List IVal → Prop
  | nil : WL [] []
  | cons {v v' : IVal} {vs vs' : List IVal} : W v v' → WL vs vs' → WL (v :: vs) (v' :: vs')
/-- `W` on lists, where the second one can be longer. -/
inductive WP : List IVal → List IVal → Prop
  | nil {vs' : List IVal} : WP [] vs'
  | cons {v v' : IVal} {vs vs' : List IVal} : W v v' → WP vs vs' → WP (v :: vs) (v' :: vs')
/-- `W` on lookups. -/
inductive WO : Option IVal → Option IVal → Prop
  | none : WO none none
  | some {v v' : IVal} : W v v' → WO (some v) (some v')
end

/-- Related environments. -/
def WE (ρ ρ' : IEnv) : Prop := ∀ x, WO (ρ.find? x) (ρ'.find? x)

theorem WE.nil : WE [] [] := fun _ => .none

theorem WE.find {ρ ρ' : IEnv} (h : WE ρ ρ') {x : FVarId} {v : IVal} (e : ρ.find? x = some v) :
    ∃ v', ρ'.find? x = some v' ∧ W v v' := by
  have := h x
  rw [e] at this
  generalize ρ'.find? x = o at this ⊢
  cases this with
  | some hv => exact ⟨_, rfl, hv⟩

theorem WE.cons {ρ ρ' : IEnv} (h : WE ρ ρ') {v v' : IVal} (hv : W v v') (x : FVarId) : WE ((x, v) :: ρ) ((x, v') :: ρ') := by
  intro y
  by_cases e : x = y
  · subst e; rw [find?_cons_eq, find?_cons_eq]; exact .some hv
  · rw [find?_cons_ne e, find?_cons_ne e]; exact h y

theorem WL.length : ∀ {vs vs' : List IVal}, WL vs vs' → vs.length = vs'.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [WL.length h]

theorem WL.append : ∀ {as as' bs bs' : List IVal}, WL as as' → WL bs bs' → WL (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons hv h₁, h => .cons hv (WL.append h₁ h)

theorem WL.take : ∀ {as as' : List IVal}, WL as as' → ∀ n, WL (as.take n) (as'.take n)
  | [], [], .nil, _ => by simp; exact .nil
  | _ :: _, _ :: _, .cons _ _, 0 => by simp; exact .nil
  | _ :: _, _ :: _, .cons hv h, n + 1 => by simp; exact .cons hv (WL.take h n)

theorem WL.drop : ∀ {as as' : List IVal}, WL as as' → ∀ n, WL (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp; exact .nil
  | _ :: _, _ :: _, .cons hv h, 0 => by simp; exact .cons hv h
  | _ :: _, _ :: _, .cons _ h, n + 1 => by simp; exact WL.drop h n

theorem WL.pre : ∀ {vs vs' : List IVal}, WL vs vs' → WP vs vs'
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hv h => .cons hv (WL.pre h)

theorem WP.of_prefix : ∀ {us vs vs' : List IVal}, us <+: vs → WP vs vs' → WP us vs'
  | [], _, _, _, _ => .nil
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, h, .cons hv hvs => by
    obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.mp h
    exact .cons hv (WP.of_prefix h' hvs)

theorem WP.get : ∀ {vs vs' : List IVal}, WP vs vs' → ∀ {i : Nat} {v : IVal}, vs[i]? = some v → ∃ v', vs'[i]? = some v' ∧ W v v'
  | [], _, .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons hv _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, hv⟩
  | _ :: _, _ :: _, .cons _ h', i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact WP.get h' h

theorem WL.nums : ∀ {ns : List Nat} {vs' : List IVal}, WL (ns.map IVal.num) vs' → vs' = ns.map IVal.num
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hv h => by cases hv; rw [WL.nums h]; rfl

theorem W.lit (l : LitValue) : W (litVal l) (litVal l) := by
  cases l <;> first | exact .num _ | exact .str _

theorem W.tag {v v' : IVal} (h : W v v') : tagOf v' = tagOf v := by
  cases h with
  | ctor h _ _ => simp only [tagOf, h]
  | _ => rfl

theorem WE.bindParams : ∀ {ps : List FVarId} {vs vs' : List IVal} {ρ ρ' : IEnv}, WE ρ ρ' → WL vs vs' →
    WE (LcnfProof.Impure.bindParams ρ ps vs) (LcnfProof.Impure.bindParams ρ' ps vs')
  | [], _, _, _, _, h, _ => by rw [bindParams_nil, bindParams_nil]; exact h
  | _ :: _, [], [], _, _, h, .nil => by rw [bindParams_nil', bindParams_nil']; exact h
  | p :: ps, _ :: _, _ :: _, _, _, h, .cons hv hvs => by
    rw [bindParams_cons, bindParams_cons]
    exact WE.bindParams (h.cons hv p) hvs

theorem argVal_W {ρ ρ' : IEnv} (hρ : WE ρ ρ') {a : Arg .impure} {v : IVal} (h : argVal ρ a = .ok v) :
    ∃ v', argVal ρ' a = .ok v' ∧ W v v' := by
  cases a with
  | fvar x =>
    obtain ⟨v', h1, h2⟩ := hρ.find (ofOption_eq_ok h)
    exact ⟨v', ofOption_some h1, h2⟩
  | erased => cases h; exact ⟨_, rfl, .erased⟩
  | type _ _ => cases h; exact ⟨_, rfl, .erased⟩

theorem args_W {ρ ρ' : IEnv} (hρ : WE ρ ρ') : ∀ {as : List (Arg .impure)} {vs : List IVal}, as.mapM (argVal ρ) = .ok vs →
    ∃ vs', as.mapM (argVal ρ') = .ok vs' ∧ WL vs vs'
  | [], _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    obtain ⟨v', h5, h6⟩ := argVal_W hρ h1
    obtain ⟨ws', h7, h8⟩ := args_W hρ h3
    exact ⟨v' :: ws', mapM_cons_ok h5 h7, .cons h6 h8⟩

theorem scalarAt_W {ρ ρ' : IEnv} (hρ : WE ρ ρ') {x : FVarId} {key : Nat} {v : IVal} (h : scalarAt (ρ.find? x) key = .ok v) :
    ∃ v', scalarAt (ρ'.find? x) key = .ok v' ∧ W v v' := by
  cases e : ρ.find? x with
  | none => rw [e] at h; cases h
  | some u =>
    rw [e] at h
    obtain ⟨u', e', hu⟩ := hρ.find e
    rw [e']
    cases hu with
    | ctor _ _ hs =>
      simp only [scalarAt] at h ⊢
      obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp (ofOption_eq_ok h)
      subst h2
      rw [hs _ _ h1]
      exact ⟨_, rfl, .num _⟩
    | _ => cases h

theorem setScalar_W {ρ ρ' : IEnv} (hρ : WE ρ ρ') {x y : FVarId} {key : Nat} {ρ1 : IEnv} (h : setScalar ρ x y key = .ok ρ1) :
    ∃ u u', ρ1 = (x, u) :: ρ ∧ setScalar ρ' x y key = .ok ((x, u') :: ρ') ∧ W u u' := by
  unfold setScalar at h ⊢
  split at h
  · rename_i i os sc m hx hy
    cases h
    obtain ⟨u', hx', hu⟩ := hρ.find hx
    obtain ⟨m', hy', hm⟩ := hρ.find hy
    rw [hx', hy']
    cases hm
    cases hu with
    | ctor h1 h2 h3 =>
      refine ⟨_, _, rfl, rfl, .ctor h1 h2 fun k p hp => ?_⟩
      simp only [List.find?_cons] at hp ⊢
      split at hp
      · exact hp
      · exact h3 _ _ hp
  · cases h

/-! ## The translated program -/

variable {pr : Prims} {ds : Array (Decl .impure)} {K : Std.HashSet Name}

theorem decl?_sm (f : Name) : (progP pr (sameDs K ds)).decl? f = ((progP pr ds).decl? f).map (smDecl K) := by
  simp only [progP, sameDs, Array.find?_map]
  congr 1

theorem arity?_sm (f : Name) : (progP pr (sameDs K ds)).arity? f = (progP pr ds).arity? f := by
  unfold IProg.arity?
  rw [decl?_sm]
  cases (progP pr ds).decl? f <;> rfl

theorem ctorSel_sm (on : Bool) (F : Ents) (z : FVarId) (t : Nat) : ∀ l : List (Alt .impure),
    (∀ c, l.findSome? (ctorSel t) = some c → ∃ i, i.cidx = t ∧ (smAl on F z l).findSome? (ctorSel t) = some (smC on ((z, .tag i) :: F) c)) ∧
    (l.findSome? (ctorSel t) = none → (smAl on F z l).findSome? (ctorSel t) = none)
  | [] => ⟨fun _ h => by simp at h, fun _ => rfl⟩
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [smAl, smA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp only [e, ite_true]
        exact ⟨fun c' hc => by cases hc; exact ⟨i, eq_of_beq e, rfl⟩, fun hn => by cases hn⟩
      · simp only [e, Bool.false_eq_true, ite_false]
        exact ctorSel_sm on F z t l
    | default c =>
      simp only [smAl, smA, List.findSome?_cons, ctorSel]
      exact ctorSel_sm on F z t l

theorem defSel_sm (on : Bool) (F : Ents) (z : FVarId) : ∀ l : List (Alt .impure),
    (smAl on F z l).findSome? defSel = (l.findSome? defSel).map (smC on F)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [smAl, smA, List.findSome?_cons, defSel]
      exact defSel_sm on F z l
    | default c => simp only [smAl, smA, List.findSome?_cons, defSel, Option.map_some]

/-- The alternative of a tag in the translated alternatives: the tag is known there, if it is not the default alternative. -/
theorem altForTag_sm {on : Bool} {F : Ents} {ρ : IEnv} {z : FVarId} {u : IVal} {t : Nat} {l : List (Alt .impure)} {c : Code .impure}
    (hF : FOK F ρ) (hz : ρ.find? z = some u) (ht : tagOf u = some t) (h : altForTag l t = some c) :
    ∃ F', FOK F' ρ ∧ altForTag (smAl on F z l) t = some (smC on F' c) := by
  rw [altForTag_eq] at h ⊢
  cases e : l.findSome? (ctorSel t) with
  | some c' =>
    rw [e] at h; cases h
    obtain ⟨i, hi, h1⟩ := (ctorSel_sm on F z t l).1 _ e
    refine ⟨(z, .tag i) :: F, fun a ha => ?_, by rw [h1]; rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨u, hz, by rw [hi]; exact ht⟩
    · exact hF a ha
  | none =>
    rw [e] at h
    have h : l.findSome? defSel = some c := h
    exact ⟨F, hF, by rw [(ctorSel_sm on F z t l).2 e, defSel_sm, h]; rfl⟩

/-! ## The simulation -/

def SmC (P P' : IProg) (n : Nat) : Prop := ∀ {on : Bool} F c ρ ρ' v, evalCode P n ρ c = .ok v → WE ρ ρ' → FOK F ρ →
  ∃ v', T P' ρ' (smC on F c) v' ∧ W v v'
def SmL (P P' : IProg) (n : Nat) : Prop := ∀ {on : Bool} F e ρ ρ' v, evalLet P n ρ e = .ok v → WE ρ ρ' → FOK F ρ →
  ∃ v', TL P' ρ' (smLV on F e) v' ∧ W v v'
def SmF (P P' : IProg) (n : Nat) : Prop := ∀ f vs vs' v, callDecl P n f vs = .ok v → WL vs vs' →
  ∃ v', (∃ m, callDecl P' m f vs' = .ok v') ∧ W v v'
def SmA (P P' : IProg) (n : Nat) : Prop := ∀ u u' vs vs' v, applyVal P n u vs = .ok v → W u u' → WL vs vs' →
  ∃ v', (∃ m, applyVal P' m u' vs' = .ok v') ∧ W v v'

abbrev PS (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr ds
abbrev PT (K : Std.HashSet Name) (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr (sameDs K ds)

theorem call_sm (hpr : NumPrims pr) {n : Nat} (ih : SmC (PS pr ds) (PT K pr ds) n) : SmF (PS pr ds) (PT K pr ds) (n + 1) := by
  intro f vs vs' v h hvs
  simp only [callDecl] at h
  cases hd : (PS pr ds).decl? f with
  | none =>
    rw [hd] at h
    have hd' : (PT K pr ds).decl? f = none := by rw [decl?_sm, hd]; rfl
    simp only at h
    split at h
    · rename_i ar g hp
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := hpr f ar g hp _ _ hg
        obtain rfl := WL.nums hvs
        refine ⟨_, ⟨1, ?_⟩, .num m⟩
        have hp' : (PT K pr ds).prim? f = some (ar, g) := hp
        simp only [callDecl, hd', hp', hl, ite_true]
        exact h
      · cases h
    · cases h
  | some d =>
    rw [hd] at h
    have hd' : (PT K pr ds).decl? f = some (smDecl K d) := by rw [decl?_sm, hd]; rfl
    simp only at h
    split at h
    · rename_i b hb
      split at h
      · rename_i hl
        obtain ⟨v', ⟨m, hm⟩, hv⟩ := ih [] b _ _ _ h (WE.bindParams WE.nil hvs) (FOK.nil _)
        refine ⟨v', ⟨m + 1, ?_⟩, hv⟩
        have hb' : (smDecl K d).value = .code (smC (!K.contains d.name) [] b) := by simp [smDecl, hb]
        have hl' : (d.params.size == vs'.length) = true := by rw [← hvs.length]; exact hl
        simp only [callDecl, hd', hb']
        show (if (d.params.size == vs'.length) = true then _ else _) = _
        rw [hl']
        exact hm
      · cases h
    · cases h

theorem app_sm {n : Nat} (ihF : SmF (PS pr ds) (PT K pr ds) n) (ihA : SmA (PS pr ds) (PT K pr ds) n) :
    SmA (PS pr ds) (PT K pr ds) (n + 1) := by
  intro u u' vs vs' v h hu hvs
  cases hvs with
  | nil => rw [applyVal_nil] at h; cases h; exact ⟨u', ⟨1, by rw [applyVal_nil]⟩, hu⟩
  | cons ha has =>
    cases hu with
    | @pap f as as' has' =>
      simp only [applyVal] at h
      have hall := has'.append (.cons ha has)
      split at h
      · rename_i ar har
        have har' : (PT K pr ds).arity? f = some ar := by rw [arity?_sm]; exact har
        split at h
        · rename_i hl
          cases h
          refine ⟨_, ⟨1, ?_⟩, .pap hall⟩
          rw [hall.length] at hl
          simp only [applyVal, har', hl, ite_true]
        · rename_i hl
          obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
          obtain ⟨r', ⟨m1, h3⟩, hr⟩ := ihF _ _ _ _ h1 (hall.take ar)
          obtain ⟨v', ⟨m2, h4⟩, hv⟩ := ihA _ _ _ _ _ h2 hr (hall.drop ar)
          refine ⟨v', ⟨max m1 m2 + 1, ?_⟩, hv⟩
          rw [hall.length] at hl
          simp only [applyVal, har', hl, ite_false]
          rw [callDecl_mono h3 (Nat.le_max_left ..)]
          exact applyVal_mono h4 (Nat.le_max_right ..)
      · cases h
    | _ => simp only [applyVal] at h; cases h

theorem let_sm {n : Nat} (ihF : SmF (PS pr ds) (PT K pr ds) n) (ihA : SmA (PS pr ds) (PT K pr ds) n) :
    SmL (PS pr ds) (PT K pr ds) (n + 1) := by
  intro on F e ρ ρ' v h hρ hF
  cases e with
  | lit l => simp only [evalLet] at h; cases h; exact ⟨_, ⟨1, by simp only [smLV, evalLet]⟩, .lit l⟩
  | erased => simp only [evalLet] at h; cases h; exact ⟨_, ⟨1, by simp only [smLV, evalLet]⟩, .erased⟩
  | ctor i as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    split at h2
    · rename_i hl
      cases h2
      simp only [smLV]
      split
      · -- the object itself
        rename_i z hz
        have hz : orig F i as.toList = some z := by
          split at hz
          · exact hz
          · cases hz
        obtain ⟨i', os, sc, h3, h4, h5⟩ := orig_ok hF hz h1
        obtain ⟨u', h6, h7⟩ := hρ.find h3
        refine ⟨u', ⟨2, ?_⟩, ?_⟩
        · simp only [evalLet, argVals]
          show (match ρ'.find? z with | some v => applyVal (PT K pr ds) 1 v [] | none => .stuck) = _
          rw [h6]
          exact applyVal_nil _ _ _
        · cases h7 with
          | ctor h8 h9 _ => exact .ctor (h8.trans h4) (WP.of_prefix h5 h9) fun _ _ hp => by simp at hp
      · obtain ⟨vs', h3, h4⟩ := args_W hρ h1
        refine ⟨_, ⟨1, ?_⟩, .ctor rfl h4.pre fun _ _ hp => hp⟩
        simp only [evalLet, argVals]
        rw [h3]
        have hl' : (vs'.length == i.size) = true := by rw [← h4.length]; exact hl
        simp only [bind, Res.bind, hl', ite_true]
    · cases h2
  | oproj j x _ =>
    simp only [evalLet] at h
    split at h
    · rename_i i os sc hx
      obtain ⟨u', h1, h2⟩ := hρ.find hx
      cases h2 with
      | ctor _ h3 _ =>
        obtain ⟨v', h4, h5⟩ := h3.get (ofOption_eq_ok h)
        refine ⟨v', ⟨1, ?_⟩, h5⟩
        simp only [smLV, evalLet, h1]
        exact ofOption_some h4
    · cases h
  | uproj i x _ =>
    simp only [evalLet] at h
    obtain ⟨v', h1, h2⟩ := scalarAt_W hρ h
    exact ⟨v', ⟨1, by simp only [smLV, evalLet]; exact h1⟩, h2⟩
  | sproj m o x _ =>
    simp only [evalLet] at h
    obtain ⟨v', h1, h2⟩ := scalarAt_W hρ h
    exact ⟨v', ⟨1, by simp only [smLV, evalLet]; exact h1⟩, h2⟩
  | fap f as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := args_W hρ h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihF _ _ _ _ h2 h4
    exact ⟨v', ⟨m + 1, by simp only [smLV, evalLet, argVals]; rw [h3]; exact h5⟩, h6⟩
  | pap f as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := args_W hρ h1
    split at h2
    · rename_i ar har
      have har' : (PT K pr ds).arity? f = some ar := by rw [arity?_sm]; exact har
      split at h2
      · rename_i hl
        cases h2
        refine ⟨_, ⟨1, ?_⟩, .pap h4⟩
        rw [h4.length] at hl
        simp only [smLV, evalLet, argVals]
        rw [h3]
        simp only [bind, Res.bind, har', hl, ite_true]
      · cases h2
    · cases h2
  | fvar x as =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := args_W hρ h1
    split at h2
    · rename_i u hx
      obtain ⟨u', h5, h6⟩ := hρ.find hx
      obtain ⟨v', ⟨m, h7⟩, h8⟩ := ihA _ _ _ _ _ h2 h6 h4
      refine ⟨v', ⟨m + 1, ?_⟩, h8⟩
      simp only [smLV, evalLet, argVals]
      rw [h3]
      show (match ρ'.find? x with | some v => applyVal (PT K pr ds) m v vs' | none => .stuck) = _
      rw [h5]
      exact h7
    · cases h2
  | _ => simp only [evalLet] at h; cases h

/-- What is known after a `let` is true. -/
theorem FOK.ext {F : Ents} {ρ : IEnv} (hF : FOK F ρ) {P : IProg} {n : Nat} {x : FVarId} {e : LetValue .impure} {v : IVal}
    (h : evalLet P n ρ e = .ok v) : FOK (extF F x e) ((x, v) :: ρ) := by
  unfold extF
  split
  · rename_i j z _
    split
    · exact hF.drop x v
    · rename_i hzx
      have hzx : x ≠ z := fun e => hzx (by rw [e]; simp)
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · cases n with
        | zero => simp only [evalLet] at h; cases h
        | succ n =>
          simp only [evalLet] at h
          split at h
          · rename_i i os sc hz
            exact ⟨i, os, sc, v, by rw [find?_cons_ne hzx]; exact hz, ofOption_eq_ok h, find?_cons_eq⟩
          · cases h
      · exact hF.drop x v a ha
  · exact hF.drop x v

theorem code_sm {n : Nat} (ihC : SmC (PS pr ds) (PT K pr ds) n) (ihL : SmL (PS pr ds) (PT K pr ds) n) :
    SmC (PS pr ds) (PT K pr ds) (n + 1) := by
  intro on F c ρ ρ' v h hρ hF
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨u, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u', h3, h4⟩ := ihL F _ _ _ _ h1 hρ hF
    obtain ⟨v', h5, h6⟩ := ihC (extF F d.fvarId d.value) _ _ _ _ h2 (hρ.cons h4 _) (hF.ext h1)
    exact ⟨v', by simp only [smC]; exact T.let h3 h5, h6⟩
  | jp d k =>
    obtain ⟨j, bn, ps, ty, b⟩ := d
    simp only [evalCode] at h
    obtain ⟨v', h1, h2⟩ := ihC (drop j F) _ _ _ _ h (hρ.cons (.jp hρ hF) j) (hF.drop j _)
    exact ⟨v', by simp only [smC]; exact T.jp h1, h2⟩
  | jmp j as =>
    simp only [evalCode, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := args_W hρ h1
    split at h2
    · rename_i ρj ps b hj
      split at h2
      · rename_i hl
        have hl := eq_of_beq hl
        obtain ⟨u', h5, h6⟩ := hρ.find hj
        cases h6 with
        | @jp _ _ env' F' _ _ h7 h8 =>
          obtain ⟨v', h9, h10⟩ := ihC (dropAll ps F') _ _ _ _ h2 (WE.bindParams h7 h4) (h8.dropAll hl)
          exact ⟨v', by simp only [smC]; exact T.jmp h5 h3 (hl.trans h4.length) h9, h10⟩
      · cases h2
    · cases h2
  | cases cs =>
    obtain ⟨tn, rt, z, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    split at h
    · rename_i t ht
      obtain ⟨u, hz, ht⟩ := Option.bind_eq_some_iff.mp ht
      split at h
      · rename_i code ha
        obtain ⟨F', hF', h1⟩ := altForTag_sm (F := F) hF hz ht ha
        obtain ⟨u', h2, h3⟩ := hρ.find hz
        obtain ⟨v', h4, h5⟩ := ihC F' _ _ _ _ h hρ hF'
        exact ⟨v', by simp only [smC, smAs]; exact T.cases h2 (h3.tag.trans ht) h1 h4, h5⟩
      · cases h
    · cases h
  | «return» x =>
    rw [evalCode_return] at h
    obtain ⟨v', h1, h2⟩ := hρ.find (ofOption_eq_ok h)
    exact ⟨v', by simp only [smC]; exact T.return h1, h2⟩
  | uset x i y k _ =>
    simp only [evalCode] at h
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', rfl, h3, h4⟩ := setScalar_W hρ h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihC (drop x F) _ _ _ _ h2 (hρ.cons h4 x) (hF.drop x u)
    exact ⟨v', ⟨m + 1, by simp only [smC, evalCode]; rw [h3]; exact h5⟩, h6⟩
  | sset x i o y _ k _ =>
    simp only [evalCode] at h
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', rfl, h3, h4⟩ := setScalar_W hρ h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihC (drop x F) _ _ _ _ h2 (hρ.cons h4 x) (hF.drop x u)
    exact ⟨v', ⟨m + 1, by simp only [smC, evalCode]; rw [h3]; exact h5⟩, h6⟩
  | _ => simp only [evalCode] at h; cases h

/-- **The simulation** at every fuel. -/
theorem sm_all (hpr : NumPrims pr) : ∀ n, SmC (PS pr ds) (PT K pr ds) n ∧ SmL (PS pr ds) (PT K pr ds) n ∧ SmF (PS pr ds) (PT K pr ds) n ∧
    SmA (PS pr ds) (PT K pr ds) n
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ h; simp only [evalCode] at h; cases h
    · intro _ _ _ _ _ _ h; simp only [evalLet] at h; cases h
    · intro _ _ _ _ h; simp only [callDecl] at h; cases h
    · intro _ _ _ _ _ h; simp only [applyVal] at h; cases h
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := sm_all hpr n
    exact ⟨code_sm h1 h2, let_sm h3 h4, call_sm hpr h1, app_sm h3 h4⟩

/-- **The pass keeps the number that the program returns.** -/
theorem sameDs_num (hpr : NumPrims pr) (K : Std.HashSet Name) (ds : Array (Decl .impure)) {f : Name} {n : Nat}
    (h : ∃ k, evalDecl (progP pr ds) k f = .ok (.num n)) : ∃ k, evalDecl (progP pr (sameDs K ds)) k f = .ok (.num n) := by
  obtain ⟨k, h⟩ := h
  unfold evalDecl at h
  split at h
  · rename_i d hd
    have hd' : (progP pr (sameDs K ds)).decl? f = some (smDecl K d) := by rw [decl?_sm, hd]; rfl
    split at h
    · rename_i b hb
      split at h
      · rename_i hp
        obtain ⟨v', ⟨m, h1⟩, h2⟩ := (sm_all hpr k).1 [] b _ _ _ h WE.nil (FOK.nil _)
        cases h2
        have hb' : (smDecl K d).value = .code (smC (!K.contains d.name) [] b) := by simp [smDecl, hb]
        have hp' : (smDecl K d).params.isEmpty = true := hp
        exact ⟨m, by simp only [evalDecl, hd', hb', hp', ite_true]; exact h1⟩
      · cases h
    · cases h
  · cases h

end Middle.Inline.Hyd.Same
