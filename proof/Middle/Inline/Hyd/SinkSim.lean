import Middle.Inline.Hyd.Fast.Sink
import Middle.Inline.Hyd.SinkDefs
import Middle.Inline.Hyd.Rel
import Middle.M4.KnownSim

/-!
# A value is computed only on the paths that use it: the program returns the same number

* `W P' v v'`: the relation of a value of the source and one of the target. They are equal, except for the code and the environment of a join point.
* `ER P' D ρ ρ'`: the environments agree outside the pending bindings `D`; the source has each pending variable, and the target can still compute it.
* `ER.wrap`: the target makes the bindings that are due.
* `sk_all`: a source run with the result `v` gives a target run with a related result, for code, `let` values, calls and applications.
* `sinkDs_num`: the program returns the same number.

The proof uses of the pass only that a pending binding is made where it clashes with the code (`clash`), not when `gain` and `now` say yes.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Sink

open LcnfProof (Res)
open LcnfProof.Impure
open Middle.M4 (Prims NumPrims progP ofOption_eq_ok)
open Middle.Known (find?_cons_eq find?_cons_ne)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

/-! ## The relation of values -/

mutual
/-- The value `v'` of the target program `P'` stands for `v`. -/
inductive W (P' : IProg) : IVal → IVal → Prop
  | erased : W P' .erased .erased
  | num (n : Nat) : W P' (.num n) (.num n)
  | str (s : String) : W P' (.str s) (.str s)
  | ctor {i : CtorInfo} {os os' : List IVal} {sc : List (Nat × Nat)} : WL P' os os' → W P' (.ctor i os sc) (.ctor i os' sc)
  | pap {f : Name} {as as' : List IVal} : WL P' as as' → W P' (.pap f as) (.pap f as')
  | jp {on : Bool} {env env' : IEnv} {D : List Ld} {ps : List FVarId} {b : C} :
      (∀ x, (∀ d ∈ D, d.fvarId ≠ x) → WO P' (env.find? x) (env'.find? x)) → (∀ d ∈ D, WD P' env env' d) →
      D.Pairwise (fun d e => has d e.fvarId = false ∧ has e d.fvarId = false) → (∀ d ∈ D, ∀ p ∈ ps, has d p = false) →
      W P' (.jp env ps b) (.jp env' ps (skC on D b))
/-- `W` on lists. -/
inductive WL (P' : IProg) : List IVal → List IVal → Prop
  | nil : WL P' [] []
  | cons {v v' : IVal} {vs vs' : List IVal} : W P' v v' → WL P' vs vs' → WL P' (v :: vs) (v' :: vs')
/-- `W` on lookups. -/
inductive WO (P' : IProg) : Option IVal → Option IVal → Prop
  | none : WO P' none none
  | some {v v' : IVal} : W P' v v' → WO P' (some v) (some v')
/-- The source has the pending `d`, and the target can compute it. -/
inductive WD (P' : IProg) : IEnv → IEnv → Ld → Prop
  | mk {env env' : IEnv} {d : Ld} {u u' : IVal} : env.find? d.fvarId = some u → TL P' env' d.value u' → W P' u u' → WD P' env env' d
end

/-- Two bindings that can be made in any order. -/
def Ind (d e : Ld) : Prop := has d e.fvarId = false ∧ has e d.fvarId = false

/-- Related environments, with the pending bindings `D`. -/
structure ER (P' : IProg) (D : List Ld) (ρ ρ' : IEnv) : Prop where
  off : ∀ x, (∀ d ∈ D, d.fvarId ≠ x) → WO P' (ρ.find? x) (ρ'.find? x)
  on : ∀ d ∈ D, WD P' ρ ρ' d
  ind : D.Pairwise Ind

variable {P' : IProg} {D : List Ld} {ρ ρ' : IEnv}

theorem ER.nil : ER P' [] [] [] := ⟨fun _ _ => .none, fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil⟩

theorem WO.find {o o' : Option IVal} (h : WO P' o o') {v : IVal} (e : o = Option.some v) : ∃ v', o' = Option.some v' ∧ W P' v v' := by
  subst e
  cases h with
  | some hv => exact ⟨_, rfl, hv⟩

theorem WL.length : ∀ {vs vs' : List IVal}, WL P' vs vs' → vs.length = vs'.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [WL.length h]

theorem WL.append : ∀ {as as' bs bs' : List IVal}, WL P' as as' → WL P' bs bs' → WL P' (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons hv h₁, h => .cons hv (WL.append h₁ h)

theorem WL.take : ∀ {as as' : List IVal}, WL P' as as' → ∀ n, WL P' (as.take n) (as'.take n)
  | [], [], .nil, _ => by simp; exact .nil
  | _ :: _, _ :: _, .cons _ _, 0 => by simp; exact .nil
  | _ :: _, _ :: _, .cons hv h, n + 1 => by simp; exact .cons hv (WL.take h n)

theorem WL.drop : ∀ {as as' : List IVal}, WL P' as as' → ∀ n, WL P' (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp; exact .nil
  | _ :: _, _ :: _, .cons hv h, 0 => by simp; exact .cons hv h
  | _ :: _, _ :: _, .cons _ h, n + 1 => by simp; exact WL.drop h n

theorem WL.get : ∀ {vs vs' : List IVal}, WL P' vs vs' → ∀ {i : Nat} {v : IVal}, vs[i]? = some v → ∃ v', vs'[i]? = some v' ∧ W P' v v'
  | [], [], .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons hv _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, hv⟩
  | _ :: _, _ :: _, .cons _ h', i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact WL.get h' h

theorem WL.nums : ∀ {ns : List Nat} {vs' : List IVal}, WL P' (ns.map IVal.num) vs' → vs' = ns.map IVal.num
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hv h => by cases hv; rw [WL.nums h]; rfl

theorem W.lit (l : LitValue) : W P' (litVal l) (litVal l) := by
  cases l <;> first | exact .num _ | exact .str _

theorem W.tag {v v' : IVal} (h : W P' v v') : tagOf v' = tagOf v := by cases h <;> rfl

/-! ## The value of a `let` depends only on its variables -/

theorem argVal_congr {ρ1 ρ2 : IEnv} {a : Arg .impure} (h : ∀ x, a = .fvar x → ρ1.find? x = ρ2.find? x) : argVal ρ1 a = argVal ρ2 a := by
  cases a with
  | fvar x => simp only [argVal, h x rfl]
  | _ => rfl

theorem args_congr {ρ1 ρ2 : IEnv} : ∀ {as : List (Arg .impure)}, (∀ x, .fvar x ∈ as → ρ1.find? x = ρ2.find? x) →
    as.mapM (argVal ρ1) = as.mapM (argVal ρ2)
  | [], _ => rfl
  | a :: as, h => by
    rw [List.mapM_cons, List.mapM_cons, argVal_congr fun x e => h x (by simp [e]), args_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem mem_argVars {as : Array (Arg .impure)} {x : FVarId} (h : .fvar x ∈ as.toList) : x ∈ argVars as := by
  unfold argVars
  exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem evalLet_congr {P : IProg} {ρ1 ρ2 : IEnv} {e : LetValue .impure} (h : ∀ x ∈ lvVars e, ρ1.find? x = ρ2.find? x) :
    ∀ n, evalLet P n ρ1 e = evalLet P n ρ2 e
  | 0 => by simp only [evalLet]
  | n + 1 => by
    have ha : ∀ as : Array (Arg .impure), (∀ x ∈ argVars as, ρ1.find? x = ρ2.find? x) → argVals ρ1 as = argVals ρ2 as :=
      fun as h => args_congr fun x hx => h x (mem_argVars hx)
    cases e with
    | ctor i as _ => simp only [evalLet, ha as h]
    | fap f as _ => simp only [evalLet, ha as h]
    | pap f as _ => simp only [evalLet, ha as h]
    | fvar y as => simp only [evalLet, ha as fun x hx => h x (List.mem_cons_of_mem _ hx), h y (List.mem_cons_self ..)]
    | oproj i y _ => simp only [evalLet, h y (List.mem_cons_self ..)]
    | uproj i y _ => simp only [evalLet, h y (List.mem_cons_self ..)]
    | sproj m o y _ => simp only [evalLet, h y (List.mem_cons_self ..)]
    | _ => simp only [evalLet]

theorem has_false {d : Ld} {x : FVarId} (h : has d x = false) : d.fvarId ≠ x ∧ x ∉ lvVars d.value := by
  simpa [has] using h

theorem TL_cons_ne {d : Ld} {x : FVarId} {v u : IVal} (hx : x ∉ lvVars d.value) (h : TL P' ρ' d.value u) : TL P' ((x, v) :: ρ') d.value u := by
  obtain ⟨m, h⟩ := h
  refine ⟨m, ?_⟩
  rw [← h]
  refine evalLet_congr (fun y hy => find?_cons_ne ?_) m
  rintro rfl
  exact hx hy

/-! ## Steps of the environments -/

/-- A binding of both sides that has nothing to do with the pending ones. -/
theorem ER.cons (h : ER P' D ρ ρ') {x : FVarId} (hx : ∀ d ∈ D, has d x = false) {v v' : IVal} (hv : W P' v v') :
    ER P' D ((x, v) :: ρ) ((x, v') :: ρ') := by
  refine ⟨fun y hy => ?_, fun d hd => ?_, h.ind⟩
  · by_cases e : x = y
    · subst e; rw [find?_cons_eq, find?_cons_eq]; exact .some hv
    · rw [find?_cons_ne e, find?_cons_ne e]; exact h.off y hy
  · obtain ⟨h1, h2⟩ := has_false (hx d hd)
    cases h.on d hd with
    | mk h3 h4 h5 => exact .mk (by rw [find?_cons_ne (Ne.symm h1)]; exact h3) (TL_cons_ne h2 h4) h5

theorem ER.bindParams : ∀ {ps : List FVarId} {vs vs' : List IVal} {ρ ρ' : IEnv}, ER P' D ρ ρ' → (∀ d ∈ D, ∀ p ∈ ps, has d p = false) →
    WL P' vs vs' → ER P' D (LcnfProof.Impure.bindParams ρ ps vs) (LcnfProof.Impure.bindParams ρ' ps vs')
  | [], _, _, _, _, h, _, _ => by rw [bindParams_nil, bindParams_nil]; exact h
  | _ :: _, [], [], _, _, h, _, .nil => by rw [bindParams_nil', bindParams_nil']; exact h
  | p :: ps, _ :: _, _ :: _, _, _, h, hp, .cons hv hvs => by
    rw [bindParams_cons, bindParams_cons]
    exact ER.bindParams (h.cons (fun d hd => hp d hd p (List.mem_cons_self ..)) hv) (fun d hd q hq => hp d hd q (List.mem_cons_of_mem _ hq)) hvs

/-- The source makes the binding `d`, and in the target it waits. -/
theorem ER.pend (h : ER P' D ρ ρ') {d : Ld} (hd : ∀ e ∈ D, Ind e d) {u u' : IVal} (h1 : TL P' ρ' d.value u') (h2 : W P' u u') :
    ER P' (D ++ [d]) ((d.fvarId, u) :: ρ) ρ' := by
  refine ⟨fun y hy => ?_, fun e he => ?_, ?_⟩
  · rw [find?_cons_ne (hy d (by simp))]
    exact h.off y fun e he => hy e (by simp [he])
  · rcases List.mem_append.mp he with he | he
    · cases h.on e he with
      | mk h3 h4 h5 => exact .mk (by rw [find?_cons_ne (Ne.symm (has_false (hd e he).1).1)]; exact h3) h4 h5
    · obtain rfl := List.mem_singleton.mp he
      exact .mk find?_cons_eq h1 h2
  · exact List.pairwise_append.mpr ⟨h.ind, List.pairwise_singleton .., fun a ha b hb => by
      obtain rfl := List.mem_singleton.mp hb; exact hd a ha⟩

/-- The target makes one pending binding. -/
theorem ER.make {d : Ld} (h : ER P' (d :: D) ρ ρ') : ∃ u', TL P' ρ' d.value u' ∧ ER P' D ρ ((d.fvarId, u') :: ρ') := by
  obtain ⟨hi, hD⟩ := List.pairwise_cons.mp h.ind
  cases h.on d (List.mem_cons_self ..) with
  | @mk _ _ _ u u' h1 h2 h3 =>
    refine ⟨u', h2, fun y hy => ?_, fun e he => ?_, hD⟩
    · by_cases e : d.fvarId = y
      · subst e; rw [find?_cons_eq, h1]; exact .some h3
      · rw [find?_cons_ne e]
        exact h.off y fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha
          · exact e
          · exact hy a ha
    · cases h.on e (List.mem_cons_of_mem _ he) with
      | mk h4 h5 h6 => exact .mk h4 (TL_cons_ne (has_false (hi e he).2).2 h5) h6

theorem ER.makes : ∀ {O : List Ld} {ρ' : IEnv}, ER P' (O ++ D) ρ ρ' →
    ∃ ρ'', ER P' D ρ ρ'' ∧ ∀ c w, T P' ρ'' c w → T P' ρ' (wrap O c) w
  | [], ρ', h => ⟨ρ', h, fun _ _ h => h⟩
  | d :: O, ρ', h => by
    obtain ⟨u', h1, h2⟩ := ER.make h
    obtain ⟨ρ'', h3, h4⟩ := ER.makes h2
    exact ⟨ρ'', h3, fun c w hc => T.let h1 (h4 c w hc)⟩

theorem ER.perm {D' : List Ld} (h : ER P' D ρ ρ') (hp : D.Perm D') : ER P' D' ρ ρ' :=
  ⟨fun x hx => h.off x fun d hd => hx d (hp.mem_iff.mp hd), fun d hd => h.on d (hp.mem_iff.mpr hd),
    (hp.pairwise_iff fun h => ⟨h.2, h.1⟩).mp h.ind⟩

/-- **The bindings that are due before `c` are made**, and the others do not clash with `c`. -/
theorem ER.wrap (h : ER P' D ρ ρ') (c : C) : (∀ d ∈ rest D c, clash d c = false) ∧
    ∃ ρ'', ER P' (rest D c) ρ ρ'' ∧ ∀ c' w, T P' ρ'' c' w → T P' ρ' (Sink.wrap (D.filter (now c)) c') w := by
  refine ⟨fun d hd => ?_, ER.makes (h.perm (List.filter_append_perm (now c) D).symm)⟩
  have := (List.mem_filter.mp hd).2
  simp only [now, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.1

/-! ## Values -/

theorem argVal_W {a : Arg .impure} {v : IVal} (hρ : ∀ x, a = .fvar x → WO P' (ρ.find? x) (ρ'.find? x)) (h : argVal ρ a = .ok v) :
    ∃ v', argVal ρ' a = .ok v' ∧ W P' v v' := by
  cases a with
  | fvar x =>
    obtain ⟨v', h1, h2⟩ := (hρ x rfl).find (ofOption_eq_ok h)
    exact ⟨v', ofOption_some h1, h2⟩
  | erased => cases h; exact ⟨_, rfl, .erased⟩
  | type _ _ => cases h; exact ⟨_, rfl, .erased⟩

theorem args_W : ∀ {as : List (Arg .impure)} {vs : List IVal}, (∀ x, .fvar x ∈ as → WO P' (ρ.find? x) (ρ'.find? x)) →
    as.mapM (argVal ρ) = .ok vs → ∃ vs', as.mapM (argVal ρ') = .ok vs' ∧ WL P' vs vs'
  | [], _, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | a :: as, vs, hρ, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    obtain ⟨v', h5, h6⟩ := argVal_W (fun x e => hρ x (by simp [e])) h1
    obtain ⟨ws', h7, h8⟩ := args_W (fun x hx => hρ x (List.mem_cons_of_mem _ hx)) h3
    exact ⟨v' :: ws', mapM_cons_ok h5 h7, .cons h6 h8⟩

theorem scalarAt_W {o o' : Option IVal} (hρ : WO P' o o') {key : Nat} {v : IVal} (h : scalarAt o key = .ok v) :
    scalarAt o' key = .ok v ∧ W P' v v := by
  cases hρ with
  | none => cases h
  | some hu =>
    cases hu with
    | ctor _ =>
      refine ⟨h, ?_⟩
      simp only [scalarAt] at h
      obtain ⟨p, _, h2⟩ := Option.map_eq_some_iff.mp (ofOption_eq_ok h)
      subst h2
      exact .num _
    | _ => cases h

theorem setScalar_W {x y : FVarId} (hx : WO P' (ρ.find? x) (ρ'.find? x)) (hy : WO P' (ρ.find? y) (ρ'.find? y)) {key : Nat} {ρ1 : IEnv}
    (h : setScalar ρ x y key = .ok ρ1) : ∃ u u', ρ1 = (x, u) :: ρ ∧ setScalar ρ' x y key = .ok ((x, u') :: ρ') ∧ W P' u u' := by
  unfold setScalar at h ⊢
  split at h
  · rename_i i os sc m ex ey
    cases h
    obtain ⟨u', hx', hu⟩ := hx.find ex
    obtain ⟨m', hy', hm⟩ := hy.find ey
    rw [hx', hy']
    cases hm
    cases hu with
    | ctor h1 => exact ⟨_, _, rfl, rfl, .ctor h1⟩
  · cases h

/-! ## The translated program -/

variable {pr : Prims} {ds : Array (Decl .impure)} {K : Std.HashSet Name}

theorem decl?_sk (f : Name) : (progP pr (sink1 K ds)).decl? f = ((progP pr ds).decl? f).map (skDecl K) := by
  simp only [progP, sink1, Array.find?_map]
  congr 1

theorem arity?_sk (f : Name) : (progP pr (sink1 K ds)).arity? f = (progP pr ds).arity? f := by
  unfold IProg.arity?
  rw [decl?_sk]
  cases (progP pr ds).decl? f <;> rfl

theorem ctorSel_sk (on : Bool) (D : List Ld) (t : Nat) : ∀ l : List (Alt .impure),
    (skAl on D l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (skC on D)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [skAl, skA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp only [e, ite_true, Option.map_some]
      · simp only [e, Bool.false_eq_true, ite_false]
        exact ctorSel_sk on D t l
    | default c =>
      simp only [skAl, skA, List.findSome?_cons, ctorSel]
      exact ctorSel_sk on D t l

theorem defSel_sk (on : Bool) (D : List Ld) : ∀ l : List (Alt .impure), (skAl on D l).findSome? defSel = (l.findSome? defSel).map (skC on D)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [skAl, skA, List.findSome?_cons, defSel]
      exact defSel_sk on D l
    | default c => simp only [skAl, skA, List.findSome?_cons, defSel, Option.map_some]

theorem altForTag_sk {on : Bool} {t : Nat} {l : List (Alt .impure)} {c : C} (h : altForTag l t = some c) : altForTag (skAl on D l) t = some (skC on D c) := by
  rw [altForTag_eq] at h ⊢
  rw [ctorSel_sk, defSel_sk]
  cases e : l.findSome? (ctorSel t) with
  | some c' => rw [e] at h; cases h; rfl
  | none =>
    rw [e] at h
    have h : l.findSome? defSel = some c := h
    rw [h]; rfl

/-! ## The simulation -/

def SkC (P P' : IProg) (n : Nat) : Prop := ∀ {on : Bool} D c ρ ρ' v, evalCode P n ρ c = .ok v → ER P' D ρ ρ' → ∃ v', T P' ρ' (skC on D c) v' ∧ W P' v v'
def SkL (P P' : IProg) (n : Nat) : Prop := ∀ e ρ ρ' v, evalLet P n ρ e = .ok v → (∀ x ∈ lvVars e, WO P' (ρ.find? x) (ρ'.find? x)) →
  ∃ v', TL P' ρ' e v' ∧ W P' v v'
def SkF (P P' : IProg) (n : Nat) : Prop := ∀ f vs vs' v, callDecl P n f vs = .ok v → WL P' vs vs' →
  ∃ v', (∃ m, callDecl P' m f vs' = .ok v') ∧ W P' v v'
def SkA (P P' : IProg) (n : Nat) : Prop := ∀ u u' vs vs' v, applyVal P n u vs = .ok v → W P' u u' → WL P' vs vs' →
  ∃ v', (∃ m, applyVal P' m u' vs' = .ok v') ∧ W P' v v'

abbrev PS (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr ds
abbrev PT (K : Std.HashSet Name) (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr (sink1 K ds)

theorem call_sk (hpr : NumPrims pr) {n : Nat} (ih : SkC (PS pr ds) (PT K pr ds) n) : SkF (PS pr ds) (PT K pr ds) (n + 1) := by
  intro f vs vs' v h hvs
  simp only [callDecl] at h
  cases hd : (PS pr ds).decl? f with
  | none =>
    rw [hd] at h
    have hd' : (PT K pr ds).decl? f = none := by rw [decl?_sk, hd]; rfl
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
    have hd' : (PT K pr ds).decl? f = some (skDecl K d) := by rw [decl?_sk, hd]; rfl
    simp only at h
    split at h
    · rename_i b hb
      split at h
      · rename_i hl
        obtain ⟨v', ⟨m, hm⟩, hv⟩ := ih [] b _ _ _ h (ER.nil.bindParams (fun _ h => by cases h) hvs)
        refine ⟨v', ⟨m + 1, ?_⟩, hv⟩
        have hb' : (skDecl K d).value = .code (skC (!K.contains d.name) [] b) := by simp [skDecl, hb]
        have hl' : (d.params.size == vs'.length) = true := by rw [← hvs.length]; exact hl
        simp only [callDecl, hd', hb']
        show (if (d.params.size == vs'.length) = true then _ else _) = _
        rw [hl']
        exact hm
      · cases h
    · cases h

theorem app_sk {n : Nat} (ihF : SkF (PS pr ds) (PT K pr ds) n) (ihA : SkA (PS pr ds) (PT K pr ds) n) :
    SkA (PS pr ds) (PT K pr ds) (n + 1) := by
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
        have har' : (PT K pr ds).arity? f = some ar := by rw [arity?_sk]; exact har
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

theorem let_sk {n : Nat} (ihF : SkF (PS pr ds) (PT K pr ds) n) (ihA : SkA (PS pr ds) (PT K pr ds) n) :
    SkL (PS pr ds) (PT K pr ds) (n + 1) := by
  intro e ρ ρ' v h hρ
  have ha : ∀ {as : Array (Arg .impure)} {vs : List IVal}, (∀ x ∈ argVars as, WO (PT K pr ds) (ρ.find? x) (ρ'.find? x)) →
      as.toList.mapM (argVal ρ) = .ok vs → ∃ vs', as.toList.mapM (argVal ρ') = .ok vs' ∧ WL (PT K pr ds) vs vs' :=
    fun h => args_W fun x hx => h x (mem_argVars hx)
  cases e with
  | lit l => simp only [evalLet] at h; cases h; exact ⟨_, ⟨1, by simp only [evalLet]⟩, .lit l⟩
  | erased => simp only [evalLet] at h; cases h; exact ⟨_, ⟨1, by simp only [evalLet]⟩, .erased⟩
  | ctor i as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    split at h2
    · rename_i hl
      cases h2
      obtain ⟨vs', h3, h4⟩ := ha hρ h1
      refine ⟨_, ⟨1, ?_⟩, .ctor h4⟩
      simp only [evalLet, argVals]
      rw [h3]
      have hl' : (vs'.length == i.size) = true := by rw [← h4.length]; exact hl
      simp only [bind, Res.bind, hl', ite_true]
    · cases h2
  | oproj j x _ =>
    simp only [evalLet] at h
    split at h
    · rename_i i os sc hx
      obtain ⟨u', h1, h2⟩ := (hρ x (List.mem_cons_self ..)).find hx
      cases h2 with
      | ctor h3 =>
        obtain ⟨v', h4, h5⟩ := h3.get (ofOption_eq_ok h)
        refine ⟨v', ⟨1, ?_⟩, h5⟩
        simp only [evalLet, h1]
        exact ofOption_some h4
    · cases h
  | uproj i x _ =>
    simp only [evalLet] at h
    obtain ⟨h1, h2⟩ := scalarAt_W (hρ x (List.mem_cons_self ..)) h
    exact ⟨v, ⟨1, by simp only [evalLet]; exact h1⟩, h2⟩
  | sproj m o x _ =>
    simp only [evalLet] at h
    obtain ⟨h1, h2⟩ := scalarAt_W (hρ x (List.mem_cons_self ..)) h
    exact ⟨v, ⟨1, by simp only [evalLet]; exact h1⟩, h2⟩
  | fap f as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := ha hρ h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihF _ _ _ _ h2 h4
    exact ⟨v', ⟨m + 1, by simp only [evalLet, argVals]; rw [h3]; exact h5⟩, h6⟩
  | pap f as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := ha hρ h1
    split at h2
    · rename_i ar har
      have har' : (PT K pr ds).arity? f = some ar := by rw [arity?_sk]; exact har
      split at h2
      · rename_i hl
        cases h2
        refine ⟨_, ⟨1, ?_⟩, .pap h4⟩
        rw [h4.length] at hl
        simp only [evalLet, argVals]
        rw [h3]
        simp only [bind, Res.bind, har', hl, ite_true]
      · cases h2
    · cases h2
  | fvar x as =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := ha (fun y hy => hρ y (List.mem_cons_of_mem _ hy)) h1
    split at h2
    · rename_i u hx
      obtain ⟨u', h5, h6⟩ := (hρ x (List.mem_cons_self ..)).find hx
      obtain ⟨v', ⟨m, h7⟩, h8⟩ := ihA _ _ _ _ _ h2 h6 h4
      refine ⟨v', ⟨m + 1, ?_⟩, h8⟩
      simp only [evalLet, argVals]
      rw [h3]
      show (match ρ'.find? x with | some v => applyVal (PT K pr ds) m v vs' | none => .stuck) = _
      rw [h5]
      exact h7
    · cases h2
  | _ => simp only [evalLet] at h; cases h

theorem code_sk {n : Nat} (ihC : SkC (PS pr ds) (PT K pr ds) n) (ihL : SkL (PS pr ds) (PT K pr ds) n) :
    SkC (PS pr ds) (PT K pr ds) (n + 1) := by
  intro on D c ρ ρ₀ v h hρ₀
  obtain ⟨hc, ρ', hρ, hw⟩ := hρ₀.wrap c
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨u, h1, h2⟩ := bind_eq_ok.mp h
    have hc : ∀ e ∈ rest D (.let d k), e.fvarId ∉ lvVars d.value ∧ has e d.fvarId = false := fun e he => by
      simpa [clash] using hc e he
    obtain ⟨u', h3, h4⟩ := ihL _ _ ρ' _ h1 fun x hx => hρ.off x fun e he => by
      rintro rfl
      exact (hc e he).1 hx
    simp only [skC]
    split
    · obtain ⟨v', h5, h6⟩ := ihC _ _ _ _ _ h2 (hρ.pend (d := d) (fun e he => ⟨(hc e he).2, by
        simpa [has, (hc e he).1] using Ne.symm (has_false (hc e he).2).1⟩) h3 h4)
      exact ⟨v', hw _ _ h5, h6⟩
    · obtain ⟨v', h5, h6⟩ := ihC _ _ _ _ _ h2 (hρ.cons (fun e he => (hc e he).2) h4)
      exact ⟨v', hw _ _ (T.let h3 h5), h6⟩
  | jp d k =>
    obtain ⟨j, bn, ps, ty, b⟩ := d
    simp only [evalCode] at h
    have hc : ∀ e ∈ rest D (.jp (.mk j bn ps ty b) k), has e j = false ∧ ∀ p ∈ ps.toList, has e p.fvarId = false := fun e he => by
      have := hc e he
      simp only [clash, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at this
      exact this
    obtain ⟨v', h1, h2⟩ := ihC _ _ _ _ _ h (hρ.cons (fun e he => (hc e he).1) (.jp (D := rest D (.jp (.mk j bn ps ty b) k)) hρ.off hρ.on hρ.ind
      fun e he p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact (hc e he).2 q hq))
    exact ⟨v', by simp only [skC]; exact hw _ _ (T.jp h1), h2⟩
  | jmp j as =>
    simp only [evalCode, argVals] at h
    have hc : ∀ e ∈ rest D (.jmp j as), j ≠ e.fvarId ∧ e.fvarId ∉ argVars as := fun e he => by simpa [clash] using hc e he
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := args_W (P' := PT K pr ds) (ρ' := ρ') (fun x hx => hρ.off x fun e he => by
      rintro rfl
      exact (hc e he).2 (mem_argVars hx)) h1
    split at h2
    · rename_i ρj ps b hj
      split at h2
      · rename_i hl
        have hl := eq_of_beq hl
        obtain ⟨u', h5, h6⟩ := (hρ.off j fun e he => Ne.symm (hc e he).1).find hj
        cases h6 with
        | @jp _ _ env' D' _ _ h7 h8 h9 h10 =>
          obtain ⟨v', h11, h12⟩ := ihC D' _ _ _ _ h2 (ER.bindParams ⟨h7, h8, h9⟩ h10 h4)
          exact ⟨v', by simp only [skC]; exact hw _ _ (T.jmp h5 h3 (hl.trans h4.length) h11), h12⟩
      · cases h2
    · cases h2
  | cases cs =>
    obtain ⟨tn, rt, z, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    have hc : ∀ e ∈ rest D (.cases (.mk tn rt z ⟨l⟩)), z ≠ e.fvarId := fun e he => by simpa [clash] using hc e he
    split at h
    · rename_i t ht
      obtain ⟨u, hz, ht⟩ := Option.bind_eq_some_iff.mp ht
      split at h
      · rename_i code ha
        obtain ⟨u', h2, h3⟩ := (hρ.off z fun e he => Ne.symm (hc e he)).find hz
        obtain ⟨v', h4, h5⟩ := ihC _ _ _ _ _ h hρ
        exact ⟨v', by simp only [skC, skAs]; exact hw _ _ (T.cases h2 (h3.tag.trans ht) (altForTag_sk ha) h4), h5⟩
      · cases h
    · cases h
  | «return» x =>
    rw [evalCode_return] at h
    have hc : ∀ e ∈ rest D (.return x), x ≠ e.fvarId := fun e he => by simpa [clash] using hc e he
    obtain ⟨v', h1, h2⟩ := (hρ.off x fun e he => Ne.symm (hc e he)).find (ofOption_eq_ok h)
    exact ⟨v', by simp only [skC]; exact hw _ _ (T.return h1), h2⟩
  | uset x i y k hh =>
    simp only [evalCode] at h
    have hc : ∀ e ∈ rest D (.uset x i y k hh), has e x = false ∧ y ≠ e.fvarId := fun e he => by simpa [clash] using hc e he
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', rfl, h3, h4⟩ := setScalar_W (hρ.off x fun e he => (has_false (hc e he).1).1) (hρ.off y fun e he => Ne.symm (hc e he).2) h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihC _ _ _ _ _ h2 (hρ.cons (fun e he => (hc e he).1) h4)
    exact ⟨v', by simp only [skC]; exact hw _ _ ⟨m + 1, by simp only [evalCode]; rw [h3]; exact h5⟩, h6⟩
  | sset x i o y ty k hh =>
    simp only [evalCode] at h
    have hc : ∀ e ∈ rest D (.sset x i o y ty k hh), has e x = false ∧ y ≠ e.fvarId := fun e he => by simpa [clash] using hc e he
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', rfl, h3, h4⟩ := setScalar_W (hρ.off x fun e he => (has_false (hc e he).1).1) (hρ.off y fun e he => Ne.symm (hc e he).2) h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihC _ _ _ _ _ h2 (hρ.cons (fun e he => (hc e he).1) h4)
    exact ⟨v', by simp only [skC]; exact hw _ _ ⟨m + 1, by simp only [evalCode]; rw [h3]; exact h5⟩, h6⟩
  | _ => simp only [evalCode] at h; cases h

/-- **The simulation** at every fuel. -/
theorem sk_all (hpr : NumPrims pr) : ∀ n, SkC (PS pr ds) (PT K pr ds) n ∧ SkL (PS pr ds) (PT K pr ds) n ∧ SkF (PS pr ds) (PT K pr ds) n ∧
    SkA (PS pr ds) (PT K pr ds) n
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ h; simp only [evalCode] at h; cases h
    · intro _ _ _ _ h; simp only [evalLet] at h; cases h
    · intro _ _ _ _ h; simp only [callDecl] at h; cases h
    · intro _ _ _ _ _ h; simp only [applyVal] at h; cases h
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := sk_all hpr n
    exact ⟨code_sk h1 h2, let_sk h3 h4, call_sk hpr h1, app_sk h3 h4⟩

/-- One pass keeps the number that the program returns. -/
theorem sink1_num (hpr : NumPrims pr) (K : Std.HashSet Name) (ds : Array (Decl .impure)) {f : Name} {n : Nat}
    (h : ∃ k, evalDecl (progP pr ds) k f = .ok (.num n)) : ∃ k, evalDecl (progP pr (sink1 K ds)) k f = .ok (.num n) := by
  obtain ⟨k, h⟩ := h
  unfold evalDecl at h
  split at h
  · rename_i d hd
    have hd' : (progP pr (sink1 K ds)).decl? f = some (skDecl K d) := by rw [decl?_sk, hd]; rfl
    split at h
    · rename_i b hb
      split at h
      · rename_i hp
        obtain ⟨v', ⟨m, h1⟩, h2⟩ := (sk_all hpr k).1 [] b _ _ _ h ER.nil
        cases h2
        have hb' : (skDecl K d).value = .code (skC (!K.contains d.name) [] b) := by simp [skDecl, hb]
        have hp' : (skDecl K d).params.isEmpty = true := hp
        exact ⟨m, by simp only [evalDecl, hd', hb', hp', ite_true]; exact h1⟩
      · cases h
    · cases h
  · cases h

/-- **The passes keep the number that the program returns.** -/
theorem sinkDs_num (hpr : NumPrims pr) (K : Std.HashSet Name) {f : Name} {n : Nat} : ∀ (r : Nat) (ds : Array (Decl .impure)),
    (∃ k, evalDecl (progP pr ds) k f = .ok (.num n)) → ∃ k, evalDecl (progP pr (sinkDs K r ds)) k f = .ok (.num n)
  | 0, _, h => h
  | r + 1, ds, h => by
    unfold sinkDs
    split
    · exact sinkDs_num hpr K r _ (sink1_num hpr K ds h)
    · exact h

end Middle.Inline.Hyd.Sink
