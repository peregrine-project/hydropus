import Middle.Inline.Unread.Defs
import Middle.Inline.Arity.Rel
import Middle.Inline.Spec.Sim

/-!
# Arguments that nobody reads: the simulation

`V T v v'`: the values are equal up to the arguments with a flag in partial applications, which are `◾` in the target or related. In the environments (`EV T L`) the variables of `L`,
the parameters with a flag, are `◾` in the target or related; both environments bind the same variables in the same order.

* `sim`: a run of the source is a run of the target, on related values, for every set `K` and every table that passes `okP`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Unread

open LcnfProof.Impure
open Middle.M4 (Prims NumPrims progP ofOption_eq_ok)
open Middle.Known (find?_cons_eq find?_cons_ne)
open Middle.Inline.Spec (evalLet_pap_ok evalLet_ctor_ok evalCode_cases)

/-! ## The relation -/

mutual
/-- **The relation of the values.** -/
inductive V (T : Tab) : IVal → IVal → Prop
  | erased : V T .erased .erased
  | num (n : Nat) : V T (.num n) (.num n)
  | str (s : String) : V T (.str s) (.str s)
  | ctor {i : CtorInfo} {os os' : List IVal} {sc : List (Nat × Nat)} : VL T [] os os' → V T (.ctor i os sc) (.ctor i os' sc)
  | pap {f : Name} {us us' : List IVal} : VL T (T f) us us' → V T (.pap f us) (.pap f us')
  | jp {L : List FVarId} {on : Bool} {ρ ρ' : IEnv} {ps : List FVarId} {b : Cd} : EV T L ρ ρ' → okC T L b = true → V T (.jp ρ ps b) (.jp ρ' ps (unC on T b))
/-- Lists of values, with the flags. -/
inductive VL (T : Tab) : List Bool → List IVal → List IVal → Prop
  | nil {m : List Bool} : VL T m [] []
  | cons {m : List Bool} {v v' : IVal} {vs vs' : List IVal} : V T v v' → VL T m.tail vs vs' → VL T m (v :: vs) (v' :: vs')
  | skip {m : List Bool} {v : IVal} {vs vs' : List IVal} : m.headD false = true → VL T m.tail vs vs' → VL T m (v :: vs) (.erased :: vs')
/-- Environments with the same variables. -/
inductive EV (T : Tab) : List FVarId → List (FVarId × IVal) → List (FVarId × IVal) → Prop
  | nil {L : List FVarId} : EV T L [] []
  | cons {L : List FVarId} {x : FVarId} {v v' : IVal} {ρ ρ' : List (FVarId × IVal)} : V T v v' → EV T L ρ ρ' → EV T L ((x, v) :: ρ) ((x, v') :: ρ')
  | skip {L : List FVarId} {x : FVarId} {v : IVal} {ρ ρ' : List (FVarId × IVal)} : x ∈ L → EV T L ρ ρ' → EV T L ((x, v) :: ρ) ((x, .erased) :: ρ')
end

variable {T : Tab} {L : List FVarId}

/-! ## Environments and lists -/

theorem EV.any : ∀ {ρ ρ' : IEnv}, EV T L ρ ρ' → ∀ {x : FVarId} {v : IVal}, ρ.find? x = some v → ∃ v', ρ'.find? x = some v' ∧ (V T v v' ∨ (x ∈ L ∧ v' = .erased))
  | _, _, .nil, _, _, e => by cases e
  | _, _, .cons (x := y) hv h, x, v, e => by
    by_cases hxy : y = x
    · subst hxy
      rw [find?_cons_eq] at e; cases e
      exact ⟨_, find?_cons_eq, .inl hv⟩
    · rw [find?_cons_ne hxy] at e
      obtain ⟨v', e', h'⟩ := EV.any h e
      exact ⟨v', by rw [find?_cons_ne hxy]; exact e', h'⟩
  | _, _, .skip (x := y) hy h, x, v, e => by
    by_cases hxy : y = x
    · subst hxy
      exact ⟨_, find?_cons_eq, .inr ⟨hy, rfl⟩⟩
    · rw [find?_cons_ne hxy] at e
      obtain ⟨v', e', h'⟩ := EV.any h e
      exact ⟨v', by rw [find?_cons_ne hxy]; exact e', h'⟩

theorem live_not {x : FVarId} (h : live L x = true) : x ∉ L := by simpa [live] using h

theorem EV.find {ρ ρ' : IEnv} (h : EV T L ρ ρ') {x : FVarId} (hx : live L x = true) {v : IVal} (e : ρ.find? x = some v) :
    ∃ v', ρ'.find? x = some v' ∧ V T v v' := by
  obtain ⟨v', e', h' | ⟨h', -⟩⟩ := h.any e
  · exact ⟨v', e', h'⟩
  · exact absurd h' (live_not hx)

theorem VL.length : ∀ {m : List Bool} {vs vs' : List IVal}, VL T m vs vs' → vs.length = vs'.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ h => by simp [VL.length h]
  | _, _, _, .skip _ h => by simp [VL.length h]

theorem VL.weak : ∀ {m : List Bool} {vs vs' : List IVal}, VL T [] vs vs' → VL T m vs vs'
  | _, _, _, .nil => .nil
  | _, _, _, .cons hv h => .cons hv (VL.weak h)
  | _, _, _, .skip e _ => by cases e

theorem VL.append : ∀ {m : List Bool} {as as' bs bs' : List IVal}, VL T m as as' → VL T [] bs bs' → VL T m (as ++ bs) (as' ++ bs')
  | _, _, _, _, _, .nil, h => h.weak
  | _, _, _, _, _, .cons hv h₁, h => .cons hv (VL.append h₁ h)
  | _, _, _, _, _, .skip e h₁, h => .skip e (VL.append h₁ h)

theorem VL.take : ∀ {m : List Bool} {as as' : List IVal}, VL T m as as' → ∀ n, VL T m (as.take n) (as'.take n)
  | _, _, _, .nil, _ => by simp; exact .nil
  | _, _, _, .cons _ _, 0 => by simp; exact .nil
  | _, _, _, .skip _ _, 0 => by simp; exact .nil
  | _, _, _, .cons hv h, n + 1 => by simp; exact .cons hv (VL.take h n)
  | _, _, _, .skip e h, n + 1 => by simp; exact .skip e (VL.take h n)

/-- After the flags all values are related. -/
theorem VL.drop : ∀ {m : List Bool} {as as' : List IVal}, VL T m as as' → ∀ {n : Nat}, m.length ≤ n → VL T [] (as.drop n) (as'.drop n)
  | _, _, _, .nil, _, _ => by simp; exact .nil
  | [], _, _, .cons hv h, 0, _ => by simpa using VL.cons hv h
  | [], _, _, .skip e _, _, _ => by cases e
  | _ :: _, _, _, .cons _ _, 0, hl => by simp at hl
  | _ :: _, _, _, .skip _ _, 0, hl => by simp at hl
  | m, _, _, .cons _ h, n + 1, hl => by simpa using VL.drop h (by simp; omega)
  | m, _, _, .skip _ h, n + 1, hl => by simpa using VL.drop h (by simp; omega)

theorem VL.get : ∀ {vs vs' : List IVal}, VL T [] vs vs' → ∀ {i : Nat} {v : IVal}, vs[i]? = some v → ∃ v', vs'[i]? = some v' ∧ V T v v'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hv _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, hv⟩
  | _, _, .cons _ h', i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact VL.get h' h
  | _, _, .skip e _, _, _, _ => by cases e

theorem VL.nums : ∀ {ns : List Nat} {vs' : List IVal}, VL T [] (ns.map IVal.num) vs' → vs' = ns.map IVal.num
  | [], _, .nil => rfl
  | _ :: _, _, .cons hv h => by cases hv; rw [VL.nums h]; rfl
  | _ :: _, _, .skip e _ => by cases e

/-- The parameters: those with a flag are in `L`. -/
theorem bind_params : ∀ {ps : List FVarId} {m : List Bool} {vs vs' : List IVal}, VL T m vs vs' → ps.length = vs.length → (∀ p ∈ marked m ps, p ∈ L) →
    ∀ {ρ ρ' : IEnv}, EV T L ρ ρ' → EV T L (bindParams ρ ps vs) (bindParams ρ' ps vs')
  | [], _, _, _, _, _, _, _, _, hρ => by simpa [bindParams] using hρ
  | p :: ps, _, _, _, .nil, hl, _, _, _, _ => by cases hl
  | p :: ps, m, _, _, .cons (v := v) (v' := v') hv h, hl, hm, ρ, ρ', hρ => by
    have := bind_params h (Nat.succ.inj hl) (fun q hq => hm q (by simp only [marked]; split <;> simp [hq])) (EV.cons (x := p) hv hρ)
    simpa [bindParams] using this
  | p :: ps, m, _, _, .skip (v := v) e h, hl, hm, ρ, ρ', hρ => by
    have := bind_params h (Nat.succ.inj hl) (fun q hq => hm q (by simp only [marked]; split <;> simp [hq]))
      (EV.skip (x := p) (v := v) (hm p (by simp only [marked]; rw [ite_eq_left e]; simp)) hρ)
    simpa [bindParams] using this

theorem marked_nil : ∀ ps : List FVarId, marked [] ps = []
  | [] => rfl
  | _ :: ps => by simpa [marked] using marked_nil ps

/-! ## Arguments -/

/-- One argument. -/
theorem arg_ok {ρ ρ' : IEnv} (hρ : EV T L ρ ρ') {a : Ar} {v : IVal} (h : argVal ρ a = .ok v) :
    ∃ v', argVal ρ' a = .ok v' ∧ (V T v v' ∨ (liveA L a = false ∧ v' = .erased)) := by
  cases a with
  | fvar x =>
    obtain ⟨v', e, h'⟩ := hρ.any (ofOption_eq_ok h)
    refine ⟨v', by simp only [argVal, e]; rfl, h'.imp id fun h => ⟨by simp [liveA, live, h.1], h.2⟩⟩
  | _ => cases h; exact ⟨_, rfl, .inl .erased⟩

/-- The arguments, rewritten or not. -/
theorem args_ok {ρ ρ' : IEnv} (hρ : EV T L ρ ρ') (on : Bool) : ∀ {l : List Ar} {m : List Bool} {vs : List IVal}, okAs L m l = true → l.mapM (argVal ρ) = .ok vs →
    ∃ vs', (if on then unAs m l else l).mapM (argVal ρ') = .ok vs' ∧ VL T m vs vs'
  | [], m, vs, _, h => by cases h; exact ⟨[], by cases on <;> rfl, .nil⟩
  | a :: l, m, vs, hk, h => by
    simp only [okAs, Bool.and_eq_true, Bool.or_eq_true] at hk
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    obtain ⟨ws', e2, hws⟩ := args_ok hρ on hk.2 h3
    obtain ⟨v', e1, hv⟩ := arg_ok hρ h1
    have step : ∀ a' u, argVal ρ' a' = .ok u → ∀ l', l'.mapM (argVal ρ') = .ok ws' → (a' :: l').mapM (argVal ρ') = .ok (u :: ws') := fun a' u hu l' hl' => by
      rw [List.mapM_cons]; exact bind_eq_ok.mpr ⟨u, hu, bind_eq_ok.mpr ⟨ws', hl', rfl⟩⟩
    have plain : VL T m (v :: ws) (v' :: ws') := by
      rcases hv with hv | ⟨hl, rfl⟩
      · exact .cons hv hws
      · rcases hk.1 with hm | hm
        · exact .skip hm hws
        · rw [hl] at hm; cases hm
    cases on with
    | false => exact ⟨v' :: ws', step a v' e1 l e2, plain⟩
    | true =>
      simp only [ite_true, unAs] at e2 ⊢
      by_cases hm : m.headD false = true
      · rw [ite_eq_left hm]
        exact ⟨.erased :: ws', step .erased .erased rfl _ e2, .skip hm hws⟩
      · rw [ite_eq_right hm]
        exact ⟨v' :: ws', step a v' e1 _ e2, plain⟩

theorem args_live {ρ ρ' : IEnv} (hρ : EV T L ρ ρ') {l : List Ar} {vs : List IVal} (hk : okAs L [] l = true) (h : l.mapM (argVal ρ) = .ok vs) :
    ∃ vs', l.mapM (argVal ρ') = .ok vs' ∧ VL T [] vs vs' := args_ok hρ false hk h

theorem V.tag {v v' : IVal} (h : V T v v') : tagOf v' = tagOf v := by cases h <;> rfl

theorem V.lit (l : LitValue) : V T (litVal l) (litVal l) := by
  cases l <;> first | exact .num _ | exact .str _

theorem scalarAt_rel {ρ ρ' : IEnv} (hρ : EV T L ρ ρ') {x : FVarId} (hx : live L x = true) {key : Nat} {w : IVal}
    (h : scalarAt (ρ.find? x) key = .ok w) : scalarAt (ρ'.find? x) key = .ok w ∧ V T w w := by
  cases e : ρ.find? x with
  | none => rw [e] at h; cases h
  | some v =>
    rw [e] at h
    obtain ⟨v', e', hv⟩ := hρ.find hx e
    cases hv with
    | ctor _ =>
      rw [e']
      refine ⟨h, ?_⟩
      simp only [scalarAt] at h
      obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 (ofOption_eq_ok h)
      exact .num _
    | _ => cases h

theorem setScalar_rel {ρ ρ' : IEnv} (hρ : EV T L ρ ρ') {x y : FVarId} (hx : live L x = true) (hy : live L y = true) {key : Nat} {ρ₁ : IEnv}
    (h : setScalar ρ x y key = .ok ρ₁) : ∃ ρ₁', setScalar ρ' x y key = .ok ρ₁' ∧ EV T L ρ₁ ρ₁' := by
  unfold setScalar at h
  split at h
  · rename_i i objs sc m ex ey
    cases h
    obtain ⟨v', ex', hv⟩ := hρ.find hx ex
    obtain ⟨u', ey', hu⟩ := hρ.find hy ey
    cases hv with
    | ctor ho =>
      cases hu
      exact ⟨_, by simp only [setScalar, ex', ey'], .cons (.ctor ho) hρ⟩
  · cases h

/-! ## Alternatives -/

theorem altForTag_ok (on : Bool) {t : Nat} : ∀ {l : List (Alt .impure)}, okAl T L l = true → ∀ {c : Cd}, altForTag l t = some c →
    altForTag (unAl on T l) t = some (unC on T c) ∧ okC T L c = true := by
  have key : ∀ (sel : Alt .impure → Option Cd), (∀ a, okA T L a = true → (sel a = none ∧ sel (unA on T a) = none) ∨
      ∃ c, sel a = some c ∧ sel (unA on T a) = some (unC on T c) ∧ okC T L c = true) → ∀ l : List (Alt .impure), okAl T L l = true →
      (l.findSome? sel = none ∧ (unAl on T l).findSome? sel = none) ∨
        ∃ c, l.findSome? sel = some c ∧ (unAl on T l).findSome? sel = some (unC on T c) ∧ okC T L c = true := by
    intro sel hsel l
    induction l with
    | nil => intro _; exact .inl ⟨rfl, rfl⟩
    | cons a l ih =>
      intro h
      simp only [okAl, Bool.and_eq_true] at h
      simp only [unAl]
      rw [List.findSome?_cons, List.findSome?_cons]
      rcases hsel a h.1 with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
      · rw [h1, h2]; exact ih h.2
      · rw [h1, h2]; exact .inr ⟨c, rfl, rfl, h3⟩
  intro l h c hc
  have h1 := key (Middle.M4.Known.ctorSel t) (by
    intro a h
    cases a with
    | alt _ _ _ hp => cases hp
    | ctorAlt i c hp =>
      simp only [okA] at h
      simp only [unA, Middle.M4.Known.ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp only [e]; exact .inr ⟨c, rfl, rfl, h⟩
      · simp only [e]; exact .inl ⟨rfl, rfl⟩
    | default c => exact .inl ⟨rfl, rfl⟩) l h
  have h2 := key Middle.M4.Known.defSel (by
    intro a h
    cases a with
    | alt _ _ _ hp => cases hp
    | ctorAlt i c hp => exact .inl ⟨rfl, rfl⟩
    | default c => simp only [okA] at h; exact .inr ⟨c, rfl, rfl, h⟩) l h
  rw [Middle.M4.Known.altForTag_eq] at hc ⊢
  rcases h1 with ⟨e1, e2⟩ | ⟨c1, e1, e2, e3⟩
  · rw [e1] at hc
    rw [e2]
    rcases h2 with ⟨e4, -⟩ | ⟨c1, e4, e5, e6⟩
    · rw [e4] at hc; cases hc
    · rw [e4] at hc; cases hc; exact ⟨by rw [e5]; rfl, e6⟩
  · rw [e1] at hc; cases hc
    exact ⟨by rw [e2]; rfl, e3⟩

/-! ## The programs -/

section Sim

variable {K : Std.HashSet Name} {pr : Prims} {ds : Array (Decl .impure)}

/-- What the check of the table gives. -/
structure TabOK (T : Tab) (ds : Array (Decl .impure)) : Prop where
  /-- only functions of the program have flags -/
  only : ∀ f, ds.find? (·.name == f) = none → T f = []
  each : ∀ d ∈ ds, okDecl T d = true

theorem decl?_un (f : Name) : (progP pr (ds.map (unDecl K T))).decl? f = ((progP pr ds).decl? f).map (unDecl K T) := by
  simp only [progP, Array.find?_map]
  congr 1

theorem arity?_un (f : Name) : (progP pr (ds.map (unDecl K T))).arity? f = (progP pr ds).arity? f := by
  unfold IProg.arity?
  rw [decl?_un]
  cases (progP pr ds).decl? f <;> rfl

/-- The declaration that a name has. -/
theorem TabOK.decl (hT : TabOK T ds) {f : Name} {d : Decl .impure} (h : (progP pr ds).decl? f = some d) :
    d.name = f ∧ (T f).length ≤ d.params.size ∧ ∀ b, d.value = .code b → okC T (marked (T f) (pIds d)) b = true := by
  have hn : d.name = f := by simpa using Array.find?_some h
  have := hT.each d (Array.mem_of_find?_eq_some h)
  simp only [okDecl, Bool.and_eq_true, decide_eq_true_eq, hn] at this
  exact ⟨hn, this.1, fun b hb => by have h2 := this.2; rw [hb] at h2; exact h2⟩

/-- There are not more flags than parameters. -/
theorem TabOK.arity (hT : TabOK T ds) {f : Name} {a : Nat} (h : (progP pr ds).arity? f = some a) : (T f).length ≤ a := by
  unfold IProg.arity? at h
  cases hd : (progP pr ds).decl? f with
  | none => rw [hT.only f hd]; exact Nat.zero_le _
  | some d => rw [hd] at h; cases h; exact (hT.decl hd).2.1

variable (T K pr ds)

def CodeSim (n : Nat) : Prop := ∀ on L ρ ρ' c w, EV T L ρ ρ' → okC T L c = true → evalCode (progP pr ds) n ρ c = .ok w →
  ∃ w', evalCode (progP pr (ds.map (unDecl K T))) n ρ' (unC on T c) = .ok w' ∧ V T w w'

def LetSim (n : Nat) : Prop := ∀ on L ρ ρ' v w, EV T L ρ ρ' → okV T L v = true → evalLet (progP pr ds) n ρ v = .ok w →
  ∃ w', evalLet (progP pr (ds.map (unDecl K T))) n ρ' (unV on T v) = .ok w' ∧ V T w w'

def CallSim (n : Nat) : Prop := ∀ f vs vs' w, VL T (T f) vs vs' → callDecl (progP pr ds) n f vs = .ok w →
  ∃ w', callDecl (progP pr (ds.map (unDecl K T))) n f vs' = .ok w' ∧ V T w w'

def ApplySim (n : Nat) : Prop := ∀ v v' vs vs' w, V T v v' → VL T [] vs vs' → applyVal (progP pr ds) n v vs = .ok w →
  ∃ w', applyVal (progP pr (ds.map (unDecl K T))) n v' vs' = .ok w' ∧ V T w w'

variable {T K pr ds}

theorem call_succ (hT : TabOK T ds) (hpr : NumPrims pr) {n : Nat} (hc : CodeSim T K pr ds n) : CallSim T K pr ds (n + 1) := by
  intro f vs vs' w hvs h
  simp only [callDecl] at h ⊢
  rw [decl?_un]
  cases hd : (progP pr ds).decl? f with
  | none =>
    rw [hd] at h
    simp only [Option.map_none] at h ⊢
    split at h
    · rename_i a k hp
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨⟨ns, rfl⟩, r, rfl⟩ := hpr f a k hp _ w hg
        rw [hT.only f hd] at hvs
        obtain rfl := hvs.nums
        refine ⟨_, ?_, .num r⟩
        have hp' : (progP pr (ds.map (unDecl K T))).prim? f = some (a, k) := hp
        rw [hp']
        simp only
        rw [ite_eq_left hl, hg]; rfl
      · cases h
    · cases h
  | some d =>
    obtain ⟨-, -, hb'⟩ := hT.decl hd
    rw [hd] at h
    simp only [Option.map_some] at h ⊢
    cases hb : d.value with
    | extern _ => rw [hb] at h; cases h
    | code b =>
      rw [hb] at h
      simp only at h
      have hu : (unDecl K T d).value = .code (unC (!K.contains d.name) T b) := by simp only [unDecl, hb]
      rw [hu]
      split at h
      · rename_i hl
        have hl0 : d.params.size = vs.length := by simpa using hl
        obtain ⟨w', e, hw⟩ := hc (!K.contains d.name) _ _ _ _ _ (bind_params hvs (ps := pIds d) (by simp [pIds, hl0]) (fun _ h => h) .nil) (hb' b hb) h
        refine ⟨w', ?_, hw⟩
        simp only
        rw [ite_eq_left (by rw [← hvs.length]; exact hl)]
        exact e
      · cases h

theorem apply_succ (hT : TabOK T ds) {n : Nat} (hc : CallSim T K pr ds n) (ha : ApplySim T K pr ds n) : ApplySim T K pr ds (n + 1) := by
  intro v v' vs vs' w hv hvs h
  cases hvs with
  | nil =>
    simp only [applyVal] at h
    cases h
    exact ⟨v', applyVal_nil _ _ _, hv⟩
  | skip e _ => cases e
  | @cons _ a a' as as' h1 has =>
    have hvs : VL T [] (a :: as) (a' :: as') := .cons h1 has
    cases hv with
    | @pap f us us' hus =>
      simp only [applyVal] at h
      cases har : (progP pr ds).arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        simp only at h
        have har' : (progP pr (ds.map (unDecl K T))).arity? f = some a0 := by rw [arity?_un, har]
        have hall := hus.append hvs
        have hlen := hall.length
        split at h
        · rename_i hlt
          cases h
          refine ⟨_, ?_, .pap hall⟩
          simp only [applyVal, har']
          rw [ite_eq_left (by omega)]
        · rename_i hlt
          obtain ⟨r, h2, h3⟩ := bind_eq_ok.mp h
          obtain ⟨r', e1, hr'⟩ := hc _ _ _ _ (hall.take a0) h2
          obtain ⟨w', e2, hw⟩ := ha _ _ _ _ _ hr' (hall.drop (hT.arity har)) h3
          refine ⟨w', ?_, hw⟩
          simp only [applyVal, har']
          rw [ite_eq_right (by omega)]
          exact bind_eq_ok.mpr ⟨r', e1, e2⟩
    | _ => simp [applyVal] at h

theorem let_succ {n : Nat} (hc : CallSim T K pr ds n) (ha : ApplySim T K pr ds n) : LetSim T K pr ds (n + 1) := by
  intro on L ρ ρ' v w hρ hk h
  cases v with
  | lit l => simp only [evalLet] at h; cases h; exact ⟨_, by simp only [unV, evalLet], .lit l⟩
  | erased => simp only [evalLet] at h; cases h; exact ⟨_, by simp only [unV, evalLet], .erased⟩
  | ctor i as _ =>
    simp only [okV] at hk
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_live hρ hk h1
    split at h2
    · rename_i hl
      cases h2
      refine ⟨_, ?_, .ctor hvs⟩
      simp only [unV, evalLet]
      exact bind_eq_ok.mpr ⟨vs', e1, by rw [ite_eq_left (by rw [← hvs.length]; exact hl)]⟩
    · cases h2
  | oproj i x _ =>
    simp only [okV] at hk
    simp only [evalLet] at h
    split at h
    · rename_i ex
      obtain ⟨v', ex', hv⟩ := hρ.find hk ex
      cases hv with
      | ctor hos =>
        obtain ⟨u', eg, hu⟩ := hos.get (ofOption_eq_ok h)
        exact ⟨u', by simp only [unV, evalLet, ex', eg]; rfl, hu⟩
    · cases h
  | uproj i x _ =>
    simp only [okV] at hk
    simp only [evalLet] at h
    obtain ⟨e, hw⟩ := scalarAt_rel hρ hk h
    exact ⟨w, by simp only [unV, evalLet]; exact e, hw⟩
  | sproj m o x _ =>
    simp only [okV] at hk
    simp only [evalLet] at h
    obtain ⟨e, hw⟩ := scalarAt_rel hρ hk h
    exact ⟨w, by simp only [unV, evalLet]; exact e, hw⟩
  | fap f as _ =>
    simp only [okV] at hk
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_ok hρ on hk h1
    obtain ⟨w', e2, hw⟩ := hc _ _ _ _ hvs h2
    refine ⟨w', ?_, hw⟩
    simp only [unV, evalLet]
    exact bind_eq_ok.mpr ⟨vs', by cases on <;> exact e1, e2⟩
  | pap f as _ =>
    simp only [okV] at hk
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_ok hρ on hk h1
    split at h2
    · rename_i a har
      split at h2
      · rename_i hlt
        cases h2
        refine ⟨_, ?_, .pap hvs⟩
        simp only [unV, evalLet]
        refine bind_eq_ok.mpr ⟨vs', by cases on <;> exact e1, ?_⟩
        rw [arity?_un, har]
        simp only
        rw [ite_eq_left (by rw [← hvs.length]; exact hlt)]
      · cases h2
    · cases h2
  | fvar x as =>
    simp only [okV, Bool.and_eq_true] at hk
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_live hρ hk.2 h1
    split at h2
    · rename_i v0 ey
      obtain ⟨v0', ey', hv0⟩ := hρ.find hk.1 ey
      obtain ⟨w', e2, hw⟩ := ha _ _ _ _ _ hv0 hvs h2
      exact ⟨w', by simp only [unV, evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩, hw⟩
    · cases h2
  | _ => simp [evalLet] at h

theorem code_succ {n : Nat} (hc : CodeSim T K pr ds n) (hl : LetSim T K pr ds n) : CodeSim T K pr ds (n + 1) := by
  intro on L ρ ρ' c w hρ hk h
  cases c with
  | «let» d k =>
    simp only [okC, Bool.and_eq_true] at hk
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨a', e1, ha⟩ := hl on L _ _ _ _ hρ hk.1 h1
    obtain ⟨w', e2, hw⟩ := hc on L _ _ _ _ (.cons ha hρ) hk.2 h2
    exact ⟨w', by simp only [unC, evalCode]; exact bind_eq_ok.mpr ⟨a', e1, e2⟩, hw⟩
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [okC, Bool.and_eq_true] at hk
    simp only [evalCode] at h
    simp only [unC, evalCode]
    exact hc on L _ _ _ _ (.cons (.jp hρ hk.1) hρ) hk.2 h
  | jmp j as =>
    simp only [okC, Bool.and_eq_true] at hk
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_live hρ hk.2 h1
    split at h2
    · rename_i env ps body ej
      obtain ⟨v0', ej', hv0⟩ := hρ.find hk.1 ej
      cases hv0 with
      | jp hE hb =>
        split at h2
        · rename_i hlen
          obtain ⟨w', e2, hw⟩ := hc _ _ _ _ _ _ (bind_params hvs (by simpa using hlen) (by rw [marked_nil]; intro _ h; cases h) hE) hb h2
          refine ⟨w', ?_, hw⟩
          simp only [unC, evalCode]
          refine bind_eq_ok.mpr ⟨vs', e1, ?_⟩
          simp only [ej']
          rw [ite_eq_left (by rw [← hvs.length]; exact hlen)]
          exact e2
        · cases h2
    · cases h2
  | cases cs =>
    obtain ⟨tn, rt, x, ⟨l⟩⟩ := cs
    simp only [okC, okArr, Bool.and_eq_true] at hk
    rw [evalCode_cases] at h
    cases ex : IEnv.find? ρ x with
    | none => rw [ex] at h; cases h
    | some u =>
      obtain ⟨u', ex', hu⟩ := hρ.find hk.1 ex
      rw [ex] at h
      split at h
      · rename_i t ht
        split at h
        · rename_i c hcode
          obtain ⟨hcode', hch⟩ := altForTag_ok on hk.2 hcode
          obtain ⟨w', e, hw⟩ := hc on L _ _ _ _ hρ hch h
          refine ⟨w', ?_, hw⟩
          have ht' : (some u').bind tagOf = some t := by rw [← ht]; exact hu.tag
          simp only [unC, unArr]
          rw [evalCode_cases, ex', ht']
          simp only
          rw [hcode']
          exact e
        · cases h
      · cases h
  | «return» x =>
    simp only [okC] at hk
    simp only [evalCode] at h
    obtain ⟨v', ex', hv⟩ := hρ.find hk (ofOption_eq_ok h)
    exact ⟨v', by simp only [unC, evalCode, ex']; rfl, hv⟩
  | uset x i y k hp =>
    simp only [okC, Bool.and_eq_true] at hk
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', e1, hρ₁⟩ := setScalar_rel hρ hk.1.1 hk.1.2 h1
    obtain ⟨w', e2, hw⟩ := hc on L _ _ _ _ hρ₁ hk.2 h2
    exact ⟨w', by simp only [unC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | sset x i off y ty k hp =>
    simp only [okC, Bool.and_eq_true] at hk
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', e1, hρ₁⟩ := setScalar_rel hρ hk.1.1 hk.1.2 h1
    obtain ⟨w', e2, hw⟩ := hc on L _ _ _ _ hρ₁ hk.2 h2
    exact ⟨w', by simp only [unC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

/-- **The simulation**, for every set `K` and every table that passes the check. -/
theorem sim (hT : TabOK T ds) (hpr : NumPrims pr) : ∀ n : Nat, CodeSim T K pr ds n ∧ LetSim T K pr ds n ∧ CallSim T K pr ds n ∧ ApplySim T K pr ds n
  | 0 => ⟨fun _ _ _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ _ _ _ h => by simp [evalLet] at h,
      fun _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := sim hT hpr n
    exact ⟨code_succ h1 h2, let_succ h3 h4, call_succ hT hpr h1, apply_succ hT h3 h4⟩

theorem tab_ok {M : Std.HashMap Name (List Bool)} (h : ds.all (okDecl (tab M ds)) = true) : TabOK (tab M ds) ds where
  only f hf := by
    unfold tab
    split
    · have hn : ds.any (·.name == f) = false := by
        cases ha : ds.any (·.name == f) with
        | false => rfl
        | true =>
          obtain ⟨i, hi, hd⟩ := Array.any_eq_true.mp ha
          exact absurd hd (by simpa using Array.find?_eq_none.mp hf ds[i] (Array.getElem_mem hi))
      rw [hn]; rfl
    · rfl
  each d hd := Array.all_eq_true_iff_forall_mem.mp h d hd

end Sim

end Middle.Inline.Unread
