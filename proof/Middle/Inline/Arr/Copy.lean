import Middle.Inline.Hyd.Rel
import Middle.M4.KnownSim

/-!
# The code `let x := y` is removed

`globDsP` makes a constant once and gives it to the functions as a parameter; each use of the constant is then the copy `let x := g`, an application
without arguments. The gate for programs with arrays does not accept it. The pass `cpDs` removes the copies and writes `y` for `x`.

* `σ` is the list of the names replaced, `ap σ x` the name for `x`. A binding of `x` ends the replacement of `x` (`del`).
* `okC σ c`: no binding in `c` captures a name that `σ` writes (`fresh`), and `uset`, `sset` write only to variables that are not replaced: these
  bind their object again, so a copy of it and the object are two values after them. If one declaration fails the test, the program stays as it is.
* `W v v'`: the relation of a value of the source and one of the target: they are equal but for the code of join points.
* `cpDs_num`: the program returns the same number.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Arr.Copy

open LcnfProof (Res)
open LcnfProof.Impure
open Middle.Inline.Hyd (T TL ofOption_some mapM_cons_ok bindParams_nil bindParams_cons)
open Middle.M4 (Prims NumPrims progP ofOption_eq_ok)
open Middle.Known (find?_cons_eq find?_cons_ne)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

abbrev Su := List (FVarId × FVarId)

/-! ## The pass -/

/-- The name for `x`. -/
def ap : Su → FVarId → FVarId
  | [], x => x
  | (y, z) :: σ, x => if y == x then z else ap σ x

/-- Without the replacement of `x`. -/
def del (x : FVarId) (σ : Su) : Su := σ.filter fun e => !(e.1 == x)

def delAll : List FVarId → Su → Su
  | [], σ => σ
  | p :: ps, σ => delAll ps (del p σ)

/-- `σ` does not write `x`. -/
def fresh (x : FVarId) (σ : Su) : Bool := σ.all fun e => !(e.2 == x)

def freshAll : List FVarId → Su → Bool
  | [], _ => true
  | p :: ps, σ => fresh p σ && freshAll ps (del p σ)

def cpArg (σ : Su) : Arg .impure → Arg .impure
  | .fvar x => .fvar (ap σ x)
  | a => a

def cpArgs (σ : Su) (as : Array (Arg .impure)) : Array (Arg .impure) := as.map (cpArg σ)

def cpLV (σ : Su) : LetValue .impure → LetValue .impure
  | .ctor i as h => .ctor i (cpArgs σ as) h
  | .oproj i x h => .oproj i (ap σ x) h
  | .uproj i x h => .uproj i (ap σ x) h
  | .sproj n o x h => .sproj n o (ap σ x) h
  | .fap f as h => .fap f (cpArgs σ as) h
  | .pap f as h => .pap f (cpArgs σ as) h
  | .fvar x as => .fvar (ap σ x) (cpArgs σ as)
  | e => e

/-- The variable of which `e` is a copy. -/
def isCopy : LetValue .impure → Option FVarId
  | .fvar y ⟨[]⟩ => some y
  | _ => none

mutual
/-- The translation of code. -/
def cpC (σ : Su) : Code .impure → Code .impure
  | .let d k => match isCopy d.value with
    | some y => cpC ((d.fvarId, ap σ y) :: del d.fvarId σ) k
    | none => .let { d with value := cpLV σ d.value } (cpC (del d.fvarId σ) k)
  | .jp (.mk x n ps t v) k => .jp (.mk x n ps t (cpC (delAll (ps.toList.map (·.fvarId)) σ) v)) (cpC (del x σ) k)
  | .jmp j as => .jmp (ap σ j) (cpArgs σ as)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt (ap σ d) (cpAs σ alts))
  | .return x => .return (ap σ x)
  | .uset x i y k h => .uset x i (ap σ y) (cpC (del x σ) k) h
  | .sset x i off y ty k h => .sset x i off (ap σ y) ty (cpC (del x σ) k) h
  | c => c

def cpAs (σ : Su) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨cpAl σ l⟩

def cpAl (σ : Su) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => cpA σ a :: cpAl σ l

def cpA (σ : Su) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (cpC σ c) h
  | .ctorAlt i c h => .ctorAlt i (cpC σ c) h
  | .default c => .default (cpC σ c)
end

mutual
/-- The test of the translation. -/
def okC (σ : Su) : Code .impure → Bool
  | .let d k => match isCopy d.value with
    | some y => okC ((d.fvarId, ap σ y) :: del d.fvarId σ) k
    | none => fresh d.fvarId σ && okC (del d.fvarId σ) k
  | .jp (.mk x _ ps _ v) k => freshAll (ps.toList.map (·.fvarId)) σ && okC (delAll (ps.toList.map (·.fvarId)) σ) v && fresh x σ &&
      okC (del x σ) k
  | .cases (.mk _ _ _ alts) => okAs σ alts
  | .uset x _ _ k _ => ap σ x == x && fresh x σ && okC (del x σ) k
  | .sset x _ _ _ _ k _ => ap σ x == x && fresh x σ && okC (del x σ) k
  | _ => true

def okAs (σ : Su) : Array (Alt .impure) → Bool
  | ⟨l⟩ => okAl σ l

def okAl (σ : Su) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => okA σ a && okAl σ l

def okA (σ : Su) : Alt .impure → Bool
  | .alt _ _ c _ => okC σ c
  | .ctorAlt _ c _ => okC σ c
  | .default c => okC σ c
end

def cpDecl (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (cpC [] b)
    | e => e }

def okDecl (d : Decl .impure) : Bool := match d.value with
  | .code b => okC [] b
  | _ => true

/-- **The pass.** -/
def cpDs (ds : Array (Decl .impure)) : Array (Decl .impure) := if ds.all okDecl then ds.map cpDecl else ds

/-! ## The names -/

theorem ap_del {x y : FVarId} (h : x ≠ y) : ∀ σ : Su, ap (del x σ) y = ap σ y
  | [] => rfl
  | (a, b) :: σ => by
    simp only [del, List.filter_cons]
    by_cases e : a = x
    · subst e
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
      have h' : (a == y) = false := by simpa using h
      simp only [ap, h', Bool.false_eq_true, ite_false]
      exact ap_del h σ
    · have e' : (a == x) = false := by simpa using e
      simp only [e', Bool.not_false, ite_true, ap]
      split
      · rfl
      · exact ap_del h σ

theorem ap_del_self (x : FVarId) : ∀ σ : Su, ap (del x σ) x = x
  | [] => rfl
  | (a, b) :: σ => by
    simp only [del, List.filter_cons]
    by_cases e : a = x
    · subst e
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
      exact ap_del_self a σ
    · have e' : (a == x) = false := by simpa using e
      simp only [e', Bool.not_false, ite_true, ap, Bool.false_eq_true, ite_false]
      exact ap_del_self x σ

/-- A name that `σ` does not write is the name of no other variable. -/
theorem ap_ne {x y : FVarId} (h : x ≠ y) : ∀ {σ : Su}, fresh x σ = true → x ≠ ap σ y
  | [], _ => h
  | (a, b) :: σ, hf => by
    simp only [fresh, List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hf
    simp only [ap]
    split
    · exact Ne.symm hf.1
    · exact ap_ne h hf.2

/-! ## The relation of values -/

mutual
/-- The value `v'` of the target stands for `v`. -/
inductive W : IVal → IVal → Prop
  | erased : W .erased .erased
  | num (n : Nat) : W (.num n) (.num n)
  | str (s : String) : W (.str s) (.str s)
  | ctor {i : CtorInfo} {os os' : List IVal} {sc : List (Nat × Nat)} : WL os os' → W (.ctor i os sc) (.ctor i os' sc)
  | pap {f : Name} {as as' : List IVal} : WL as as' → W (.pap f as) (.pap f as')
  | jp {env env' : IEnv} {σ : Su} {ps : List FVarId} {b : Code .impure} : (∀ x, WO (env.find? x) (env'.find? (ap σ x))) →
      freshAll ps σ = true → okC (delAll ps σ) b = true → W (.jp env ps b) (.jp env' ps (cpC (delAll ps σ) b))
/-- `W` on lists of the same length. -/
inductive WL : List IVal → List IVal → Prop
  | nil : WL [] []
  | cons {v v' : IVal} {vs vs' : List IVal} : W v v' → WL vs vs' → WL (v :: vs) (v' :: vs')
/-- `W` on lookups. -/
inductive WO : Option IVal → Option IVal → Prop
  | none : WO none none
  | some {v v' : IVal} : W v v' → WO (some v) (some v')
end

/-- Related environments. -/
def WE (σ : Su) (ρ ρ' : IEnv) : Prop := ∀ x, WO (ρ.find? x) (ρ'.find? (ap σ x))

theorem WE.nil : WE [] [] [] := fun _ => .none

theorem WE.find {σ : Su} {ρ ρ' : IEnv} (h : WE σ ρ ρ') {x : FVarId} {v : IVal} (e : ρ.find? x = some v) :
    ∃ v', ρ'.find? (ap σ x) = some v' ∧ W v v' := by
  have := h x
  rw [e] at this
  generalize ρ'.find? (ap σ x) = o at this ⊢
  cases this with
  | some hv => exact ⟨_, rfl, hv⟩

theorem WE.cons {σ : Su} {ρ ρ' : IEnv} (h : WE σ ρ ρ') {v v' : IVal} (hv : W v v') {x : FVarId} (hx : fresh x σ = true) :
    WE (del x σ) ((x, v) :: ρ) ((x, v') :: ρ') := by
  intro y
  by_cases e : x = y
  · subst e; rw [ap_del_self, find?_cons_eq, find?_cons_eq]; exact .some hv
  · rw [ap_del e, find?_cons_ne e, find?_cons_ne (ap_ne e hx)]; exact h y

/-- A copy: only the source binds the variable. -/
theorem WE.copy {σ : Su} {ρ ρ' : IEnv} (h : WE σ ρ ρ') {v : IVal} {x y : FVarId} (hy : ρ.find? y = some v) :
    WE ((x, ap σ y) :: del x σ) ((x, v) :: ρ) ρ' := by
  intro z
  by_cases e : x = z
  · subst e
    rw [find?_cons_eq, ← hy]
    simp only [ap, beq_self_eq_true, ite_true]
    exact h y
  · have e' : (x == z) = false := by simpa using e
    rw [find?_cons_ne e]
    simp only [ap, e', Bool.false_eq_true, ite_false]
    rw [ap_del e]; exact h z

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

theorem WL.get : ∀ {vs vs' : List IVal}, WL vs vs' → ∀ {i : Nat} {v : IVal}, vs[i]? = some v → ∃ v', vs'[i]? = some v' ∧ W v v'
  | [], [], .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons hv _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, hv⟩
  | _ :: _, _ :: _, .cons _ h', i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact WL.get h' h

theorem WL.nums : ∀ {ns : List Nat} {vs' : List IVal}, WL (ns.map IVal.num) vs' → vs' = ns.map IVal.num
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hv h => by cases hv; rw [WL.nums h]; rfl

theorem W.lit (l : LitValue) : W (litVal l) (litVal l) := by
  cases l <;> first | exact .num _ | exact .str _

theorem W.tag {v v' : IVal} (h : W v v') : tagOf v' = tagOf v := by
  cases h <;> rfl

theorem WE.bindParams : ∀ {ps : List FVarId} {vs vs' : List IVal} {σ : Su} {ρ ρ' : IEnv}, ps.length = vs.length → WE σ ρ ρ' → WL vs vs' →
    freshAll ps σ = true → WE (delAll ps σ) (LcnfProof.Impure.bindParams ρ ps vs) (LcnfProof.Impure.bindParams ρ' ps vs')
  | [], _, _, _, _, _, _, h, _, _ => by rw [bindParams_nil, bindParams_nil]; exact h
  | _ :: _, [], _, _, _, _, hl, _, _, _ => by simp at hl
  | p :: ps, _ :: _, _ :: _, _, _, _, hl, h, .cons hv hvs, hf => by
    simp only [freshAll, Bool.and_eq_true] at hf
    rw [bindParams_cons, bindParams_cons]
    exact WE.bindParams (by simpa using hl) (h.cons hv hf.1) hvs hf.2

theorem freshAll_nil : ∀ ps : List FVarId, freshAll ps [] = true
  | [] => rfl
  | _ :: ps => freshAll_nil ps

theorem delAll_nil : ∀ ps : List FVarId, delAll ps [] = []
  | [] => rfl
  | _ :: ps => delAll_nil ps

theorem argVal_W {σ : Su} {ρ ρ' : IEnv} (hρ : WE σ ρ ρ') {a : Arg .impure} {v : IVal} (h : argVal ρ a = .ok v) :
    ∃ v', argVal ρ' (cpArg σ a) = .ok v' ∧ W v v' := by
  cases a with
  | fvar x =>
    obtain ⟨v', h1, h2⟩ := hρ.find (ofOption_eq_ok h)
    exact ⟨v', ofOption_some h1, h2⟩
  | erased => cases h; exact ⟨_, rfl, .erased⟩
  | type _ _ => cases h; exact ⟨_, rfl, .erased⟩

theorem argsL_W {σ : Su} {ρ ρ' : IEnv} (hρ : WE σ ρ ρ') : ∀ {as : List (Arg .impure)} {vs : List IVal}, as.mapM (argVal ρ) = .ok vs →
    ∃ vs', (as.map (cpArg σ)).mapM (argVal ρ') = .ok vs' ∧ WL vs vs'
  | [], _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    obtain ⟨v', h5, h6⟩ := argVal_W hρ h1
    obtain ⟨ws', h7, h8⟩ := argsL_W hρ h3
    exact ⟨v' :: ws', mapM_cons_ok h5 h7, .cons h6 h8⟩

theorem args_W {σ : Su} {ρ ρ' : IEnv} (hρ : WE σ ρ ρ') {as : Array (Arg .impure)} {vs : List IVal} (h : as.toList.mapM (argVal ρ) = .ok vs) :
    ∃ vs', (cpArgs σ as).toList.mapM (argVal ρ') = .ok vs' ∧ WL vs vs' := by
  rw [cpArgs, Array.toList_map]
  exact argsL_W hρ h

theorem scalarAt_W {σ : Su} {ρ ρ' : IEnv} (hρ : WE σ ρ ρ') {x : FVarId} {key : Nat} {v : IVal} (h : scalarAt (ρ.find? x) key = .ok v) :
    ∃ v', scalarAt (ρ'.find? (ap σ x)) key = .ok v' ∧ W v v' := by
  cases e : ρ.find? x with
  | none => rw [e] at h; cases h
  | some u =>
    rw [e] at h
    obtain ⟨u', e', hu⟩ := hρ.find e
    rw [e']
    cases hu with
    | ctor _ =>
      simp only [scalarAt] at h ⊢
      obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp (ofOption_eq_ok h)
      subst h2
      exact ⟨_, h, .num _⟩
    | _ => cases h

theorem setScalar_W {σ : Su} {ρ ρ' : IEnv} (hρ : WE σ ρ ρ') {x y : FVarId} {key : Nat} {ρ1 : IEnv} (hx : ap σ x = x)
    (h : setScalar ρ x y key = .ok ρ1) :
    ∃ u u', ρ1 = (x, u) :: ρ ∧ setScalar ρ' x (ap σ y) key = .ok ((x, u') :: ρ') ∧ W u u' := by
  unfold setScalar at h ⊢
  split at h
  · rename_i i os sc m hxv hy
    cases h
    obtain ⟨u', hx', hu⟩ := hρ.find hxv
    obtain ⟨m', hy', hm⟩ := hρ.find hy
    rw [hx] at hx'
    rw [hx', hy']
    cases hm
    cases hu with
    | ctor h2 => exact ⟨_, _, rfl, rfl, .ctor h2⟩
  · cases h

/-! ## The translated program -/

variable {pr : Prims} {ds : Array (Decl .impure)}

abbrev PS (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr ds
abbrev PT (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr (ds.map cpDecl)

theorem decl?_cp (f : Name) : (PT pr ds).decl? f = ((PS pr ds).decl? f).map cpDecl := by
  simp only [PS, PT, progP, Array.find?_map]
  congr 1

theorem arity?_cp (f : Name) : (PT pr ds).arity? f = (PS pr ds).arity? f := by
  unfold IProg.arity?
  rw [decl?_cp]
  cases (PS pr ds).decl? f <;> rfl

theorem ok_decl (hok : ds.all okDecl = true) {f : Name} {d : Decl .impure} (h : (PS pr ds).decl? f = some d) : okDecl d = true := by
  have h : ds.find? (·.name == f) = some d := h
  exact Array.all_eq_true_iff_forall_mem.mp hok d (Array.mem_of_find?_eq_some h)

theorem ctorSel_cp (σ : Su) (t : Nat) : ∀ l : List (Alt .impure), okAl σ l = true →
    (l.map (cpA σ)).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (cpC σ) ∧
    (∀ c, l.findSome? (ctorSel t) = some c → okC σ c = true)
  | [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | a :: l, h => by
    simp only [okAl, Bool.and_eq_true] at h
    have ih := ctorSel_cp σ t l h.2
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c _ =>
      simp only [List.map_cons, cpA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp only [e, ite_true]
        exact ⟨rfl, fun c' hc => by cases hc; simpa only [okA] using h.1⟩
      · simp only [e, Bool.false_eq_true, ite_false]
        exact ih
    | default c =>
      simp only [List.map_cons, cpA, List.findSome?_cons, ctorSel]
      exact ih

theorem defSel_cp (σ : Su) : ∀ l : List (Alt .impure), okAl σ l = true →
    (l.map (cpA σ)).findSome? defSel = (l.findSome? defSel).map (cpC σ) ∧ (∀ c, l.findSome? defSel = some c → okC σ c = true)
  | [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | a :: l, h => by
    simp only [okAl, Bool.and_eq_true] at h
    have ih := defSel_cp σ l h.2
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c _ =>
      simp only [List.map_cons, cpA, List.findSome?_cons, defSel]
      exact ih
    | default c =>
      simp only [List.map_cons, cpA, List.findSome?_cons, defSel]
      exact ⟨rfl, fun c' hc => by cases hc; simpa only [okA] using h.1⟩

theorem cpAl_map (σ : Su) : ∀ l : List (Alt .impure), cpAl σ l = l.map (cpA σ)
  | [] => by simp only [cpAl, List.map_nil]
  | a :: l => by simp only [cpAl, List.map_cons, cpAl_map σ l]

theorem altForTag_cp {σ : Su} {t : Nat} {l : List (Alt .impure)} {c : Code .impure} (hok : okAl σ l = true) (h : altForTag l t = some c) :
    altForTag (cpAl σ l) t = some (cpC σ c) ∧ okC σ c = true := by
  rw [altForTag_eq] at h ⊢
  rw [cpAl_map, (ctorSel_cp σ t l hok).1, (defSel_cp σ l hok).1]
  cases e : l.findSome? (ctorSel t) with
  | some c' =>
    rw [e] at h; cases h
    exact ⟨rfl, (ctorSel_cp σ t l hok).2 _ e⟩
  | none =>
    rw [e] at h
    have h : l.findSome? defSel = some c := h
    exact ⟨by rw [h]; rfl, (defSel_cp σ l hok).2 _ h⟩

/-! ## The simulation -/

def SmC (P P' : IProg) (n : Nat) : Prop := ∀ σ c ρ ρ' v, evalCode P n ρ c = .ok v → WE σ ρ ρ' → okC σ c = true →
  ∃ v', T P' ρ' (cpC σ c) v' ∧ W v v'
def SmL (P P' : IProg) (n : Nat) : Prop := ∀ σ e ρ ρ' v, evalLet P n ρ e = .ok v → WE σ ρ ρ' → ∃ v', TL P' ρ' (cpLV σ e) v' ∧ W v v'
def SmF (P P' : IProg) (n : Nat) : Prop := ∀ f vs vs' v, callDecl P n f vs = .ok v → WL vs vs' →
  ∃ v', (∃ m, callDecl P' m f vs' = .ok v') ∧ W v v'
def SmA (P P' : IProg) (n : Nat) : Prop := ∀ u u' vs vs' v, applyVal P n u vs = .ok v → W u u' → WL vs vs' →
  ∃ v', (∃ m, applyVal P' m u' vs' = .ok v') ∧ W v v'

theorem call_cp (hpr : NumPrims pr) (hok : ds.all okDecl = true) {n : Nat} (ih : SmC (PS pr ds) (PT pr ds) n) :
    SmF (PS pr ds) (PT pr ds) (n + 1) := by
  intro f vs vs' v h hvs
  simp only [callDecl] at h
  cases hd : (PS pr ds).decl? f with
  | none =>
    rw [hd] at h
    have hd' : (PT pr ds).decl? f = none := by rw [decl?_cp, hd]; rfl
    simp only at h
    split at h
    · rename_i ar g hp
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := hpr f ar g hp _ _ hg
        obtain rfl := WL.nums hvs
        refine ⟨_, ⟨1, ?_⟩, .num m⟩
        have hp' : (PT pr ds).prim? f = some (ar, g) := hp
        simp only [callDecl, hd', hp', hl, ite_true]
        exact h
      · cases h
    · cases h
  | some d =>
    rw [hd] at h
    have hd' : (PT pr ds).decl? f = some (cpDecl d) := by rw [decl?_cp, hd]; rfl
    have hokd := ok_decl hok hd
    simp only at h
    split at h
    · rename_i b hb
      split at h
      · rename_i hl
        have hlen : (declParams d).length = vs.length := by simpa [declParams] using eq_of_beq hl
        have hb1 : okC [] b = true := by simpa only [okDecl, hb] using hokd
        have hE := WE.bindParams hlen WE.nil hvs (freshAll_nil _)
        rw [delAll_nil] at hE
        obtain ⟨v', ⟨m, hm⟩, hv⟩ := ih [] b _ _ _ h hE hb1
        refine ⟨v', ⟨m + 1, ?_⟩, hv⟩
        have hb' : (cpDecl d).value = .code (cpC [] b) := by simp [cpDecl, hb]
        have hl' : (d.params.size == vs'.length) = true := by rw [← hvs.length]; exact hl
        simp only [callDecl, hd', hb']
        show (if (d.params.size == vs'.length) = true then _ else _) = _
        rw [hl']
        exact hm
      · cases h
    · cases h

theorem app_cp {n : Nat} (ihF : SmF (PS pr ds) (PT pr ds) n) (ihA : SmA (PS pr ds) (PT pr ds) n) :
    SmA (PS pr ds) (PT pr ds) (n + 1) := by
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
        have har' : (PT pr ds).arity? f = some ar := by rw [arity?_cp]; exact har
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

theorem let_cp {n : Nat} (ihF : SmF (PS pr ds) (PT pr ds) n) (ihA : SmA (PS pr ds) (PT pr ds) n) :
    SmL (PS pr ds) (PT pr ds) (n + 1) := by
  intro σ e ρ ρ' v h hρ
  cases e with
  | lit l => simp only [evalLet] at h; cases h; exact ⟨_, ⟨1, by simp only [cpLV, evalLet]⟩, .lit l⟩
  | erased => simp only [evalLet] at h; cases h; exact ⟨_, ⟨1, by simp only [cpLV, evalLet]⟩, .erased⟩
  | ctor i as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    split at h2
    · rename_i hl
      cases h2
      obtain ⟨vs', h3, h4⟩ := args_W hρ h1
      refine ⟨_, ⟨1, ?_⟩, .ctor h4⟩
      simp only [cpLV, evalLet, argVals]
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
      | ctor h3 =>
        obtain ⟨v', h4, h5⟩ := h3.get (ofOption_eq_ok h)
        refine ⟨v', ⟨1, ?_⟩, h5⟩
        simp only [cpLV, evalLet, h1]
        exact ofOption_some h4
    · cases h
  | uproj i x _ =>
    simp only [evalLet] at h
    obtain ⟨v', h1, h2⟩ := scalarAt_W hρ h
    exact ⟨v', ⟨1, by simp only [cpLV, evalLet]; exact h1⟩, h2⟩
  | sproj m o x _ =>
    simp only [evalLet] at h
    obtain ⟨v', h1, h2⟩ := scalarAt_W hρ h
    exact ⟨v', ⟨1, by simp only [cpLV, evalLet]; exact h1⟩, h2⟩
  | fap f as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := args_W hρ h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihF _ _ _ _ h2 h4
    exact ⟨v', ⟨m + 1, by simp only [cpLV, evalLet, argVals]; rw [h3]; exact h5⟩, h6⟩
  | pap f as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := args_W hρ h1
    split at h2
    · rename_i ar har
      have har' : (PT pr ds).arity? f = some ar := by rw [arity?_cp]; exact har
      split at h2
      · rename_i hl
        cases h2
        refine ⟨_, ⟨1, ?_⟩, .pap h4⟩
        rw [h4.length] at hl
        simp only [cpLV, evalLet, argVals]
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
      simp only [cpLV, evalLet, argVals]
      rw [h3]
      show (match ρ'.find? (ap σ x) with | some v => applyVal (PT pr ds) m v vs' | none => .stuck) = _
      rw [h5]
      exact h7
    · cases h2
  | _ => simp only [evalLet] at h; cases h

/-- The value of a copy is that of its variable. -/
theorem copy_val {P : IProg} {n : Nat} {ρ : IEnv} {e : LetValue .impure} {y : FVarId} {v : IVal} (he : isCopy e = some y)
    (h : evalLet P n ρ e = .ok v) : ρ.find? y = some v := by
  unfold isCopy at he
  split at he
  · cases he
    cases n with
    | zero => simp only [evalLet] at h; cases h
    | succ n =>
      simp only [evalLet, argVals] at h
      obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
      cases h1
      split at h2
      · rename_i u hx
        cases n with
        | zero => simp only [applyVal] at h2; cases h2
        | succ n =>
          have h2 : applyVal P (n + 1) u [] = .ok v := h2
          rw [applyVal_nil] at h2; cases h2; exact hx
      · cases h2
  · cases he

theorem code_cp {n : Nat} (ihC : SmC (PS pr ds) (PT pr ds) n) (ihL : SmL (PS pr ds) (PT pr ds) n) :
    SmC (PS pr ds) (PT pr ds) (n + 1) := by
  intro σ c ρ ρ' v h hρ hok
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨u, h1, h2⟩ := bind_eq_ok.mp h
    cases hc : isCopy d.value with
    | some y =>
      simp only [okC, hc] at hok
      obtain ⟨v', h5, h6⟩ := ihC _ _ _ _ _ h2 (hρ.copy (copy_val hc h1)) hok
      exact ⟨v', by simp only [cpC, hc]; exact h5, h6⟩
    | none =>
      simp only [okC, hc, Bool.and_eq_true] at hok
      obtain ⟨u', h3, h4⟩ := ihL σ _ _ _ _ h1 hρ
      obtain ⟨v', h5, h6⟩ := ihC _ _ _ _ _ h2 (hρ.cons h4 hok.1) hok.2
      exact ⟨v', by simp only [cpC, hc]; exact T.let h3 h5, h6⟩
  | jp d k =>
    obtain ⟨j, bn, ps, ty, b⟩ := d
    simp only [evalCode] at h
    simp only [okC, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hok
    obtain ⟨v', h1, h2⟩ := ihC (del j σ) _ _ _ _ h (hρ.cons (.jp hρ o1 o2) o3) o4
    exact ⟨v', by simp only [cpC]; exact T.jp h1, h2⟩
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
        | jp h7 h8 h8' =>
          obtain ⟨v', h9, h10⟩ := ihC _ _ _ _ _ h2 (WE.bindParams hl h7 h4 h8) h8'
          exact ⟨v', by simp only [cpC]; exact T.jmp h5 h3 (hl.trans h4.length) h9, h10⟩
      · cases h2
    · cases h2
  | cases cs =>
    obtain ⟨tn, rt, z, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    simp only [okC, okAs] at hok
    split at h
    · rename_i t ht
      obtain ⟨u, hz, ht⟩ := Option.bind_eq_some_iff.mp ht
      split at h
      · rename_i code ha
        obtain ⟨h1, h1'⟩ := altForTag_cp hok ha
        obtain ⟨u', h2, h3⟩ := hρ.find hz
        obtain ⟨v', h4, h5⟩ := ihC σ _ _ _ _ h hρ h1'
        exact ⟨v', by simp only [cpC, cpAs]; exact T.cases h2 (h3.tag.trans ht) h1 h4, h5⟩
      · cases h
    · cases h
  | «return» x =>
    rw [evalCode_return] at h
    obtain ⟨v', h1, h2⟩ := hρ.find (ofOption_eq_ok h)
    exact ⟨v', by simp only [cpC]; exact T.return h1, h2⟩
  | uset x i y k _ =>
    simp only [evalCode] at h
    simp only [okC, Bool.and_eq_true] at hok
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', rfl, h3, h4⟩ := setScalar_W hρ (eq_of_beq hok.1.1) h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihC _ _ _ _ _ h2 (hρ.cons h4 hok.1.2) hok.2
    exact ⟨v', ⟨m + 1, by simp only [cpC, evalCode]; rw [h3]; exact h5⟩, h6⟩
  | sset x i o y _ k _ =>
    simp only [evalCode] at h
    simp only [okC, Bool.and_eq_true] at hok
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', rfl, h3, h4⟩ := setScalar_W hρ (eq_of_beq hok.1.1) h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihC _ _ _ _ _ h2 (hρ.cons h4 hok.1.2) hok.2
    exact ⟨v', ⟨m + 1, by simp only [cpC, evalCode]; rw [h3]; exact h5⟩, h6⟩
  | _ => simp only [evalCode] at h; cases h

/-- **The simulation** at every fuel. -/
theorem cp_all (hpr : NumPrims pr) (hok : ds.all okDecl = true) : ∀ n, SmC (PS pr ds) (PT pr ds) n ∧ SmL (PS pr ds) (PT pr ds) n ∧
    SmF (PS pr ds) (PT pr ds) n ∧ SmA (PS pr ds) (PT pr ds) n
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ h; simp only [evalCode] at h; cases h
    · intro _ _ _ _ _ h; simp only [evalLet] at h; cases h
    · intro _ _ _ _ h; simp only [callDecl] at h; cases h
    · intro _ _ _ _ _ h; simp only [applyVal] at h; cases h
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := cp_all hpr hok n
    exact ⟨code_cp h1 h2, let_cp h3 h4, call_cp hpr hok h1, app_cp h3 h4⟩

/-- **The pass keeps the number that the program returns.** -/
theorem cpDs_num (hpr : NumPrims pr) (ds : Array (Decl .impure)) {f : Name} {n : Nat}
    (h : ∃ k, evalDecl (progP pr ds) k f = .ok (.num n)) : ∃ k, evalDecl (progP pr (cpDs ds)) k f = .ok (.num n) := by
  unfold cpDs
  split
  · rename_i hok
    obtain ⟨k, h⟩ := h
    unfold evalDecl at h
    split at h
    · rename_i d hd
      have hd' : (progP pr (ds.map cpDecl)).decl? f = some (cpDecl d) := by rw [decl?_cp, hd]; rfl
      split at h
      · rename_i b hb
        split at h
        · rename_i hp
          have hb1 : okC [] b = true := by simpa only [okDecl, hb] using ok_decl hok hd
          obtain ⟨v', ⟨m, h1⟩, h2⟩ := (cp_all hpr hok k).1 [] b _ _ _ h WE.nil hb1
          cases h2
          have hb' : (cpDecl d).value = .code (cpC [] b) := by simp [cpDecl, hb]
          have hp' : (cpDecl d).params.isEmpty = true := hp
          exact ⟨m, by simp only [evalDecl, hd', hb', hp', ite_true]; exact h1⟩
        · cases h
      · cases h
    · cases h
  · exact h

end Middle.Inline.Arr.Copy
