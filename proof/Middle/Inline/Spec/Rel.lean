import Middle.M4.KnownSim
import Middle.Inline.Spec.Defs

/-!
# Specialisation on function arguments: what is known is true

* `TV ρ t v`: the value `v` is what the tree `t` says, in the environment `ρ`. `Inv K ρ`: what `K` says holds in `ρ`.
* `symC_ok`: the result of a function that only builds closures is what `symC` says.
* `callOf_ok`, `papOf_ok`: what an application of a known partial application evaluates to.
* `kvOf_ok`, `Inv.bindK`: what is known after a `let` is true.

All facts are about the source program `P` and its values. The target may have a partial application of a copy where the source has one of the function.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Spec

open LcnfProof.Impure
open Middle.Known (find?_cons_eq find?_cons_ne mapM_argVal_length argVal_cons_ne)

/-! ## Values of trees -/

mutual
/-- The value `v` is what the tree says, in `ρ`. -/
inductive TV (ρ : IEnv) : KT → IVal → Prop
  | var {a : Ar} {v : IVal} : argVal ρ a = .ok v → TV ρ (.var a) v
  | pap {f : Name} {ts : List KT} {vs : List IVal} : TVs ρ ts vs → TV ρ (.pap f ts) (.pap f vs)
  | ctor {i : CtorInfo} {ts : List KT} {vs : List IVal} : TVs ρ ts vs → TV ρ (.ctor i ts) (.ctor i vs [])
/-- `TV` on lists. -/
inductive TVs (ρ : IEnv) : List KT → List IVal → Prop
  | nil : TVs ρ [] []
  | cons {t : KT} {ts : List KT} {v : IVal} {vs : List IVal} : TV ρ t v → TVs ρ ts vs → TVs ρ (t :: ts) (v :: vs)
end

/-- What `K` says holds in `ρ`. -/
def Inv (K : KEnv) (ρ : IEnv) : Prop := ∀ x t, (x, t) ∈ K → ∃ v, ρ.find? x = some v ∧ TV ρ t v

mutual
/-- A binding of a variable that the tree does not have changes nothing. -/
theorem TV.cons {ρ : IEnv} {x : FVarId} (w : IVal) : ∀ {t : KT} {v : IVal}, TV ρ t v → t.has x = false → TV ((x, w) :: ρ) t v
  | .var a, _, .var h, hx => .var (by rw [argVal_cons_ne (by cases a <;> exact hx)]; exact h)
  | .pap _ _, _, .pap h, hx => .pap (TVs.consE w h (by simpa only [KT.has] using hx))
  | .ctor _ _, _, .ctor h, hx => .ctor (TVs.consE w h (by simpa only [KT.has] using hx))
theorem TVs.consE {ρ : IEnv} {x : FVarId} (w : IVal) : ∀ {ts : List KT} {vs : List IVal}, TVs ρ ts vs → hasL x ts = false →
    TVs ((x, w) :: ρ) ts vs
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h h', hx => by
    simp only [hasL, Bool.or_eq_false_iff] at hx
    exact .cons (TV.cons w h hx.1) (TVs.consE w h' hx.2)
end

theorem TVs.append {ρ : IEnv} : ∀ {ts ts' : List KT} {vs vs' : List IVal}, TVs ρ ts vs → TVs ρ ts' vs' →
    TVs ρ (ts ++ ts') (vs ++ vs')
  | [], _, [], _, .nil, h => h
  | _ :: _, _, _ :: _, _, .cons h h', h'' => .cons h (TVs.append h' h'')

theorem TVs.length {ρ : IEnv} : ∀ {ts : List KT} {vs : List IVal}, TVs ρ ts vs → vs.length = ts.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [TVs.length h]

theorem TVs.get {ρ : IEnv} : ∀ {ts : List KT} {vs : List IVal}, TVs ρ ts vs → ∀ {i : Nat} {t : KT} {v : IVal}, ts[i]? = some t →
    vs[i]? = some v → TV ρ t v
  | [], [], .nil, _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, .cons h _, 0, _, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1; subst h2; exact h
  | _ :: _, _ :: _, .cons _ h, i + 1, _, _, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2; exact TVs.get h h1 h2

/-! ## Arguments as trees -/

theorem tvs_vars {ρ : IEnv} : ∀ {l : List Ar} {vs : List IVal}, l.mapM (argVal ρ) = .ok vs → TVs ρ (l.map .var) vs
  | [], _, h => by cases h; exact .nil
  | a :: l, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    exact .cons (.var h1) (tvs_vars h3)

theorem mapM_cons_ok {ρ : IEnv} {a : Ar} {l : List Ar} {v : IVal} {vs : List IVal} (h1 : argVal ρ a = .ok v)
    (h2 : l.mapM (argVal ρ) = .ok vs) : (a :: l).mapM (argVal ρ) = .ok (v :: vs) := by
  rw [List.mapM_cons]
  exact bind_eq_ok.mpr ⟨v, h1, bind_eq_ok.mpr ⟨vs, h2, rfl⟩⟩

theorem mapM_append_ok {ρ : IEnv} : ∀ {l l' : List Ar} {vs vs' : List IVal}, l.mapM (argVal ρ) = .ok vs →
    l'.mapM (argVal ρ) = .ok vs' → (l ++ l').mapM (argVal ρ) = .ok (vs ++ vs')
  | [], _, _, _, h, h' => by cases h; exact h'
  | a :: l, l', vs, vs', h, h' => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    exact mapM_cons_ok h1 (mapM_append_ok h3 h')

theorem argsOf_vars : ∀ l : List Ar, argsOf (l.map .var) = some l
  | [] => rfl
  | a :: l => by simp [argsOf, argsOf_vars l]

/-- Trees that are all arguments have the values of the arguments. -/
theorem argsOf_ok {ρ : IEnv} : ∀ {ts : List KT} {as : List Ar} {vs : List IVal}, argsOf ts = some as → TVs ρ ts vs →
    as.mapM (argVal ρ) = .ok vs
  | [], _, [], h, .nil => by cases h; rfl
  | .var a :: ts, _, _ :: _, h, .cons (.var h1) h2 => by
    simp only [argsOf, Option.map_eq_some_iff] at h
    obtain ⟨l, h, rfl⟩ := h
    exact mapM_cons_ok h1 (argsOf_ok h h2)
  | .pap _ _ :: _, _, _, h, _ => by cases h
  | .ctor _ _ :: _, _, _, h, _ => by cases h

/-! ## Lookups -/

theorem lookupK_mem {K : KEnv} {y : FVarId} {t : KT} (h : lookupK K y = some t) : (y, t) ∈ K := by
  unfold lookupK at h
  obtain ⟨⟨y', t'⟩, he, he2⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some he
  have h2 := List.find?_some he
  simp only [beq_iff_eq] at h2
  cases he2
  subst h2
  exact h1

theorem lookupK_cons_eq {x : FVarId} {t : KT} {K : KEnv} : lookupK ((x, t) :: K) x = some t := by
  simp [lookupK]

theorem lookupK_cons_ne {x y : FVarId} {t : KT} {K : KEnv} (h : x ≠ y) : lookupK ((x, t) :: K) y = lookupK K y := by
  simp [lookupK, h]

theorem lookupK_append {K K' : KEnv} {y : FVarId} : lookupK (K ++ K') y = (lookupK K y).or (lookupK K' y) := by
  unfold lookupK
  rw [List.find?_append]
  cases List.find? (fun a => a.1 == y) K <;> rfl

theorem Inv.lookup {K : KEnv} {ρ : IEnv} (h : Inv K ρ) {y : FVarId} {t : KT} (hl : lookupK K y = some t) :
    ∃ v, ρ.find? y = some v ∧ TV ρ t v := h y t (lookupK_mem hl)

/-- The known value of a variable is its value. -/
theorem TV.res {K : KEnv} {ρ : IEnv} (hK : Inv K ρ) {t : KT} {v : IVal} (h : TV ρ t v) : TV ρ (res K t) v := by
  cases h with
  | @var a v h1 =>
    cases a with
    | fvar x =>
      simp only [Spec.res]
      cases hl : lookupK K x with
      | none => exact .var h1
      | some t =>
        obtain ⟨v', e, ht⟩ := hK.lookup hl
        simp only [argVal, e] at h1
        cases h1
        exact ht
    | _ => exact .var h1
  | pap h => exact .pap h
  | ctor h => exact .ctor h

/-! ## The invariant after a binding -/

theorem Inv.nil (ρ : IEnv) : Inv [] ρ := fun _ _ h => by cases h

theorem mem_kill {x : FVarId} {K : KEnv} {e : FVarId × KT} : e ∈ Spec.kill x K ↔ e ∈ K ∧ e.1 ≠ x ∧ e.2.has x = false := by
  simp [Spec.kill, List.mem_filter, bne_iff_ne]

theorem Inv.kill {K : KEnv} {ρ : IEnv} (h : Inv K ρ) (x : FVarId) (w : IVal) : Inv (Spec.kill x K) ((x, w) :: ρ) := by
  intro y t hm
  obtain ⟨hm, hy, ht⟩ := mem_kill.mp hm
  obtain ⟨v, e, hv⟩ := h y t hm
  exact ⟨v, by rw [find?_cons_ne (Ne.symm hy)]; exact e, hv.cons w ht⟩

theorem mem_killAll : ∀ {ps : List FVarId} {K : KEnv} {e : FVarId × KT}, e ∈ Spec.killAll ps K →
    e ∈ K ∧ ∀ p ∈ ps, e.1 ≠ p ∧ e.2.has p = false
  | [], _, _, h => ⟨h, fun _ hp => by simp at hp⟩
  | p :: ps, K, e, h => by
    obtain ⟨h1, h2⟩ := mem_killAll (ps := ps) h
    obtain ⟨h3, h4⟩ := mem_kill.mp h1
    refine ⟨h3, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h4
    · exact h2 q hq

/-- Bindings of variables that the tree does not have. -/
theorem TV.append {ρ : IEnv} {t : KT} {v : IVal} (h : TV ρ t v) : ∀ {δ : IEnv}, (∀ q ∈ δ, t.has q.1 = false) → TV (δ ++ ρ) t v
  | [], _ => h
  | (x, w) :: _, hd => TV.cons w (TV.append h fun q hq => hd q (List.mem_cons_of_mem _ hq)) (hd (x, w) List.mem_cons_self)

theorem Inv.killAll {K : KEnv} {ρ : IEnv} (h : Inv K ρ) (ps : List FVarId) (vs : List IVal) :
    Inv (Spec.killAll ps K) (bindParams ρ ps vs) := by
  intro y t hm
  obtain ⟨hm, hp⟩ := mem_killAll hm
  obtain ⟨v, e, hv⟩ := h y t hm
  have hq : ∀ q ∈ (ps.zip vs).reverse, q.1 ∈ ps := fun q hq => (List.of_mem_zip (List.mem_reverse.mp hq)).1
  refine ⟨v, ?_, hv.append fun q h => (hp q.1 (hq q h)).2⟩
  unfold bindParams
  rw [Middle.Known.find?_append_notin fun q h => (hp q.1 (hq q h)).1.symm]
  exact e

/-! ## The result of a function that only builds closures -/

/-- `E` has the trees of the values of `σ`, over the variables of `ρ`. -/
def EnvT (ρ σ : IEnv) (E : KEnv) : Prop := ∀ x v, σ.find? x = some v → ∃ t, lookupK E x = some t ∧ TV ρ t v

theorem EnvT.cons {ρ σ : IEnv} {E : KEnv} (h : EnvT ρ σ E) {x : FVarId} {t : KT} {v : IVal} (ht : TV ρ t v) :
    EnvT ρ ((x, v) :: σ) ((x, t) :: E) := by
  intro y w hw
  by_cases e : x = y
  · subst e
    rw [find?_cons_eq] at hw
    cases hw
    exact ⟨t, lookupK_cons_eq, ht⟩
  · rw [find?_cons_ne e] at hw
    obtain ⟨t', h1, h2⟩ := h y w hw
    exact ⟨t', by rw [lookupK_cons_ne e]; exact h1, h2⟩

theorem symArg_ok {ρ σ : IEnv} {E : KEnv} (h : EnvT ρ σ E) {a : Ar} {v : IVal} (ha : argVal σ a = .ok v) : TV ρ (symArg E a) v := by
  cases a with
  | fvar x =>
    simp only [argVal] at ha
    obtain ⟨t, h1, h2⟩ := h x v (Middle.M4.ofOption_eq_ok ha)
    simp only [symArg, res, h1, Option.getD_some]
    exact h2
  | _ => exact .var ha

theorem symArgs_ok {ρ σ : IEnv} {E : KEnv} (h : EnvT ρ σ E) : ∀ {l : List Ar} {vs : List IVal}, l.mapM (argVal σ) = .ok vs →
    TVs ρ (l.map (symArg E)) vs
  | [], _, hl => by cases hl; exact .nil
  | a :: l, vs, hl => by
    rw [List.mapM_cons] at hl
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp hl
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    exact .cons (symArg_ok h h1) (symArgs_ok h h3)

theorem evalLet_ctor {P : IProg} {n : Nat} {ρ : IEnv} {i : CtorInfo} {zs : Array Ar} {hp : (.impure : Purity) = .impure} {a : IVal}
    (h : evalLet P n ρ (.ctor i zs hp) = .ok a) : ∃ us, a = .ctor i us [] ∧ argVals ρ zs = .ok us := by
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

theorem specLV_ctor (T : Table) (P : IProg) (K : KEnv) (i : CtorInfo) (as : Array Ar) (hp : (.impure : Purity) = .impure) :
    specLV T P K (.ctor i as hp) = .ctor i as hp := by
  simp [specLV, callOf, papOf]

/-- **The result of a function that only builds closures** is what `symC` says. -/
theorem symC_ok {P : IProg} {ρ : IEnv} : ∀ {n : Nat} {b : Cd} {E : KEnv} {t : KT} {σ : IEnv} {w : IVal},
    symC E b = some t → EnvT ρ σ E → evalCode P n σ b = .ok w → TV ρ t w
  | 0, _, _, _, _, _, _, _, hw => by simp [evalCode] at hw
  | n + 1, b, E, t, σ, w, h, hE, hw => by
    cases b with
    | «let» d k =>
      obtain ⟨x, nm, ty, v⟩ := d
      cases v with
      | pap f as hp =>
        simp only [symC] at h
        split at h
        · simp only [evalCode] at hw
          obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp hw
          obtain ⟨us, rfl, hus⟩ := Middle.M4.Known.evalLet_pap h1
          exact symC_ok h (hE.cons (.pap (symArgs_ok hE hus))) h2
        · cases h
      | ctor i as hp =>
        simp only [symC] at h
        split at h
        · simp only [evalCode] at hw
          obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp hw
          obtain ⟨us, rfl, hus⟩ := evalLet_ctor h1
          exact symC_ok h (hE.cons (.ctor (symArgs_ok hE hus))) h2
        · cases h
      | _ => simp [symC] at h
    | «return» x =>
      simp only [evalCode] at hw
      obtain ⟨t', h1, h2⟩ := hE x w (Middle.M4.ofOption_eq_ok hw)
      simp only [symC, h1] at h
      cases t' with
      | var _ => cases h
      | pap _ _ => cases h; exact h2
      | ctor _ _ => cases h; exact h2
    | _ => simp [symC] at h

theorem envT_params {ρ : IEnv} : ∀ {ps : List FVarId} {ts : List KT} {vs : List IVal}, TVs ρ ts vs →
    EnvT ρ (ps.zip vs).reverse (ps.zip ts).reverse := by
  -- both lists bind the same variables
  have key : ∀ (ps : List FVarId) (ts : List KT) (vs : List IVal), TVs ρ ts vs → ∀ x,
      (IEnv.find? (ps.zip vs).reverse x = none ∧ lookupK (ps.zip ts).reverse x = none) ∨
        ∃ t v, IEnv.find? (ps.zip vs).reverse x = some v ∧ lookupK (ps.zip ts).reverse x = some t ∧ TV ρ t v := by
    intro ps
    induction ps with
    | nil => intro ts vs _ x; exact .inl ⟨rfl, rfl⟩
    | cons p ps ih =>
      intro ts vs h x
      cases h with
      | nil => exact .inl ⟨rfl, rfl⟩
      | @cons t ts v vs ht h =>
        simp only [List.zip_cons_cons, List.reverse_cons, Middle.LPure.find?_append, lookupK_append]
        rcases ih ts vs h x with ⟨h1, h2⟩ | ⟨t', v', h1, h2, h3⟩
        · rw [h1, h2]
          simp only [Option.none_or]
          by_cases e : p = x
          · subst e
            exact .inr ⟨t, v, find?_cons_eq, lookupK_cons_eq, ht⟩
          · exact .inl ⟨find?_cons_ne e, lookupK_cons_ne e⟩
        · rw [h1, h2]
          exact .inr ⟨t', v', rfl, rfl, h3⟩
  intro ps ts vs h x v hv
  rcases key ps ts vs h x with ⟨h1, -⟩ | ⟨t', v', h1, h2, h3⟩
  · rw [h1] at hv; cases hv
  · rw [h1] at hv; cases hv
    exact ⟨t', h2, h3⟩

/-- The result of a call that `symCall` knows. -/
theorem symCall_ok {P : IProg} {ρ : IEnv} {g : Name} {ts : List KT} {t : KT}
    (h : symCall P g ts = some t) {vs : List IVal} (hv : TVs ρ ts vs) {n : Nat} {w : IVal} (hw : callDecl P n g vs = .ok w) :
    TV ρ t w := by
  cases n with
  | zero => simp [callDecl] at hw
  | succ n =>
    unfold symCall at h
    cases hd : P.decl? g with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only at h
      cases hb : d.value with
      | extern _ => rw [hb] at h; cases h
      | code b =>
        rw [hb] at h
        simp only at h
        split at h
        · simp only [callDecl, hd, hb] at hw
          split at hw
          · refine symC_ok h ?_ hw
            simp only [bindParams, List.append_nil]
            exact envT_params hv
          · cases hw
        · cases h

/-! ## What an application of a known partial application evaluates to -/

/-- An application of a partial application that stays partial. -/
theorem applyVal_partial {P : IProg} {n : Nat} {f : Name} {us vs : List IVal} {w : IVal} {a : Nat}
    (h : applyVal P n (.pap f us) vs = .ok w) (hvs : vs ≠ []) (har : P.arity? f = some a) (hlt : us.length + vs.length < a) :
    w = .pap f (us ++ vs) := by
  cases n with
  | zero => simp [applyVal] at h
  | succ n =>
    rw [applyVal_pap_partial P n f us vs a hvs har (by simpa using hlt)] at h
    cases h; rfl

theorem ne_nil_of_isEmpty {ρ : IEnv} {as : Array Ar} {vs : List IVal} (h : argVals ρ as = .ok vs) (he : ¬ as.isEmpty = true) :
    vs ≠ [] := by
  intro e
  have := Middle.Known.argVals_length h
  subst e
  exact he (by simpa [Array.isEmpty] using this.symm)

/-- The value makes the call that `callOf` says, with less fuel. -/
theorem callOf_ok {P : IProg} {K : KEnv} {ρ : IEnv} (hK : Inv K ρ) {n : Nat} {v : LV} {f : Name}
    {ts : List KT} (h : callOf P K v = some (f, ts)) {w : IVal} (hw : evalLet P n ρ v = .ok w) :
    ∃ vs m, m < n ∧ TVs ρ ts vs ∧ callDecl P m f vs = .ok w := by
  cases n with
  | zero => simp [evalLet] at hw
  | succ n =>
    cases v with
    | fap g as hp =>
      cases h
      simp only [evalLet] at hw
      obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp hw
      exact ⟨vs, n, Nat.lt_succ_self _, tvs_vars h1, h2⟩
    | fvar y as =>
      simp only [callOf] at h
      split at h
      · rename_i g us hl
        split at h
        · cases h
        · rename_i he
          split at h
          · rename_i har
            cases h
            simp only [evalLet] at hw
            obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp hw
            obtain ⟨v, e, hv⟩ := hK.lookup hl
            rw [e] at h2
            cases hv with
            | @pap _ _ us' hus =>
              simp only at h2
              cases n with
              | zero => simp [applyVal] at h2
              | succ n =>
                refine ⟨us' ++ vs, n, by omega, hus.append (tvs_vars h1), Middle.M4.Known.applyVal_sat h2 (ne_nil_of_isEmpty h1 he) ?_⟩
                rw [hus.length, Middle.Known.argVals_length h1]
                simpa using har
          · cases h
      · cases h
    | _ => simp [callOf] at h

/-- The value is the partial application that `papOf` says. -/
theorem papOf_ok {P : IProg} {K : KEnv} {ρ : IEnv} (hK : Inv K ρ) {n : Nat} {v : LV} {f : Name}
    {ts : List KT} (h : papOf P K v = some (f, ts)) {w : IVal} (hw : evalLet P n ρ v = .ok w) :
    ∃ vs a, TVs ρ ts vs ∧ w = .pap f vs ∧ P.arity? f = some a ∧ vs.length < a := by
  cases v with
  | pap g as hp =>
    cases h
    cases n with
    | zero => simp [evalLet] at hw
    | succ n =>
      simp only [evalLet] at hw
      obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp hw
      split at h2
      · rename_i a har
        split at h2
        · rename_i hlt
          cases h2
          exact ⟨vs, a, tvs_vars h1, rfl, har, hlt⟩
        · cases h2
      · cases h2
  | fvar y as =>
    cases n with
    | zero => simp [evalLet] at hw
    | succ n =>
      simp only [papOf] at h
      split at h
      · rename_i g us hl
        split at h
        · rename_i a har
          split at h
          · cases h
          · rename_i he
            split at h
            · rename_i hlt
              cases h
              simp only [evalLet] at hw
              obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp hw
              obtain ⟨v, e, hv⟩ := hK.lookup hl
              rw [e] at h2
              cases hv with
              | @pap _ _ us' hus =>
                have hlt : us'.length + vs.length < a := by
                  rw [hus.length, Middle.Known.argVals_length h1]; exact hlt
                exact ⟨us' ++ vs, a, hus.append (tvs_vars h1), applyVal_partial h2 (ne_nil_of_isEmpty h1 he) har hlt, har, by simpa using hlt⟩
            · cases h
        · cases h
      · cases h
  | _ => simp [papOf] at h

/-! ## What is known after a `let` -/

/-- What is known of a `let` value is true. -/
theorem kvOf_ok {P : IProg} {K : KEnv} {ρ : IEnv} (hK : Inv K ρ) {n : Nat} {v : LV} {t : KT}
    (hk : kvOf P K v = some t) {w : IVal} (hw : evalLet P n ρ v = .ok w) : TV ρ t w := by
  unfold kvOf at hk
  split at hk
  · rename_i g ts hc
    obtain ⟨vs, m, -, hvs, hm⟩ := callOf_ok hK hc hw
    exact symCall_ok hk hvs hm
  · split at hk
    · rename_i f ts hp
      cases hk
      obtain ⟨vs, -, hvs, rfl, -⟩ := papOf_ok hK hp hw
      exact .pap hvs
    · split at hk
      · cases hk
        obtain ⟨us, rfl, hus⟩ := evalLet_ctor hw
        exact .ctor (tvs_vars hus)
      · rename_i y args _ _
        split at hk
        · rename_i he
          obtain ⟨v, e, hv⟩ := hK.lookup hk
          cases n with
          | zero => simp [evalLet] at hw
          | succ n =>
            simp only [evalLet] at hw
            obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp hw
            obtain rfl : args = #[] := by simpa using he
            cases h1
            rw [e] at h2
            cases n with
            | zero => simp [applyVal] at h2
            | succ n =>
              have h3 : applyVal P (n + 1) v [] = .ok w := h2
              rw [applyVal_nil] at h3
              cases h3
              exact hv
        · cases hk
      · rename_i i y _ _ _
        split at hk
        · rename_i c ts hl
          split at hk
          · rename_i t' hi
            obtain ⟨v, e, hv⟩ := hK.lookup hl
            cases n with
            | zero => simp [evalLet] at hw
            | succ n =>
              simp only [evalLet, e] at hw
              cases hv with
              | @ctor _ _ vs hvs =>
                have h1 := (hvs.get hi (Middle.M4.ofOption_eq_ok hw)).res hK
                split at hk
                · cases hk
                · cases hk; exact h1
          · cases hk
        · cases hk
      · cases hk

theorem Inv.bindK {P : IProg} {K : KEnv} {ρ : IEnv} (h : Inv K ρ) {n : Nat} (x : FVarId) {v : LV}
    {w : IVal} (hw : evalLet P n ρ v = .ok w) : Inv (Spec.bindK P K x v) ((x, w) :: ρ) := by
  unfold Spec.bindK
  split
  · rename_i t hk
    split
    · exact h.kill x w
    · rename_i hx
      intro y u hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e
        exact ⟨w, find?_cons_eq, (kvOf_ok h hk hw).cons w (by simpa using hx)⟩
      · exact h.kill x w y u hm
  · exact h.kill x w

end Middle.Inline.Spec
