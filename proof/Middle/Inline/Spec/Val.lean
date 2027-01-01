import Middle.Inline.Spec.Rel

/-!
# Specialisation on function arguments: values of the source and of the target

* `PV p v us`: the value `v` has the form `p`, with the values `us` in the open places.
* `PR T f vs g us`: the partial application `pap g us` of the target stands for `pap f vs` of the source: it is the same, or `g` is a copy of `f` for forms that
  the `vs` have, and the forms for the missing arguments are open.
* `W T P v v'`: the value relation. The arguments of a partial application are related after `PR`, which speaks about the source only.
* `Ext ρ ρ₀`: `ρ₀` has the bindings of `ρ`. In a copy, `ρ₀` also binds the variables that the function does not have (the open places of its forms). What is known
  speaks about `ρ₀`, and `ρ₀` is related to the environment of the target.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Spec

open LcnfProof.Impure
open Middle.LPure (find?_append)
open Middle.Known (find?_cons_eq find?_cons_ne)

/-! ## The form of a value -/

mutual
/-- The value `v` has the form `p`, with the values `us` in the open places. -/
inductive PV : Pat → IVal → List IVal → Prop
  | any (v : IVal) : PV .any v [v]
  | pap {f : Name} {ps : List Pat} {vs us : List IVal} : PVs ps vs us → PV (.pap f ps) (.pap f vs) us
  | ctor {i : CtorInfo} {ps : List Pat} {vs us : List IVal} : PVs ps vs us → PV (.ctor i ps) (.ctor i vs []) us
/-- `PV` on lists. -/
inductive PVs : List Pat → List IVal → List IVal → Prop
  | nil : PVs [] [] []
  | cons {p : Pat} {ps : List Pat} {v : IVal} {vs us us' : List IVal} : PV p v us → PVs ps vs us' →
      PVs (p :: ps) (v :: vs) (us ++ us')
end

theorem PVs.length : ∀ {ps : List Pat} {vs us : List IVal}, PVs ps vs us → vs.length = ps.length
  | [], [], _, .nil => rfl
  | _ :: _, _ :: _, _, .cons _ h => by simp [PVs.length h]

theorem PVs.append : ∀ {ps qs : List Pat} {vs ws us us' : List IVal}, PVs ps vs us → PVs qs ws us' → PVs (ps ++ qs) (vs ++ ws) (us ++ us')
  | [], _, [], _, _, _, .nil, h => h
  | _ :: _, _, _ :: _, _, _, _, .cons h h', h'' => by
    rw [List.append_assoc]
    exact .cons h (PVs.append h' h'')

/-- Open places stand for the arguments themselves. -/
theorem PVs.anys : ∀ (vs : List IVal), PVs (List.replicate vs.length .any) vs vs
  | [] => .nil
  | v :: vs => PVs.cons (.any v) (PVs.anys vs)

/-! ## The relation -/

/-- `pap g us` of the target stands for `pap f vs` of the source. -/
inductive PR (T : Table) : Name → List IVal → Name → List IVal → Prop
  | same (f : Name) (us : List IVal) : PR T f us f us
  | copy {e : Entry} {qs : List Pat} {k : Nat} {vs us : List IVal} : e ∈ T → e.pats = qs ++ List.replicate k .any → 0 < k → PVs qs vs us →
      PR T e.fn vs e.name us

/-- `ρ₀` has the bindings of `ρ`. -/
def Ext (ρ ρ₀ : IEnv) : Prop := ∀ x v, ρ.find? x = some v → ρ₀.find? x = some v

/-- The body of a join point is rewritten with facts that hold where it is made. -/
def JS (T : Table) (P : IProg) (env : IEnv) (ps : List FVarId) (b b' : Cd) : Prop :=
  ∃ on K, Inv K env ∧ b' = specC on T P (killAll ps K) b

mutual
/-- **The value relation.** -/
inductive W (T : Table) (P : IProg) : IVal → IVal → Prop
  | erased : W T P .erased .erased
  | num (n : Nat) : W T P (.num n) (.num n)
  | str (s : String) : W T P (.str s) (.str s)
  | ctor {i : CtorInfo} {os os' : List IVal} {sc : List (Nat × Nat)} : WL T P os os' → W T P (.ctor i os sc) (.ctor i os' sc)
  | pap {f g : Name} {vs us us' : List IVal} : PR T f vs g us → WL T P us us' → W T P (.pap f vs) (.pap g us')
  | jp {env env₀ env' : IEnv} {ps : List FVarId} {b b' : Cd} : Ext env env₀ → (∀ x, OptW T P (env₀.find? x) (env'.find? x)) →
      JS T P env₀ ps b b' → W T P (.jp env ps b) (.jp env' ps b')
inductive WL (T : Table) (P : IProg) : List IVal → List IVal → Prop
  | nil : WL T P [] []
  | cons {v v' : IVal} {vs vs' : List IVal} : W T P v v' → WL T P vs vs' → WL T P (v :: vs) (v' :: vs')
/-- What the source binds, the target binds. -/
inductive OptW (T : Table) (P : IProg) : Option IVal → Option IVal → Prop
  | none (o : Option IVal) : OptW T P none o
  | some {v v' : IVal} : W T P v v' → OptW T P (some v) (some v')
end

def WE (T : Table) (P : IProg) (ρ ρ' : IEnv) : Prop := ∀ x, OptW T P (ρ.find? x) (ρ'.find? x)

variable {T : Table} {P : IProg} {ρ ρ₀ ρ' : IEnv}

/-! ## Environments -/

theorem WE.nil (ρ' : IEnv) : WE T P [] ρ' := fun _ => .none _

theorem WE.find (h : WE T P ρ ρ') {x : FVarId} {v : IVal} (e : ρ.find? x = some v) : ∃ v', ρ'.find? x = some v' ∧ W T P v v' := by
  have := h x
  rw [e] at this
  generalize ρ'.find? x = o at this ⊢
  cases this with
  | some hv => exact ⟨_, rfl, hv⟩

theorem WE.cons (h : WE T P ρ ρ') {x : FVarId} {v v' : IVal} (hv : W T P v v') : WE T P ((x, v) :: ρ) ((x, v') :: ρ') := by
  intro y
  by_cases e : x = y
  · subst e; rw [find?_cons_eq, find?_cons_eq]; exact .some hv
  · rw [find?_cons_ne e, find?_cons_ne e]; exact h y

theorem Ext.refl (ρ : IEnv) : Ext ρ ρ := fun _ _ h => h

theorem Ext.cons (h : Ext ρ ρ₀) (x : FVarId) (v : IVal) : Ext ((x, v) :: ρ) ((x, v) :: ρ₀) := by
  intro y w hy
  by_cases e : x = y
  · subst e; rw [find?_cons_eq] at hy ⊢; exact hy
  · rw [find?_cons_ne e] at hy ⊢; exact h y w hy

theorem Ext.params (h : Ext ρ ρ₀) (ps : List FVarId) (vs : List IVal) : Ext (bindParams ρ ps vs) (bindParams ρ₀ ps vs) := by
  intro y w hy
  unfold bindParams at hy ⊢
  rw [find?_append] at hy ⊢
  cases hz : IEnv.find? (ps.zip vs).reverse y with
  | some _ => rw [hz] at hy; exact hy
  | none => rw [hz, Option.none_or] at hy; rw [Option.none_or]; exact h y w hy

/-! ## Lists -/

theorem WL.length : ∀ {vs vs' : List IVal}, WL T P vs vs' → vs.length = vs'.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [WL.length h]

theorem WL.append : ∀ {as as' bs bs' : List IVal}, WL T P as as' → WL T P bs bs' → WL T P (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons hv h₁, h => .cons hv (WL.append h₁ h)

theorem WL.take : ∀ {as as' : List IVal}, WL T P as as' → ∀ n, WL T P (as.take n) (as'.take n)
  | [], [], .nil, _ => by simp; exact .nil
  | _ :: _, _ :: _, .cons _ _, 0 => by simp; exact .nil
  | _ :: _, _ :: _, .cons hv h, n + 1 => by simp; exact .cons hv (WL.take h n)

theorem WL.drop : ∀ {as as' : List IVal}, WL T P as as' → ∀ n, WL T P (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp; exact .nil
  | _ :: _, _ :: _, .cons hv h, 0 => by simp; exact .cons hv h
  | _ :: _, _ :: _, .cons _ h, n + 1 => by simp; exact WL.drop h n

theorem WL.get : ∀ {vs vs' : List IVal}, WL T P vs vs' → ∀ {i : Nat} {v : IVal}, vs[i]? = some v → ∃ v', vs'[i]? = some v' ∧ W T P v v'
  | [], [], .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons hv _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, hv⟩
  | _ :: _, _ :: _, .cons _ h', i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact WL.get h' h

theorem WL.nums : ∀ {ns : List Nat} {vs' : List IVal}, WL T P (ns.map IVal.num) vs' → vs' = ns.map IVal.num
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons (.num _) h => by rw [WL.nums h]; rfl

theorem WE.params : ∀ {ps : List FVarId} {vs vs' : List IVal}, WL T P vs vs' → ps.length = vs.length → ∀ {ρ ρ' : IEnv}, WE T P ρ ρ' →
    WE T P (bindParams ρ ps vs) (bindParams ρ' ps vs')
  | [], _, _, _, _, _, _, hρ => by simpa [bindParams] using hρ
  | _ :: _, _, _, .nil, hl, _, _, _ => by cases hl
  | p :: ps, _, _, .cons hv h, hl, _, _, hρ => by
    have := WE.params h (Nat.succ.inj hl) (hρ.cons (x := p) hv)
    simpa [bindParams] using this

/-! ## Arguments, fields and tags -/

theorem args_ext (h : Ext ρ ρ₀) : ∀ {l : List Ar} {vs : List IVal}, l.mapM (argVal ρ) = .ok vs → l.mapM (argVal ρ₀) = .ok vs
  | [], _, e => e
  | a :: l, vs, e => by
    rw [List.mapM_cons] at e
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp e
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    refine mapM_cons_ok ?_ (args_ext h h3)
    cases a with
    | fvar x => simp only [argVal, h x v (Middle.M4.ofOption_eq_ok h1)]; rfl
    | _ => exact h1

theorem args_rel (hρ : WE T P ρ ρ') : ∀ {l : List Ar} {vs : List IVal}, l.mapM (argVal ρ) = .ok vs →
    ∃ vs', l.mapM (argVal ρ') = .ok vs' ∧ WL T P vs vs'
  | [], vs, h => by cases h; exact ⟨[], rfl, .nil⟩
  | a :: l, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    obtain ⟨ws', e2, hws⟩ := args_rel hρ h3
    have : ∃ v', argVal ρ' a = .ok v' ∧ W T P v v' := by
      cases a with
      | fvar x =>
        obtain ⟨v', e, hv⟩ := hρ.find (Middle.M4.ofOption_eq_ok h1)
        exact ⟨v', by simp only [argVal, e]; rfl, hv⟩
      | _ => cases h1; exact ⟨_, rfl, .erased⟩
    obtain ⟨v', e1, hv⟩ := this
    exact ⟨v' :: ws', mapM_cons_ok e1 e2, .cons hv hws⟩

theorem W.tag {v v' : IVal} (h : W T P v v') : tagOf v' = tagOf v := by cases h <;> rfl

theorem W.lit (l : LitValue) : W T P (litVal l) (litVal l) := by
  cases l <;> first | exact .num _ | exact .str _

theorem scalarAt_rel (hρ : WE T P ρ ρ') {x : FVarId} {key : Nat} {w : IVal} (h : scalarAt (ρ.find? x) key = .ok w) :
    scalarAt (ρ'.find? x) key = .ok w ∧ W T P w w := by
  cases e : ρ.find? x with
  | none => rw [e] at h; cases h
  | some v =>
    rw [e] at h
    obtain ⟨v', e', hv⟩ := hρ.find e
    cases hv with
    | @ctor i os os' sc _ =>
      rw [e']
      refine ⟨h, ?_⟩
      simp only [scalarAt] at h
      cases hs : List.find? (fun p : Nat × Nat => p.1 == key) sc with
      | none => rw [hs] at h; cases h
      | some p => rw [hs] at h; cases h; exact .num _
    | _ => cases h

/-- A scalar field is written on both sides, and in the extended environment. -/
theorem setScalar_rel (hx : Ext ρ ρ₀) (hρ : WE T P ρ₀ ρ') {x y : FVarId} {key : Nat} {ρ₁ : IEnv} (h : setScalar ρ x y key = .ok ρ₁) :
    ∃ u u', ρ₁ = (x, u) :: ρ ∧ setScalar ρ' x y key = .ok ((x, u') :: ρ') ∧ W T P u u' := by
  unfold setScalar at h
  split at h
  · rename_i i objs sc m ex ey
    cases h
    obtain ⟨v', ex', hv⟩ := hρ.find (hx _ _ ex)
    obtain ⟨w', ey', hw⟩ := hρ.find (hx _ _ ey)
    cases hv with
    | ctor hos =>
      cases hw
      exact ⟨_, _, rfl, by unfold setScalar; rw [ex', ey'], .ctor hos⟩
  · cases h

/-- A `let` value has the same value in an environment with more bindings. -/
theorem evalLet_ext (h : Ext ρ ρ₀) {n : Nat} {v : LV} {w : IVal} (e : evalLet P n ρ v = .ok w) : evalLet P n ρ₀ v = .ok w := by
  have sc : ∀ x key, scalarAt (ρ.find? x) key = .ok w → scalarAt (ρ₀.find? x) key = .ok w := by
    intro x key e
    cases ex : ρ.find? x with
    | none => rw [ex] at e; cases e
    | some u => rw [ex] at e; rw [h x u ex]; exact e
  cases n with
  | zero => simp [evalLet] at e
  | succ n =>
    cases v with
    | lit _ => exact e
    | erased => exact e
    | proj _ _ _ hp => cases hp
    | const _ _ _ hp => cases hp
    | ctor i as hp =>
      simp only [evalLet] at e ⊢
      obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp e
      exact bind_eq_ok.mpr ⟨vs, args_ext h h1, h2⟩
    | fap f as hp =>
      simp only [evalLet] at e ⊢
      obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp e
      exact bind_eq_ok.mpr ⟨vs, args_ext h h1, h2⟩
    | pap f as hp =>
      simp only [evalLet] at e ⊢
      obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp e
      exact bind_eq_ok.mpr ⟨vs, args_ext h h1, h2⟩
    | fvar y as =>
      simp only [evalLet] at e ⊢
      obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp e
      cases ey : ρ.find? y with
      | none => rw [ey] at h2; cases h2
      | some u => rw [ey] at h2; exact bind_eq_ok.mpr ⟨vs, args_ext h h1, by rw [h y u ey]; exact h2⟩
    | oproj i x hp =>
      simp only [evalLet] at e ⊢
      cases ex : ρ.find? x with
      | none => rw [ex] at e; cases e
      | some u => rw [ex] at e; rw [h x u ex]; exact e
    | uproj i x hp => simp only [evalLet] at e ⊢; exact sc _ _ e
    | sproj m off x hp => simp only [evalLet] at e ⊢; exact sc _ _ e
    | reset _ _ _ => simp [evalLet] at e
    | reuse _ _ _ _ _ => simp [evalLet] at e
    | box _ _ _ => simp [evalLet] at e
    | unbox _ _ => simp [evalLet] at e
    | isShared _ _ => simp [evalLet] at e

end Middle.Inline.Spec
