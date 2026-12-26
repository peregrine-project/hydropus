import LcnfProof.PassB.FuelMono
import Middle.Known.Rel

/-!
# One value relation for the λpure passes

The λpure passes (known calls, uncurrying and fixpoint lifting, dead lets, constants as shared
values) relate source and target values that are equal up to two things: the arguments of a
partial application (constants as shared values add the values of the constants in front) and
the body and environment of a join point (each pass translates the body with its code
translation, under an invariant on the environment). `V pp J` is that relation:

* `pp f args' args''`: the target arguments `args''` of a partial application of `f` whose
  arguments are related to `args'` (`eqP`: the same arguments);
* `J G env env' ps body body'`: the invariant of a join point with source environment `env`,
  target environment `env'`, parameters `ps`, source body `body` and target body `body'`; `G` is
  the set of ghost variables on which the environments need not agree (the dropped lets of the
  dead-let pass, the parameters `gOf c` of the constants).

`EnvV pp J G ρ ρ'`: the environments agree up to `V pp J` (both bound or both unbound) on every
variable outside `G`. The lookup lemmas (`EnvV.find_some`, `EnvV.bindParams`, `argVals_rel`,
`setScalar_rel`, `scalarAt_rel`, ...) are proved here once for every pass.

This follows the structure of CertiRocq's value relation `preord_val` (CertiRocq's `logical_relations.v`),
which is one relation for all λANF passes, parametrised by the post-conditions; here the
parameters are the pass's translations, and the relation is inductive (no step index), since
the statements are about terminating runs and timeouts at a fuel bound (`Middle/LPure/Fuel.lean`)
rather than about every number of steps.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.LPure

open LcnfProof.Impure
open Middle.Known (find?_cons_eq find?_cons_ne)

/-- Translations of the arguments of partial applications. -/
abbrev PapR := Name → List IVal → List IVal → Prop

/-- The same arguments. -/
def eqP : PapR := fun _ a b => b = a

/-- Invariants of join points: ghost set, source and target environments, parameters, source and
target bodies. -/
abbrev JInv := (FVarId → Prop) → IEnv → IEnv → List FVarId → Code .impure → Code .impure → Prop

mutual
/-- **The value relation of the λpure passes.** -/
inductive V (pp : PapR) (J : JInv) : IVal → IVal → Prop
  | erased : V pp J .erased .erased
  | num (n : Nat) : V pp J (.num n) (.num n)
  | str (s : String) : V pp J (.str s) (.str s)
  | ctor {i : CtorInfo} {objs objs' : List IVal} {sc : List (Nat × Nat)} :
      VL pp J objs objs' → V pp J (.ctor i objs sc) (.ctor i objs' sc)
  | pap {f : Name} {args args' args'' : List IVal} : VL pp J args args' → pp f args' args'' →
      V pp J (.pap f args) (.pap f args'')
  | jp {G : FVarId → Prop} {env env' : IEnv} {ps : List FVarId} {body body' : Code .impure} :
      (∀ x, ¬ G x → OptV pp J (env.find? x) (env'.find? x)) → J G env env' ps body body' →
      V pp J (.jp env ps body) (.jp env' ps body')
/-- `V` on value lists. -/
inductive VL (pp : PapR) (J : JInv) : List IVal → List IVal → Prop
  | nil : VL pp J [] []
  | cons {v v' : IVal} {vs vs' : List IVal} : V pp J v v' → VL pp J vs vs' →
      VL pp J (v :: vs) (v' :: vs')
/-- `V` on lookups: both unbound or both bound to related values. -/
inductive OptV (pp : PapR) (J : JInv) : Option IVal → Option IVal → Prop
  | none : OptV pp J none none
  | some {v v' : IVal} : V pp J v v' → OptV pp J (some v) (some v')
end

/-- Environments related outside the ghost set `G`. -/
def EnvV (pp : PapR) (J : JInv) (G : FVarId → Prop) (ρ ρ' : IEnv) : Prop :=
  ∀ x, ¬ G x → OptV pp J (ρ.find? x) (ρ'.find? x)

/-- The empty ghost set. -/
def noG : FVarId → Prop := fun _ => False

variable {pp : PapR} {J : JInv} {G : FVarId → Prop}

/-! ## Lookups -/

theorem find?_append (δ ρ : IEnv) (x : FVarId) :
    IEnv.find? (δ ++ ρ) x = (IEnv.find? δ x).or (IEnv.find? ρ x) := by
  unfold IEnv.find?
  rw [List.find?_append]
  cases List.find? (fun a => a.1 == x) δ <;> rfl

theorem EnvV.nil : EnvV pp J G [] [] := fun _ _ => .none

theorem EnvV.find_some {ρ ρ' : IEnv} (h : EnvV pp J G ρ ρ') {x : FVarId} (hx : ¬ G x) {v : IVal}
    (e : ρ.find? x = some v) : ∃ v', ρ'.find? x = some v' ∧ V pp J v v' := by
  have := h x hx
  rw [e] at this
  generalize ρ'.find? x = o at this ⊢
  cases this with
  | some hv => exact ⟨_, rfl, hv⟩

theorem EnvV.find_none {ρ ρ' : IEnv} (h : EnvV pp J G ρ ρ') {x : FVarId} (hx : ¬ G x)
    (e : ρ.find? x = none) : ρ'.find? x = none := by
  have := h x hx
  rw [e] at this
  generalize ρ'.find? x = o at this ⊢
  cases this with
  | none => rfl

theorem EnvV.cons {ρ ρ' : IEnv} (h : EnvV pp J G ρ ρ') {x : FVarId} {v v' : IVal}
    (hv : V pp J v v') : EnvV pp J G ((x, v) :: ρ) ((x, v') :: ρ') := by
  intro y hy
  by_cases e : x = y
  · subst e; rw [find?_cons_eq, find?_cons_eq]; exact .some hv
  · rw [find?_cons_ne e, find?_cons_ne e]; exact h y hy

/-- A source binding of a ghost variable. -/
theorem EnvV.ghost {G' : FVarId → Prop} {ρ ρ' : IEnv} (h : EnvV pp J G ρ ρ') {x : FVarId}
    (hx : G' x) (hG : ∀ y, ¬ G' y → ¬ G y) (v : IVal) : EnvV pp J G' ((x, v) :: ρ) ρ' := by
  intro y hy
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  rw [find?_cons_ne hxy]
  exact h y (hG y hy)

/-- A target binding of a ghost variable. -/
theorem EnvV.ghostT {ρ ρ' : IEnv} (h : EnvV pp J G ρ ρ') {x : FVarId} (hx : G x) (v : IVal) :
    EnvV pp J G ρ ((x, v) :: ρ') := by
  intro y hy
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  rw [find?_cons_ne hxy]
  exact h y hy

theorem EnvV.mono {G' : FVarId → Prop} {ρ ρ' : IEnv} (h : EnvV pp J G ρ ρ')
    (hG : ∀ y, ¬ G' y → ¬ G y) : EnvV pp J G' ρ ρ' :=
  fun y hy => h y (hG y hy)

theorem EnvV.append {δ δ' ρ ρ' : IEnv} (h1 : EnvV pp J G δ δ') (h2 : EnvV pp J G ρ ρ') :
    EnvV pp J G (δ ++ ρ) (δ' ++ ρ') := by
  intro x hx
  rw [find?_append, find?_append]
  have := h1 x hx
  generalize IEnv.find? δ x = o at this ⊢
  generalize IEnv.find? δ' x = o' at this ⊢
  cases this with
  | none => exact h2 x hx
  | some hv => exact .some hv

/-! ## Value lists -/

theorem VL.length : ∀ {vs vs' : List IVal}, VL pp J vs vs' → vs.length = vs'.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [VL.length h]

theorem VL.append : ∀ {as as' bs bs' : List IVal}, VL pp J as as' → VL pp J bs bs' →
    VL pp J (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons hv h₁, h => .cons hv (VL.append h₁ h)

theorem VL.take : ∀ {as as' : List IVal}, VL pp J as as' → ∀ n, VL pp J (as.take n) (as'.take n)
  | [], [], .nil, _ => by simp; exact .nil
  | _ :: _, _ :: _, .cons _ _, 0 => by simp; exact .nil
  | _ :: _, _ :: _, .cons hv h, n + 1 => by simp; exact .cons hv (VL.take h n)

theorem VL.drop : ∀ {as as' : List IVal}, VL pp J as as' → ∀ n, VL pp J (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp; exact .nil
  | _ :: _, _ :: _, .cons hv h, 0 => by simp; exact .cons hv h
  | _ :: _, _ :: _, .cons _ h, n + 1 => by simp; exact VL.drop h n

theorem VL.get : ∀ {vs vs' : List IVal}, VL pp J vs vs' → ∀ {i : Nat} {v : IVal},
    vs[i]? = some v → ∃ v', vs'[i]? = some v' ∧ V pp J v v'
  | [], [], .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons hv _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, hv⟩
  | _ :: _, _ :: _, .cons _ h', i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact VL.get h' h

/-- The relation is the identity on numbers. -/
theorem VL.nums : ∀ {ns : List Nat} {vs' : List IVal}, VL pp J (ns.map IVal.num) vs' →
    vs' = ns.map IVal.num
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hv h => by cases hv; rw [VL.nums h]; rfl

theorem V.num_inv {n : Nat} {v' : IVal} (h : V pp J (.num n) v') : v' = .num n := by
  cases h; rfl

theorem zip_rev_rel {ps : List FVarId} : ∀ {vs vs' : List IVal}, VL pp J vs vs' →
    ∀ x, OptV pp J (IEnv.find? (ps.zip vs).reverse x) (IEnv.find? (ps.zip vs').reverse x) := by
  induction ps with
  | nil => intro _ _ _ x; simp [IEnv.find?]; exact .none
  | cons p ps ih =>
    intro vs vs' h x
    cases h with
    | nil => simp [IEnv.find?]; exact .none
    | cons hv h' =>
      simp only [List.zip_cons_cons, List.reverse_cons]
      rw [find?_append, find?_append]
      have := ih h' x
      generalize IEnv.find? (ps.zip _).reverse x = o at this ⊢
      generalize IEnv.find? (ps.zip _).reverse x = o' at this ⊢
      cases this with
      | some hv' => exact .some hv'
      | none =>
        simp only [Option.none_or]
        by_cases e : p = x
        · subst e; rw [find?_cons_eq, find?_cons_eq]; exact .some hv
        · rw [find?_cons_ne e, find?_cons_ne e]; exact .none

theorem EnvV.bindParams {ρ ρ' : IEnv} (hρ : EnvV pp J G ρ ρ') {ps : List FVarId}
    {vs vs' : List IVal} (h : VL pp J vs vs') :
    EnvV pp J G (LcnfProof.Impure.bindParams ρ ps vs) (LcnfProof.Impure.bindParams ρ' ps vs') := by
  intro x hx
  unfold LcnfProof.Impure.bindParams
  rw [find?_append, find?_append]
  have := zip_rev_rel (ps := ps) h x
  generalize IEnv.find? (ps.zip vs).reverse x = o at this ⊢
  generalize IEnv.find? (ps.zip vs').reverse x = o' at this ⊢
  cases this with
  | some hv => exact .some hv
  | none => exact hρ x hx

/-! ## Values -/

theorem V.tagOf {v v' : IVal} (h : V pp J v v') : tagOf v' = tagOf v := by
  cases h <;> rfl

theorem V.litVal (l : LitValue) : V pp J (litVal l) (litVal l) := by
  cases l <;> first | exact .num _ | exact .str _

/-! ## Arguments -/

theorem argsMention_cons {x : FVarId} {a : Arg .impure} {l : List (Arg .impure)} :
    Known.argsMention x ⟨a :: l⟩ = (Known.argsMention x #[a] || Known.argsMention x ⟨l⟩) := by
  simp [Known.argsMention]

theorem argVal_rel {ρ ρ' : IEnv} (hρ : EnvV pp J G ρ ρ') {a : Arg .impure}
    (ha : ∀ x, G x → Known.argsMention x #[a] = false) {v : IVal}
    (h : argVal ρ a = .ok v) : ∃ v', argVal ρ' a = .ok v' ∧ V pp J v v' := by
  cases a with
  | fvar x =>
    have hx : ¬ G x := fun hm => by
      have := ha x hm
      simp [Known.argsMention] at this
    simp only [argVal] at h ⊢
    cases e : ρ.find? x with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      cases h
      obtain ⟨w', e', hw⟩ := hρ.find_some hx e
      rw [e']
      exact ⟨w', rfl, hw⟩
  | _ => simp only [argVal] at h ⊢; cases h; exact ⟨_, rfl, .erased⟩

theorem mapM_argVal_rel {ρ ρ' : IEnv} (hρ : EnvV pp J G ρ ρ') :
    ∀ {l : List (Arg .impure)}, (∀ x, G x → Known.argsMention x ⟨l⟩ = false) → ∀ {vs : List IVal},
      l.mapM (argVal ρ) = .ok vs → ∃ vs', l.mapM (argVal ρ') = .ok vs' ∧ VL pp J vs vs'
  | [], _, vs, h => by cases h; exact ⟨[], rfl, .nil⟩
  | a :: l, hm, vs, h => by
    rw [List.mapM_cons] at h ⊢
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    have hm1 : ∀ x, G x → Known.argsMention x #[a] = false := fun x hx => by
      have := hm x hx; rw [argsMention_cons] at this; simp only [Bool.or_eq_false_iff] at this
      exact this.1
    have hm2 : ∀ x, G x → Known.argsMention x ⟨l⟩ = false := fun x hx => by
      have := hm x hx; rw [argsMention_cons] at this; simp only [Bool.or_eq_false_iff] at this
      exact this.2
    obtain ⟨v', e1, hv⟩ := argVal_rel hρ hm1 h1
    obtain ⟨ws', e2, hws⟩ := mapM_argVal_rel hρ hm2 h3
    rw [e1]
    refine ⟨v' :: ws', ?_, .cons hv hws⟩
    show (do let b ← (List.mapM (argVal ρ') l); pure (v' :: b)) = _
    rw [e2]; rfl

/-- Argument values in related environments, for arguments that avoid the ghosts. -/
theorem argVals_rel {ρ ρ' : IEnv} (hρ : EnvV pp J G ρ ρ') {args : Array (Arg .impure)}
    (hm : ∀ x, G x → Known.argsMention x args = false) {vs : List IVal}
    (h : argVals ρ args = .ok vs) : ∃ vs', argVals ρ' args = .ok vs' ∧ VL pp J vs vs' :=
  mapM_argVal_rel hρ (l := args.toList) (fun x hx => hm x hx) h

/-- `argVals_rel` without ghosts. -/
theorem argVals_rel₀ {ρ ρ' : IEnv} (hρ : EnvV pp J noG ρ ρ') {args : Array (Arg .impure)}
    {vs : List IVal} (h : argVals ρ args = .ok vs) :
    ∃ vs', argVals ρ' args = .ok vs' ∧ VL pp J vs vs' :=
  argVals_rel hρ (fun _ h => h.elim) h

/-- Argument values in related environments when the source binds no ghost variable. -/
theorem argVal_relS {ρ ρ' : IEnv} (hρ : EnvV pp J G ρ ρ') (hs : ∀ x, G x → ρ.find? x = none)
    {a : Arg .impure} {v : IVal} (h : argVal ρ a = .ok v) :
    ∃ v', argVal ρ' a = .ok v' ∧ V pp J v v' := by
  cases a with
  | fvar x =>
    simp only [argVal] at h ⊢
    cases e : ρ.find? x with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      cases h
      have hx : ¬ G x := fun hg => by rw [hs x hg] at e; cases e
      obtain ⟨w', e', hw⟩ := hρ.find_some hx e
      rw [e']
      exact ⟨w', rfl, hw⟩
  | _ => simp only [argVal] at h ⊢; cases h; exact ⟨_, rfl, .erased⟩

theorem argVals_relS {ρ ρ' : IEnv} (hρ : EnvV pp J G ρ ρ') (hs : ∀ x, G x → ρ.find? x = none) :
    ∀ {l : List (Arg .impure)} {vs : List IVal}, l.mapM (argVal ρ) = .ok vs →
      ∃ vs', l.mapM (argVal ρ') = .ok vs' ∧ VL pp J vs vs'
  | [], vs, h => by cases h; exact ⟨[], rfl, .nil⟩
  | a :: l, vs, h => by
    rw [List.mapM_cons] at h ⊢
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    obtain ⟨v', e1, hv⟩ := argVal_relS hρ hs h1
    obtain ⟨ws', e2, hws⟩ := argVals_relS hρ hs h3
    rw [e1]
    refine ⟨v' :: ws', ?_, .cons hv hws⟩
    show (do let b ← (List.mapM (argVal ρ') l); pure (v' :: b)) = _
    rw [e2]; rfl

/-! ## Scalar fields and tags -/

theorem setScalar_rel {ρ ρ' : IEnv} (hρ : EnvV pp J G ρ ρ') {x y : FVarId}
    (hx : ¬ G x) (hy : ¬ G y) {key : Nat} {ρ₁ : IEnv} (h : setScalar ρ x y key = .ok ρ₁) :
    ∃ ρ₁' w w', setScalar ρ' x y key = .ok ρ₁' ∧ V pp J w w' ∧ ρ₁ = (x, w) :: ρ ∧
      ρ₁' = (x, w') :: ρ' := by
  unfold setScalar at h ⊢
  cases ex : ρ.find? x with
  | none => rw [ex] at h; cases h
  | some vx =>
    cases ey : ρ.find? y with
    | none => rw [ex, ey] at h; cases vx <;> cases h
    | some vy =>
      rw [ex, ey] at h
      obtain ⟨vx', ex', hvx⟩ := hρ.find_some hx ex
      obtain ⟨vy', ey', hvy⟩ := hρ.find_some hy ey
      rw [ex', ey']
      cases hvx with
      | ctor hobjs =>
        cases hvy with
        | num m =>
          simp only at h ⊢
          cases h
          exact ⟨_, _, _, rfl, .ctor hobjs, rfl, rfl⟩
        | _ => cases h
      | _ => cases h

/-- `setScalar_rel` as related environments. -/
theorem setScalar_env {ρ ρ' : IEnv} (hρ : EnvV pp J G ρ ρ') {x y : FVarId}
    (hx : ¬ G x) (hy : ¬ G y) {key : Nat} {ρ₁ : IEnv} (h : setScalar ρ x y key = .ok ρ₁) :
    ∃ ρ₁' w, setScalar ρ' x y key = .ok ρ₁' ∧ EnvV pp J G ρ₁ ρ₁' ∧ ρ₁ = (x, w) :: ρ := by
  obtain ⟨ρ₁', w, w', e, hw, rfl, rfl⟩ := setScalar_rel hρ hx hy h
  exact ⟨_, w, e, hρ.cons hw, rfl⟩

theorem scalarAt_rel {ρ ρ' : IEnv} (hρ : EnvV pp J G ρ ρ') {x : FVarId} (hx : ¬ G x)
    {key : Nat} {w : IVal} (h : scalarAt (ρ.find? x) key = .ok w) :
    ∃ w', scalarAt (ρ'.find? x) key = .ok w' ∧ V pp J w w' := by
  cases e : ρ.find? x with
  | none => rw [e] at h; cases h
  | some v =>
    rw [e] at h
    obtain ⟨v', e', hv⟩ := hρ.find_some hx e
    rw [e']
    cases hv with
    | ctor _ =>
      refine ⟨w, h, ?_⟩
      simp only [scalarAt] at h
      cases hs : List.find? _ _ with
      | none => rw [hs] at h; cases h
      | some p => rw [hs] at h; cases h; exact .num _
    | _ => cases h

theorem find_bind_tagOf {ρ ρ' : IEnv} (hρ : EnvV pp J G ρ ρ') {x : FVarId} (hx : ¬ G x) :
    (ρ'.find? x).bind tagOf = (ρ.find? x).bind tagOf := by
  cases e : ρ.find? x with
  | none => rw [hρ.find_none hx e]
  | some v =>
    obtain ⟨v', e', hv⟩ := hρ.find_some hx e
    rw [e']
    exact V.tagOf hv

end Middle.LPure
