import Middle.LPure.Rel
import Middle.M4.KnownSim

/-!
# A value relation for passes that change the function of a closure

`Middle.LPure.V` relates a partial application of `f` only to one of `f`. Here a closure of the target may have another function, with other arguments:
`W A J v (pap g vs')` holds if `vs'` are related to values `vs` of the source and `A v g vs`: **in the source, `v` is what `g` with `vs` stands for.** `A` speaks about
the source only, so it is a parameter that no recursion goes through.

* versions with more parameters (`Inline/Arity`): `A (pap g₀ (zs ++ ws)) g (us ++ ws)` if the call `f us` returned `pap g₀ zs` (`AR`, `Sim.lean`);
* dead parameters (`Inline/Dpe`): `A (pap f us) g vs` if `vs` are the `us` at the places that stay;
* equal functions that are merged: `A (pap f us) g us`.

`EnvW A J D ρ ρ'`: every variable outside `D` that the source binds is bound in the target, to a related value. The target may bind more, and the variables in `D`
(dead ones) need no value in the target. `J D ps body body'` relates the bodies of join points.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Arity

open LcnfProof.Impure
open Middle.LPure (find?_append)
open Middle.Known (find?_cons_eq find?_cons_ne)

abbrev PapA := IVal → Name → List IVal → Prop
abbrev BodyR := (FVarId → Prop) → List FVarId → Code .impure → Code .impure → Prop

mutual
/-- **The value relation.** -/
inductive W (A : PapA) (J : BodyR) : IVal → IVal → Prop
  | erased : W A J .erased .erased
  | num (n : Nat) : W A J (.num n) (.num n)
  | str (s : String) : W A J (.str s) (.str s)
  | ctor {i : CtorInfo} {os os' : List IVal} {sc : List (Nat × Nat)} : WL A J os os' → W A J (.ctor i os sc) (.ctor i os' sc)
  | pap {v : IVal} {g : Name} {vs vs' : List IVal} : WL A J vs vs' → A v g vs → W A J v (.pap g vs')
  | jp {D : FVarId → Prop} {env env' : IEnv} {ps : List FVarId} {b b' : Code .impure} :
      (∀ x, ¬ D x → OptW A J (env.find? x) (env'.find? x)) → J D ps b b' → W A J (.jp env ps b) (.jp env' ps b')
inductive WL (A : PapA) (J : BodyR) : List IVal → List IVal → Prop
  | nil : WL A J [] []
  | cons {v v' : IVal} {vs vs' : List IVal} : W A J v v' → WL A J vs vs' → WL A J (v :: vs) (v' :: vs')
/-- What the source binds, the target binds. -/
inductive OptW (A : PapA) (J : BodyR) : Option IVal → Option IVal → Prop
  | none (o : Option IVal) : OptW A J none o
  | some {v v' : IVal} : W A J v v' → OptW A J (some v) (some v')
end

def EnvW (A : PapA) (J : BodyR) (D : FVarId → Prop) (ρ ρ' : IEnv) : Prop := ∀ x, ¬ D x → OptW A J (ρ.find? x) (ρ'.find? x)

/-- No dead variable. -/
def noD : FVarId → Prop := fun _ => False

variable {A : PapA} {J : BodyR} {D : FVarId → Prop} {ρ ρ' : IEnv}

/-! ## Environments -/

theorem EnvW.nil (ρ' : IEnv) : EnvW A J D [] ρ' := fun _ _ => .none _

theorem EnvW.find (h : EnvW A J D ρ ρ') {x : FVarId} (hx : ¬ D x) {v : IVal} (e : ρ.find? x = some v) :
    ∃ v', ρ'.find? x = some v' ∧ W A J v v' := by
  have := h x hx
  rw [e] at this
  generalize ρ'.find? x = o at this ⊢
  cases this with
  | some hv => exact ⟨_, rfl, hv⟩

theorem EnvW.cons (h : EnvW A J D ρ ρ') {x : FVarId} {v v' : IVal} (hv : W A J v v') :
    EnvW A J D ((x, v) :: ρ) ((x, v') :: ρ') := by
  intro y hy
  by_cases e : x = y
  · subst e; rw [find?_cons_eq, find?_cons_eq]; exact .some hv
  · rw [find?_cons_ne e, find?_cons_ne e]; exact h y hy

/-! ## Lists -/

theorem WL.length : ∀ {vs vs' : List IVal}, WL A J vs vs' → vs.length = vs'.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [WL.length h]

theorem WL.append : ∀ {as as' bs bs' : List IVal}, WL A J as as' → WL A J bs bs' → WL A J (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons hv h₁, h => .cons hv (WL.append h₁ h)

theorem WL.take : ∀ {as as' : List IVal}, WL A J as as' → ∀ n, WL A J (as.take n) (as'.take n)
  | [], [], .nil, _ => by simp; exact .nil
  | _ :: _, _ :: _, .cons _ _, 0 => by simp; exact .nil
  | _ :: _, _ :: _, .cons hv h, n + 1 => by simp; exact .cons hv (WL.take h n)

theorem WL.drop : ∀ {as as' : List IVal}, WL A J as as' → ∀ n, WL A J (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp; exact .nil
  | _ :: _, _ :: _, .cons hv h, 0 => by simp; exact .cons hv h
  | _ :: _, _ :: _, .cons _ h, n + 1 => by simp; exact WL.drop h n

theorem WL.get : ∀ {vs vs' : List IVal}, WL A J vs vs' → ∀ {i : Nat} {v : IVal}, vs[i]? = some v → ∃ v', vs'[i]? = some v' ∧ W A J v v'
  | [], [], .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons hv _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, hv⟩
  | _ :: _, _ :: _, .cons _ h', i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact WL.get h' h

/-- What the target may say about numbers: `A` relates no number to a closure. -/
def NoNum (A : PapA) : Prop := ∀ n g vs, ¬ A (.num n) g vs

theorem WL.nums (hA : NoNum A) : ∀ {ns : List Nat} {vs' : List IVal}, WL A J (ns.map IVal.num) vs' → vs' = ns.map IVal.num
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hv h => by
    cases hv with
    | num => rw [WL.nums hA h]; rfl
    | pap _ h => exact absurd h (hA _ _ _)

theorem zip_rev {ps : List FVarId} : ∀ {vs vs' : List IVal}, WL A J vs vs' → ps.length = vs.length → ∀ (ρ ρ' : IEnv), EnvW A J D ρ ρ' →
    EnvW A J D (bindParams ρ ps vs) (bindParams ρ' ps vs') := by
  induction ps with
  | nil => intro vs vs' h _ ρ ρ' hρ; simpa [bindParams] using hρ
  | cons p ps ih =>
    intro vs vs' h hl ρ ρ' hρ
    cases h with
    | nil => cases hl
    | cons hv h =>
      have := ih h (Nat.succ.inj hl) _ _ (hρ.cons (x := p) hv)
      simpa [bindParams] using this

/-! ## Arguments, fields and tags -/

/-- The arguments are not dead. -/
def Live (D : FVarId → Prop) (l : List (Arg .impure)) : Prop := ∀ x, .fvar x ∈ l → ¬ D x

theorem live_noD (l : List (Arg .impure)) : Live noD l := fun _ _ h => h

theorem args_rel (hρ : EnvW A J D ρ ρ') : ∀ {l : List (Arg .impure)} {vs : List IVal}, Live D l → l.mapM (argVal ρ) = .ok vs →
    ∃ vs', l.mapM (argVal ρ') = .ok vs' ∧ WL A J vs vs'
  | [], vs, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | a :: l, vs, hl, h => by
    rw [List.mapM_cons] at h ⊢
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    obtain ⟨ws', e2, hws⟩ := args_rel hρ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h3
    have : ∃ v', argVal ρ' a = .ok v' ∧ W A J v v' := by
      cases a with
      | fvar x =>
        obtain ⟨v', e, hv⟩ := hρ.find (hl x List.mem_cons_self) (Middle.M4.ofOption_eq_ok h1)
        exact ⟨v', by simp only [argVal, e]; rfl, hv⟩
      | _ => cases h1; exact ⟨_, rfl, .erased⟩
    obtain ⟨v', e1, hv⟩ := this
    exact ⟨v' :: ws', bind_eq_ok.mpr ⟨v', e1, bind_eq_ok.mpr ⟨ws', e2, rfl⟩⟩, .cons hv hws⟩

/-- `A` relates closures only to closures of the source. -/
def OnlyPap (A : PapA) : Prop := ∀ v g vs, A v g vs → ∃ f us, v = .pap f us

theorem OnlyPap.noNum (h : OnlyPap A) : NoNum A := fun n g vs ha => by
  obtain ⟨f, us, e⟩ := h _ _ _ ha; cases e

theorem W.tag (hA : OnlyPap A) {v v' : IVal} (h : W A J v v') : tagOf v' = tagOf v := by
  cases h with
  | pap _ h => obtain ⟨f, us, rfl⟩ := hA _ _ _ h; rfl
  | _ => rfl

theorem W.lit (l : LitValue) : W A J (litVal l) (litVal l) := by
  cases l <;> first | exact .num _ | exact .str _

theorem W.ctor_inv (hA : OnlyPap A) {i : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {v' : IVal} (h : W A J (.ctor i os sc) v') :
    ∃ os', v' = .ctor i os' sc ∧ WL A J os os' := by
  cases h with
  | ctor h => exact ⟨_, rfl, h⟩
  | pap _ h => obtain ⟨f, us, e⟩ := hA _ _ _ h; cases e

theorem W.num_inv (hA : OnlyPap A) {n : Nat} {v' : IVal} (h : W A J (.num n) v') : v' = .num n := by
  cases h with
  | num => rfl
  | pap _ h => obtain ⟨f, us, e⟩ := hA _ _ _ h; cases e

theorem W.jp_inv (hA : OnlyPap A) {env : IEnv} {ps : List FVarId} {b : Code .impure} {v' : IVal} (h : W A J (.jp env ps b) v') :
    ∃ D env' b', v' = .jp env' ps b' ∧ EnvW A J D env env' ∧ J D ps b b' := by
  cases h with
  | jp h h' => exact ⟨_, _, _, rfl, h, h'⟩
  | pap _ h => obtain ⟨f, us, e⟩ := hA _ _ _ h; cases e

theorem scalarAt_rel (hA : OnlyPap A) (hρ : EnvW A J D ρ ρ') {x : FVarId} (hx : ¬ D x) {key : Nat} {w : IVal}
    (h : scalarAt (ρ.find? x) key = .ok w) : scalarAt (ρ'.find? x) key = .ok w ∧ W A J w w := by
  cases e : ρ.find? x with
  | none => rw [e] at h; cases h
  | some v =>
    rw [e] at h
    obtain ⟨v', e', hv⟩ := hρ.find hx e
    cases v with
    | ctor i os sc =>
      obtain ⟨os', rfl, -⟩ := hv.ctor_inv hA
      rw [e']
      refine ⟨h, ?_⟩
      simp only [scalarAt] at h
      cases hs : List.find? (fun p : Nat × Nat => p.1 == key) sc with
      | none => rw [hs] at h; cases h
      | some p => rw [hs] at h; cases h; exact .num _
    | _ => cases h

theorem setScalar_rel (hA : OnlyPap A) (hρ : EnvW A J D ρ ρ') {x y : FVarId} (hx : ¬ D x) (hy : ¬ D y) {key : Nat} {ρ₁ : IEnv}
    (h : setScalar ρ x y key = .ok ρ₁) : ∃ ρ₁', setScalar ρ' x y key = .ok ρ₁' ∧ EnvW A J D ρ₁ ρ₁' := by
  grind [setScalar, EnvW.find, W.ctor_inv, W.num_inv, EnvW.cons, W.ctor]

end Middle.Inline.Arity
