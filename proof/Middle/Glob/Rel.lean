import Middle.Glob.Defs
import Middle.Known.Rel
import Middle.Uncurry.Rel
import Middle.LPure.Rel

/-!
# Constants as shared values: value relation and environments

For the selected constants `K` with values `gv`:

* `R K E gv v v'`: the values agree, except that a partial application of a declaration with the
  leading parameters (`extE K E f`) carries the values `K.map gv` in front of its arguments
  (`ppG`), and the body of a join point is translated by `gC K E` (its environment binds the
  parameters when the body reads one, `usesC`; `JG`). It is the λpure passes' relation `LPure.V`
  with the ghost set of the variables of the form `gOf c` (`isG`).
* `EnvR K E gv ρ ρ'`: the variables that are not of the form `gOf c` have related values (both
  bound or both unbound), and `ρ` binds no variable of that form.
* `GEnv K gv ρ'`: `ρ'` binds `gOf c` to `gv c` for every `c ∈ K`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Glob

open LcnfProof.Impure
open Middle.Known (find?_cons_eq find?_cons_ne find?_append_notin argVals_append argVals_length)
open Middle.Uncurry (find?_append)

/-- The parameters `gOf c` hold the values of the constants. -/
def GEnv (K : List Name) (gv : Name → IVal) (ρ : IEnv) : Prop :=
  ∀ c ∈ K, ρ.find? (gOf c) = some (gv c)

/-- The arguments of a partial application: the values of the constants in front for a
declaration with the leading parameters. -/
def ppG (K E : List Name) (gv : Name → IVal) : LPure.PapR := fun f a b =>
  b = if extE K E f then K.map gv ++ a else a

/-- The ghost variables: the parameters `gOf c`. -/
def gG : FVarId → Prop := fun x => isG x = true

/-- The invariant of a join point. -/
def JG (K E : List Name) (gv : Name → IVal) : LPure.JInv := fun G env env' ps body body' =>
  G = gG ∧ (∀ x, isG x = true → env.find? x = none) ∧ (usesC K E body = true → GEnv K gv env') ∧
    bOKC body = true ∧ (∀ p ∈ ps, isG p = false) ∧ body' = gC K E body

abbrev R (K E : List Name) (gv : Name → IVal) : IVal → IVal → Prop := LPure.V (ppG K E gv) (JG K E gv)
abbrev RL (K E : List Name) (gv : Name → IVal) : List IVal → List IVal → Prop :=
  LPure.VL (ppG K E gv) (JG K E gv)
abbrev OptR (K E : List Name) (gv : Name → IVal) : Option IVal → Option IVal → Prop :=
  LPure.OptV (ppG K E gv) (JG K E gv)

variable {K E : List Name} {gv : Name → IVal}

theorem R.pap {f : Name} {args args' : List IVal} (h : RL K E gv args args') :
    R K E gv (.pap f args) (.pap f (if extE K E f then K.map gv ++ args' else args')) :=
  LPure.V.pap h rfl

theorem R.jp {env env' : IEnv} {ps : List FVarId} {body : Code .impure}
    (h1 : ∀ x, isG x = false → OptR K E gv (env.find? x) (env'.find? x))
    (h2 : ∀ x, isG x = true → env.find? x = none) (h3 : usesC K E body = true → GEnv K gv env')
    (h4 : bOKC body = true) (h5 : ∀ p ∈ ps, isG p = false) :
    R K E gv (.jp env ps body) (.jp env' ps (gC K E body)) :=
  LPure.V.jp (G := gG) (fun x hx => h1 x (Bool.eq_false_iff.mpr hx)) ⟨rfl, h2, h3, h4, h5, rfl⟩

/-- Environments related on the variables that are not of the form `gOf c`. -/
def EnvR (K E : List Name) (gv : Name → IVal) (ρ ρ' : IEnv) : Prop :=
  (∀ x, isG x = false → OptR K E gv (ρ.find? x) (ρ'.find? x)) ∧
    (∀ x, isG x = true → ρ.find? x = none)

/-- The first component is `LPure.EnvV` with the ghost set `gG`. -/
theorem EnvR.toV {ρ ρ' : IEnv} (h : EnvR K E gv ρ ρ') :
    LPure.EnvV (ppG K E gv) (JG K E gv) gG ρ ρ' :=
  fun x hx => h.1 x (Bool.eq_false_iff.mpr hx)

theorem EnvR.nil : EnvR K E gv [] [] :=
  ⟨fun _ _ => .none, fun _ _ => rfl⟩

theorem EnvR.cons {ρ ρ' : IEnv} (h : EnvR K E gv ρ ρ') {x : FVarId} (hx : isG x = false)
    {v v' : IVal} (hv : R K E gv v v') : EnvR K E gv ((x, v) :: ρ) ((x, v') :: ρ') := by
  refine ⟨fun y hy => (h.toV.cons hv) y (Bool.eq_false_iff.mp hy), fun y hy => ?_⟩
  have e : x ≠ y := by rintro rfl; rw [hx] at hy; cases hy
  rw [find?_cons_ne e]; exact h.2 y hy

theorem EnvR.find_some {ρ ρ' : IEnv} (h : EnvR K E gv ρ ρ') {x : FVarId} {v : IVal}
    (e : ρ.find? x = some v) : ∃ v', ρ'.find? x = some v' ∧ R K E gv v v' := by
  cases hx : isG x with
  | true => rw [h.2 x hx] at e; cases e
  | false => exact h.toV.find_some (Bool.eq_false_iff.mp hx) e

/-- A binding of the target that is of the form `gOf c` does not change the relation. -/
theorem EnvR.consG {ρ ρ' : IEnv} (h : EnvR K E gv ρ ρ') (c : Name) (v : IVal) :
    EnvR K E gv ρ ((gOf c, v) :: ρ') :=
  ⟨fun y hy => (h.toV.ghostT (x := gOf c) (isG_gOf c) v) y (Bool.eq_false_iff.mp hy), h.2⟩

theorem GEnv.cons {ρ : IEnv} (h : GEnv K gv ρ) {x : FVarId} (hx : isG x = false) (v : IVal) :
    GEnv K gv ((x, v) :: ρ) := by
  intro c hc
  rw [find?_cons_ne (ne_gOf_of_isG hx c)]
  exact h c hc

/-! ## Parameters -/

theorem find?_zip_rev_notin {x : FVarId} : ∀ {ps : List FVarId} {vs : List IVal}, x ∉ ps →
    IEnv.find? (ps.zip vs).reverse x = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: vs, h => by
    simp only [List.zip_cons_cons, List.reverse_cons]
    rw [find?_append]
    rw [find?_zip_rev_notin (fun hm => h (List.mem_cons_of_mem _ hm))]
    have : p ≠ x := fun e => h (e ▸ List.mem_cons_self)
    rw [find?_cons_ne this]
    rfl

/-- `bindParams` with parameters that are not of the form `gOf c`. -/
theorem EnvR.bindParams {ρ ρ' : IEnv} (hρ : EnvR K E gv ρ ρ') {ps : List FVarId}
    (hps : ∀ p ∈ ps, isG p = false) {vs vs' : List IVal} (h : RL K E gv vs vs') :
    EnvR K E gv (LcnfProof.Impure.bindParams ρ ps vs) (LcnfProof.Impure.bindParams ρ' ps vs') := by
  unfold LcnfProof.Impure.bindParams
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [find?_append, find?_append]
    have := LPure.zip_rev_rel (ps := ps) h x
    revert this
    generalize IEnv.find? (ps.zip vs).reverse x = o
    generalize IEnv.find? (ps.zip vs').reverse x = o'
    intro this
    cases this with
    | none => exact hρ.1 x hx
    | some hv => exact .some hv
  · rw [find?_append, find?_zip_rev_notin (fun hm => by rw [hps x hm] at hx; cases hx)]
    exact hρ.2 x hx

theorem GEnv.bindParams {ρ : IEnv} (h : GEnv K gv ρ) {ps : List FVarId}
    (hps : ∀ p ∈ ps, isG p = false) (vs : List IVal) :
    GEnv K gv (LcnfProof.Impure.bindParams ρ ps vs) := by
  intro c hc
  unfold LcnfProof.Impure.bindParams
  rw [find?_append, find?_zip_rev_notin (fun hm => by have := hps _ hm; rw [isG_gOf] at this; cases this)]
  exact h c hc

/-- The environment of the leading parameters. -/
theorem GEnv.gParams (K : List Name) (gv : Name → IVal) :
    GEnv K gv ((K.map gOf).zip (K.map gv)).reverse := by
  intro c hc
  have hz : (K.map gOf).zip (K.map gv) = K.map fun c => (gOf c, gv c) := by
    clear hc
    induction K with
    | nil => rfl
    | cons a K ih => simp only [List.map_cons, List.zip_cons_cons]; rw [ih]
  rw [hz]
  unfold IEnv.find?
  have hmem : (gOf c, gv c) ∈ (K.map fun c => (gOf c, gv c)).reverse :=
    List.mem_reverse.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
  cases hf : List.find? (fun a => a.1 == gOf c) (K.map fun c => (gOf c, gv c)).reverse with
  | none =>
    have := List.find?_eq_none.mp hf _ hmem
    simp at this
  | some q =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1)
    simp only [beq_iff_eq] at h2
    rw [gOf_inj h2]
    rfl

/-- Values of the leading parameters in a target environment. -/
theorem argVals_gArgs {ρ : IEnv} (h : GEnv K gv ρ) : argVals ρ (gArgs K) = .ok (K.map gv) := by
  unfold argVals gArgs
  rw [List.toList_toArray]
  suffices H : ∀ L : List Name, (∀ c ∈ L, ρ.find? (gOf c) = some (gv c)) →
      (L.map fun c => Arg.fvar (gOf c)).mapM (argVal ρ) = .ok (L.map gv) from H K h
  intro L
  induction L with
  | nil => intro _; rfl
  | cons c L ih =>
    intro hL
    simp only [List.map_cons, List.mapM_cons]
    have e1 : argVal ρ (.fvar (gOf c)) = .ok (gv c) := by
      simp only [argVal, hL c List.mem_cons_self]; rfl
    rw [e1, ih (fun c' hc' => hL c' (List.mem_cons_of_mem _ hc'))]
    rfl

/-! ## Arguments -/

theorem argVals_rel {ρ ρ' : IEnv} (hρ : EnvR K E gv ρ ρ') {args : Array (Arg .impure)}
    {vs : List IVal} (h : argVals ρ args = .ok vs) :
    ∃ vs', argVals ρ' args = .ok vs' ∧ RL K E gv vs vs' :=
  LPure.argVals_relS hρ.toV hρ.2 h

/-! ## First-order values -/

/-- Values without partial applications and join points. -/
inductive FOv : IVal → Prop
  | erased : FOv .erased
  | num (n : Nat) : FOv (.num n)
  | str (s : String) : FOv (.str s)
  | ctor {i : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} :
      (∀ v ∈ objs, FOv v) → FOv (.ctor i objs sc)

theorem FOv.refl : ∀ {v : IVal}, FOv v → R K E gv v v
  | _, .erased => .erased
  | _, .num n => .num n
  | _, .str s => .str s
  | _, @FOv.ctor i objs sc h => .ctor (go objs h)
where
  go : ∀ (objs : List IVal), (∀ v ∈ objs, FOv v) → RL K E gv objs objs
    | [], _ => .nil
    | v :: objs, h => .cons (FOv.refl (h v List.mem_cons_self))
        (go objs fun w hw => h w (List.mem_cons_of_mem _ hw))

end Middle.Glob
