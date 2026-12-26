import LcnfProof.Keq.SimNat

/-!
# Run-time types of values

First-order types of LCNF run-time values: numbers, lists, pairs and the erased value. `HasTy t w`: the run-time
value `w` has type `t` (a list value is `List.nil` with any arguments, or `List.cons` applied to
an erased-or-other parameter, a head of the element type and a tail of the list type; a pair is
`Prod.mk` applied to two parameters and two components). `TyEnv Γ ρ`: every variable of `Γ` holds
a value of its type. `RTy.fields t k`: the number of parameters and the field types of the
constructor `k` of a value of type `t`.

These types are the invariant that obstacle (2) of the LCNF front report needs: the elements of a
list of numbers are numbers at run time, so `Nat.succ` of an element evaluates.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Total

/-- First-order run-time types. -/
inductive RTy where
  | nat
  | list (t : RTy)
  | prod (a b : RTy)
  /-- The erased value `◾` (type arguments: LCNF passes `◾` for a parameter whose type is a sort). -/
  | erased
  deriving DecidableEq, Repr, Inhabited

/-- `w` is a run-time value of type `t`. -/
inductive HasTy : RTy → Val → Prop
  | nat (n : Nat) : HasTy .nat (.nat n)
  | nil {t : RTy} {ws : List Val} : HasTy (.list t) (.ctor ``List.nil ws)
  | cons {t : RTy} {a h tl : Val} : HasTy t h → HasTy (.list t) tl →
      HasTy (.list t) (.ctor ``List.cons [a, h, tl])
  | prod {a b : RTy} {x y p q : Val} : HasTy a p → HasTy b q →
      HasTy (.prod a b) (.ctor ``Prod.mk [x, y, p, q])
  | erased : HasTy .erased .erased

/-- The variables of `Γ` hold values of their types. -/
def TyEnv (Γ : List (FVarId × RTy)) (ρ : Env) : Prop :=
  ∀ q t, (q, t) ∈ Γ → ∃ w, ρ.find? q = some w ∧ HasTy t w

/-- The number of parameters and the field types of the constructor `k` of a value of type `t`. -/
def RTy.fields : RTy → Name → Option (Nat × List RTy)
  | .list _, ``List.nil => some (1, [])
  | .list t, ``List.cons => some (1, [t, .list t])
  | .prod a b, ``Prod.mk => some (2, [a, b])
  | _, _ => none

theorem TyEnv.nil (ρ : Env) : TyEnv [] ρ := fun _ _ h => by cases h

theorem TyEnv.mono {Γ Γ' : List (FVarId × RTy)} {ρ : Env} (h : TyEnv Γ ρ)
    (hs : ∀ qt ∈ Γ', qt ∈ Γ) : TyEnv Γ' ρ := fun q t hq => h q t (hs _ hq)

theorem TyEnv.cons {Γ : List (FVarId × RTy)} {ρ : Env} (h : TyEnv Γ ρ) {x : FVarId}
    (hx : ρ.find? x = none) (w : Val) : TyEnv Γ ((x, w) :: ρ) := by
  intro q t hq
  obtain ⟨w', hw', ht⟩ := h q t hq
  have hqx : q ≠ x := by intro e; subst e; rw [hx] at hw'; cases hw'
  exact ⟨w', by rw [Keq.Env.find?_cons_ne hqx]; exact hw', ht⟩

theorem TyEnv.bindParams {Γ : List (FVarId × RTy)} {ρ : Env} (h : TyEnv Γ ρ) {ps : List FVarId}
    (hfresh : ∀ y ∈ ps, Env.find? ρ y = none) (vs : List Val) :
    TyEnv Γ (LcnfProof.bindParams ρ ps vs) := by
  intro q t hq
  obtain ⟨w, hw, ht⟩ := h q t hq
  have hqx : q ∉ ps := by intro hm; rw [hfresh q hm] at hw; cases hw
  exact ⟨w, by rw [← hw]; exact Keq.lk_bind_notin ps vs ρ hqx, ht⟩

theorem TyEnv.append {Γ Γ' : List (FVarId × RTy)} {ρ : Env} (h : TyEnv Γ ρ) (h' : TyEnv Γ' ρ) :
    TyEnv (Γ ++ Γ') ρ := by
  intro q t hq
  rcases List.mem_append.mp hq with hq | hq
  · exact h q t hq
  · exact h' q t hq

/-- The fields of a value of type `t`, at the constructor `k` with `np` parameters, have the
types that `RTy.fields` gives. -/
theorem HasTy.fields {t : RTy} {k : Name} {ws : List Val} {np : Nat} {fts : List RTy}
    (h : HasTy t (.ctor k ws)) (hf : t.fields k = some (np, fts)) :
    ∀ (j : Nat) (u : RTy) (w : Val), fts[j]? = some u → (ws.drop np)[j]? = some w → HasTy u w := by
  intro j u w hu hw
  cases h with
  | nil => simp [RTy.fields] at hf; obtain ⟨-, rfl⟩ := hf; simp at hu
  | cons hh ht =>
    simp only [RTy.fields, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    match j, hu, hw with
    | 0, hu, hw => simp at hu hw; subst hu hw; exact hh
    | 1, hu, hw => simp at hu hw; subst hu hw; exact ht
    | _ + 2, hu, _ => simp at hu
  | prod ha hb =>
    simp only [RTy.fields, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    match j, hu, hw with
    | 0, hu, hw => simp at hu hw; subst hu hw; exact ha
    | 1, hu, hw => simp at hu hw; subst hu hw; exact hb
    | _ + 2, hu, _ => simp at hu

/-- The typed fields of an alternative: binding the fields `ps` to the values `ws.drop np` of a
value of type `t` at `k` gives an environment where `ps.zip fts` holds. -/
theorem TyEnv.fields {t : RTy} {k : Name} {ws : List Val} {np : Nat} {fts : List RTy}
    (h : HasTy t (.ctor k ws)) (hf : t.fields k = some (np, fts)) {ps : List FVarId}
    (hnd : ps.Nodup) (hl : ps.length = fts.length) (ρ : Env) :
    TyEnv (ps.zip fts) (LcnfProof.bindParams ρ ps (ws.drop np)) := by
  intro q u hq
  obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hq
  have hjp : j < ps.length := by simp at hj; omega
  have hjf : j < fts.length := by simp at hj; omega
  have hz : (ps.zip fts)[j] = (ps[j]'hjp, fts[j]'hjf) := List.getElem_zip
  rw [hjq] at hz
  simp only [Prod.mk.injEq] at hz
  obtain ⟨hq', hu'⟩ := hz
  -- the field values: a value of `t` at `k` has as many fields as `fts`
  have hlen : j < (ws.drop np).length := by
    cases h with
    | nil => simp [RTy.fields] at hf; obtain ⟨-, rfl⟩ := hf; simp at hjf
    | cons =>
      simp only [RTy.fields, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf; simp at hjf ⊢; omega
    | prod =>
      simp only [RTy.fields, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf; simp at hjf ⊢; omega
  refine ⟨(ws.drop np)[j], ?_, h.fields hf j u _ (by rw [hu']; simp [hjf]) (List.getElem?_eq_getElem hlen)⟩
  unfold Env.find? LcnfProof.bindParams
  rw [Keq.lk_bind_mem ps (ws.drop np) ρ hnd j q _ (by rw [hq']; simp [hjp]) (List.getElem?_eq_getElem hlen)]

/-- The field types of the constructor `k` of a value of type `t` (empty if none). -/
def RTy.fieldTys (t : RTy) (k : Name) : List RTy :=
  match t.fields k with
  | some (_, fts) => fts
  | none => []

/-- The variables of `ps` whose type in `fts` is `nat`. -/
def natOfTy (ps : List FVarId) (fts : List RTy) : List FVarId :=
  ((ps.zip fts).filter (·.2 == .nat)).map (·.1)

theorem natEnv_natOfTy {ps : List FVarId} {fts : List RTy} {ρ : Env} (h : TyEnv (ps.zip fts) ρ) :
    Keq.NatEnv (natOfTy ps fts) ρ := by
  intro q hq
  unfold natOfTy at hq
  obtain ⟨⟨q', t⟩, hm, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hz, ht⟩ := List.mem_filter.mp hm
  simp only [beq_iff_eq] at ht
  subst ht
  obtain ⟨w, hw, hwt⟩ := h _ _ hz
  cases hwt with
  | nat n => exact ⟨n, hw⟩

theorem natEnv_append {N N' : List FVarId} {ρ : Env} (h : Keq.NatEnv N ρ) (h' : Keq.NatEnv N' ρ) :
    Keq.NatEnv (N ++ N') ρ := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact h q hq
  · exact h' q hq

end LcnfProof.Total
