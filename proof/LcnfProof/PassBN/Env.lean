import LcnfProof.PassBN.RunM
import LcnfProof.PassB.FuelMono

/-!
# λpure environments of the simulation of pass B

The compiler numbers its variables by one counter; `pbVar m` is the variable numbered `m`. A run of
a compiled term from the counter `n` to `n'` binds only variables numbered in `[n, n')`
(`DomIn n n' δ`); an environment `σ` that binds no variable numbered from `n` on (`FreshFrom n σ`,
`PassBN/Spec.lean`) is
not shadowed by such bindings. The relation `EnvRel` and the arguments of a pending constructor are
preserved by them (`EnvRel.append`, `mapM_find?_append`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

instance instLawfulMonadResPassB : LawfulMonad Res := LawfulMonad.mk'
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

/-- The variable numbered `m` (`freshVar`). -/
def pbVar (m : Nat) : FVarId := ⟨.num `_pb m⟩

theorem pbVar_inj {a b : Nat} : pbVar a = pbVar b ↔ a = b := by
  constructor
  · intro h; simp only [pbVar, FVarId.mk.injEq, Name.num.injEq, true_and] at h; exact h
  · rintro rfl; rfl

theorem pbVar_ne_deadVar (m : Nat) : pbVar m ≠ deadVar := by
  simp [pbVar, deadVar]

theorem runM_freshVar' {lenv : GlobalDeclarations} {st st' : St} {x : FVarId} :
    runM freshVar lenv st = .ok (x, st') ↔
      x = pbVar st.nextVar ∧ st' = { st with nextVar := st.nextVar + 1 } := by
  rw [runM_freshVar]
  simp only [Except.ok.injEq, Prod.mk.injEq, pbVar]
  exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩

/-! ## Lookups -/

theorem IEnv.find?_nil {x : FVarId} : IEnv.find? [] x = none := rfl

theorem IEnv.find?_cons_self {x : FVarId} {w : IVal} {σ : IEnv} :
    IEnv.find? ((x, w) :: σ) x = some w := by
  simp [IEnv.find?]

theorem IEnv.find?_cons_ne {x y : FVarId} {w : IVal} {σ : IEnv} (h : y ≠ x) :
    IEnv.find? ((y, w) :: σ) x = IEnv.find? σ x := by
  simp [IEnv.find?, h]

theorem IEnv.find?_append {x : FVarId} {δ σ : IEnv} :
    IEnv.find? (δ ++ σ) x = (IEnv.find? δ x).or (IEnv.find? σ x) := by
  simp only [IEnv.find?, List.find?_append]
  cases List.find? (fun p => p.1 == x) δ <;> simp

theorem IEnv.find?_eq_none {x : FVarId} {δ : IEnv} (h : ∀ p ∈ δ, p.1 ≠ x) :
    IEnv.find? δ x = none := by
  simp only [IEnv.find?, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  intro p hp e; exact h p hp e

theorem IEnv.find?_mem {x : FVarId} {δ : IEnv} {w : IVal} (h : IEnv.find? δ x = some w) :
    (x, w) ∈ δ := by
  simp only [IEnv.find?, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have h1 := List.mem_of_find?_eq_some hp
  have h2 := List.find?_some hp
  simp only [beq_iff_eq] at h2
  rw [← h2]; exact h1

/-! ## Fresh bindings -/

/-- `δ` binds only variables numbered in `[n, n')`. -/
def DomIn (n n' : Nat) (δ : IEnv) : Prop := ∀ p ∈ δ, ∃ m, n ≤ m ∧ m < n' ∧ p.1 = pbVar m

theorem DomIn.nil {n n' : Nat} : DomIn n n' [] := by simp [DomIn]

theorem DomIn.mono {n n' a b : Nat} {δ : IEnv} (h : DomIn n n' δ) (ha : a ≤ n) (hb : n' ≤ b) :
    DomIn a b δ := by
  intro p hp
  obtain ⟨m, h1, h2, h3⟩ := h p hp
  exact ⟨m, by omega, by omega, h3⟩

theorem DomIn.append {n n' : Nat} {δ1 δ2 : IEnv} (h1 : DomIn n n' δ1) (h2 : DomIn n n' δ2) :
    DomIn n n' (δ1 ++ δ2) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h1 p hp
  · exact h2 p hp

theorem DomIn.cons {n n' m : Nat} {w : IVal} {δ : IEnv} (hm : n ≤ m) (hm' : m < n')
    (h : DomIn n n' δ) : DomIn n n' ((pbVar m, w) :: δ) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨m, hm, hm', rfl⟩
  · exact h p hp

theorem FreshFrom.mono {n n' : Nat} {σ : IEnv} (h : FreshFrom n σ) (hn : n ≤ n') :
    FreshFrom n' σ := fun m hm => h m (Nat.le_trans hn hm)

theorem FreshFrom.nil {n : Nat} : FreshFrom n [] := fun _ _ => rfl

theorem DomIn.find?_none {n n' : Nat} {δ : IEnv} {x : FVarId} (hd : DomIn n n' δ)
    (hx : ∀ m, n ≤ m → x ≠ pbVar m) : IEnv.find? δ x = none := by
  apply IEnv.find?_eq_none
  intro p hp e
  obtain ⟨m, h1, _, h3⟩ := hd p hp
  exact hx m h1 (e ▸ h3)

theorem FreshFrom.ne_of_find? {n : Nat} {σ : IEnv} {x : FVarId} {w : IVal} (hf : FreshFrom n σ)
    (hx : IEnv.find? σ x = some w) : ∀ m, n ≤ m → x ≠ pbVar m := by
  intro m hm e
  have := hf m hm
  simp only [pbVar] at e
  rw [e] at hx; rw [hx] at this; cases this

theorem find?_append_of_fresh {n n' : Nat} {δ σ : IEnv} {x : FVarId} {w : IVal}
    (hd : DomIn n n' δ) (hf : FreshFrom n σ) (hx : IEnv.find? σ x = some w) :
    IEnv.find? (δ ++ σ) x = some w := by
  rw [IEnv.find?_append, hd.find?_none (hf.ne_of_find? hx), hx]; rfl

theorem FreshFrom.append {n n' : Nat} {δ σ : IEnv} (hd : DomIn n n' δ) (hf : FreshFrom n σ)
    (hn : n ≤ n') : FreshFrom n' (δ ++ σ) := by
  intro m hm
  show IEnv.find? (δ ++ σ) (pbVar m) = none
  have h1 : IEnv.find? δ (pbVar m) = none := by
    apply IEnv.find?_eq_none
    intro p hp e
    obtain ⟨k, _, h2, h3⟩ := hd p hp
    rw [e] at h3; have := pbVar_inj.mp h3; omega
  have h2 : IEnv.find? σ (pbVar m) = none := hf m (by omega)
  rw [IEnv.find?_append, h1, h2]; rfl

theorem find?_deadVar_append {n n' : Nat} {δ σ : IEnv} (hd : DomIn n n' δ)
    (h : IEnv.find? σ deadVar = none) : IEnv.find? (δ ++ σ) deadVar = none := by
  rw [IEnv.find?_append, hd.find?_none (fun m _ e => pbVar_ne_deadVar m e.symm), h]; rfl

/-! ## Relations under fresh bindings -/

theorem EnvRel.append {lenv : GlobalDeclarations} {O : Name → Option Origin} {ρ : List EVal}
    {Γ : List FVarId} {σ δ : IEnv} {n n' : Nat} (h : EnvRel lenv O ρ Γ σ) (hd : DomIn n n' δ)
    (hf : FreshFrom n σ) : EnvRel lenv O ρ Γ (δ ++ σ) := by
  refine ⟨h.1, fun i x hi hx => ?_⟩
  obtain ⟨v, w, h1, h2, h3⟩ := h.2 i x hi hx
  exact ⟨v, w, h1, find?_append_of_fresh hd hf h2, h3⟩

theorem mapM_find?_append {n n' : Nat} {δ σ : IEnv} (hd : DomIn n n' δ) (hf : FreshFrom n σ) :
    ∀ {xs : List FVarId} {ws : List IVal}, xs.mapM (IEnv.find? σ) = some ws →
      xs.mapM (IEnv.find? (δ ++ σ)) = some ws
  | [], ws, h => h
  | x :: xs, ws, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨w, hw, ws', hws, rfl⟩ := h
    exact ⟨w, find?_append_of_fresh hd hf hw, ws', mapM_find?_append hd hf hws, rfl⟩

theorem argVals_args {σ : IEnv} : ∀ {xs : List FVarId} {ws : List IVal},
    xs.mapM (IEnv.find? σ) = some ws → Impure.argVals σ (args xs) = .ok ws
  | [], ws, h => by cases h; rfl
  | x :: xs, ws, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws, rfl⟩ := h
    have ih := argVals_args hws
    simp only [Impure.argVals, args, List.map_cons, List.toList_toArray, List.mapM_cons] at ih ⊢
    rw [ih]
    simp [Impure.argVal, hw, Res.ofOption, bind, Res.bind, pure]

theorem mapM_find?_length {σ : IEnv} : ∀ {xs : List FVarId} {ws : List IVal},
    xs.mapM (IEnv.find? σ) = some ws → ws.length = xs.length
  | [], ws, h => by cases h; rfl
  | x :: xs, ws, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws, rfl⟩ := h
    simp [mapM_find?_length hws]

theorem mapM_find?_append_list {σ : IEnv} {xs ys : List FVarId} {ws vs : List IVal}
    (h1 : xs.mapM (IEnv.find? σ) = some ws) (h2 : ys.mapM (IEnv.find? σ) = some vs) :
    (xs ++ ys).mapM (IEnv.find? σ) = some (ws ++ vs) := by
  rw [List.mapM_append, h1, h2]; rfl

/-! ## Fuel -/

theorem evalLet_mono {P : IProg} {n m : Nat} {ρ : IEnv} {e : LetValue .impure} {r : IVal}
    (h : Impure.evalLet P n ρ e = .ok r) (hnm : n ≤ m) : Impure.evalLet P m ρ e = .ok r := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (fuel_step P _).2.1 _ _ _ ih

/-- A `let` runs its continuation in the environment extended by the value. -/
theorem evalCode_letV {P : IProg} {σ : IEnv} {x : FVarId} {e : LetValue .impure}
    {k : Code .impure} {n1 n2 : Nat} {w R : IVal} (h1 : Impure.evalLet P n1 σ e = .ok w)
    (h2 : Impure.evalCode P n2 ((x, w) :: σ) k = .ok R) :
    ∃ m, Impure.evalCode P m σ (letV x e k) = .ok R := by
  refine ⟨max n1 n2 + 1, ?_⟩
  simp only [letV, Impure.evalCode]
  rw [evalLet_mono h1 (Nat.le_max_left _ _)]
  exact evalCode_mono h2 (Nat.le_max_right _ _)

end LcnfProof.PassB.N
