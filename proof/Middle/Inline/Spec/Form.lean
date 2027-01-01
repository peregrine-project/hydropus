import Middle.Inline.Spec.Val

/-!
# Specialisation on function arguments: forms

* `matchPs_ok`: matching is right. `findCopy_ok`, `findCopyP_ok`: so is the choice of a copy.
* `Bound`: environments that bind given variables to given values.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Spec

open LcnfProof.Impure
open Middle.Known (find?_cons_eq find?_cons_ne)

/-! ## The open places -/

mutual
theorem PV.holes : ∀ {p : Pat} {v : IVal} {us : List IVal}, PV p v us → ∀ x, us.length = (holes p x).length
  | .any, _, _, .any _, _ => rfl
  | .pap _ _, _, _, .pap h, x => PVs.holesL h x 0
  | .ctor _ _, _, _, .ctor h, x => PVs.holesL h x 0
theorem PVs.holesL : ∀ {ps : List Pat} {vs us : List IVal}, PVs ps vs us → ∀ x i, us.length = (holesL ps x i).length
  | [], _, _, .nil, _, _ => rfl
  | _ :: _, _, _, .cons h h', x, i => by
    simp only [Spec.holesL, List.length_append, PV.holes h (sub x i), PVs.holesL h' x (i + 1)]
end

/-- The number of the open values is that of the parameters of the copy. -/
theorem PVs.holesPs : ∀ {ps : List Pat} {vs us : List IVal}, PVs ps vs us → ∀ {xs : List FVarId}, ps.length = xs.length →
    us.length = (holesPs ps xs).length
  | [], _, _, .nil, _, _ => by simp [Spec.holesPs]
  | _ :: _, _, _, .cons h h', x :: xs, hl => by
    simp only [Spec.holesPs, List.length_append, PV.holes h x, PVs.holesPs h' (Nat.succ.inj hl)]
  | _ :: _, _, _, .cons _ _, [], hl => by cases hl

theorem ciEq_eq {i j : CtorInfo} (h : ciEq i j = true) : i = j := by
  cases i; cases j
  simpa [ciEq, and_assoc] using h

mutual
/-- **Matching is right**: the open arguments have values, and with them the value has the form. -/
theorem matchP_ok {K : KEnv} {ρ : IEnv} (hK : Inv K ρ) : ∀ {p : Pat} {t : KT} {bs : List Ar} {v : IVal}, matchP K p t = some bs →
    TV ρ t v → ∃ us, bs.mapM (argVal ρ) = .ok us ∧ PV p v us
  | .any, .var a, bs, v, h, .var h1 => by
    simp only [matchP] at h
    cases h
    exact ⟨[v], mapM_cons_ok h1 rfl, .any v⟩
  | .any, .pap _ _, _, _, h, _ => by simp [matchP] at h
  | .any, .ctor _ _, _, _, h, _ => by simp [matchP] at h
  | .pap f ps, t, bs, v, h, ht => by
    have ht := ht.res hK
    simp only [matchP] at h
    cases hr : res K t with
    | var _ => rw [hr] at h; cases h
    | ctor _ _ => rw [hr] at h; cases h
    | pap g ts =>
      rw [hr] at h ht
      simp only at h
      split at h
      · rename_i e
        obtain rfl : f = g := by simpa using e
        cases ht with
        | pap hts =>
          obtain ⟨us, h1, h2⟩ := matchPs_ok hK h hts
          exact ⟨us, h1, .pap h2⟩
      · cases h
  | .ctor i ps, t, bs, v, h, ht => by
    have ht := ht.res hK
    simp only [matchP] at h
    cases hr : res K t with
    | var _ => rw [hr] at h; cases h
    | pap _ _ => rw [hr] at h; cases h
    | ctor j ts =>
      rw [hr] at h ht
      simp only at h
      split at h
      · rename_i e
        obtain rfl := ciEq_eq e
        cases ht with
        | ctor hts =>
          obtain ⟨us, h1, h2⟩ := matchPs_ok hK h hts
          exact ⟨us, h1, .ctor h2⟩
      · cases h
theorem matchPs_ok {K : KEnv} {ρ : IEnv} (hK : Inv K ρ) : ∀ {ps : List Pat} {ts : List KT} {bs : List Ar} {vs : List IVal},
    matchPs K ps ts = some bs → TVs ρ ts vs → ∃ us, bs.mapM (argVal ρ) = .ok us ∧ PVs ps vs us
  | [], [], _, _, h, .nil => by
    simp only [matchPs] at h
    cases h
    exact ⟨[], rfl, .nil⟩
  | [], _ :: _, _, _, h, _ => by simp [matchPs] at h
  | _ :: _, [], _, _, h, _ => by simp [matchPs] at h
  | p :: ps, t :: ts, bs, _, h, .cons ht hts => by
    simp only [matchPs] at h
    split at h
    · rename_i l l' h1 h2
      cases h
      obtain ⟨us, e1, hp⟩ := matchP_ok hK h1 ht
      obtain ⟨us', e2, hps⟩ := matchPs_ok hK h2 hts
      exact ⟨us ++ us', mapM_append_ok e1 e2, .cons hp hps⟩
    · cases h
end

/-- The copy that is chosen is in the table, is one of `f`, and the arguments have its forms. -/
theorem findCopy_ok {K : KEnv} {f g : Name} {ts : List KT} {bs : List Ar} : ∀ {T : Table}, findCopy K f ts T = some (g, bs) →
    ∃ e ∈ T, e.fn = f ∧ e.name = g ∧ matchPs K e.pats ts = some bs
  | [], h => by cases h
  | e :: T, h => by
    have rest : findCopy K f ts T = some (g, bs) → ∃ e' ∈ e :: T, e'.fn = f ∧ e'.name = g ∧ matchPs K e'.pats ts = some bs := by
      intro h
      obtain ⟨e', hm, h'⟩ := findCopy_ok h
      exact ⟨e', List.mem_cons_of_mem _ hm, h'⟩
    simp only [findCopy] at h
    split at h
    · rename_i hf
      split at h
      · rename_i bs' hb
        cases h
        exact ⟨e, List.mem_cons_self, by simpa using hf, rfl, hb⟩
      · exact rest h
    · exact rest h

/-! ## The variables of a copy -/

theorem nodup_iff : ∀ {l : List FVarId}, nodup l = true ↔ l.Nodup
  | [] => by simp [nodup]
  | x :: l => by simp [nodup, nodup_iff (l := l)]

mutual
theorem holes_sub : ∀ (p : Pat) (x : FVarId), (holes p x).Sublist (binds p x)
  | .any, _ => List.Sublist.refl _
  | .pap _ ps, x => (holesL_sub ps x 0).cons x
  | .ctor _ ps, x => (holesL_sub ps x 0).cons x
theorem holesL_sub : ∀ (ps : List Pat) (x : FVarId) (i : Nat), (holesL ps x i).Sublist (bindsL ps x i)
  | [], _, _ => List.Sublist.refl _
  | p :: ps, x, i => (holes_sub p (sub x i)).append (holesL_sub ps x (i + 1))
end

theorem holesPs_sub : ∀ (ps : List Pat) (xs : List FVarId), (holesPs ps xs).Sublist (bindsPs ps xs)
  | [], _ => by simp [holesPs, bindsPs]
  | _ :: _, [] => by simp [holesPs, bindsPs]
  | p :: ps, x :: xs => (holes_sub p x).append (holesPs_sub ps xs)

theorem self_sub (p : Pat) (x : FVarId) : [x].Sublist (binds p x) := by
  cases p with
  | any => exact List.Sublist.refl _
  | pap _ ps => simp [binds]
  | ctor _ ps => simp [binds]

theorem self_mem (p : Pat) (x : FVarId) : x ∈ binds p x := (self_sub p x).subset List.mem_cons_self

/-- The parameters of the function are among the variables of the copy. -/
theorem params_sub : ∀ (ps : List Pat) (xs : List FVarId), ps.length = xs.length → xs.Sublist (bindsPs ps xs)
  | [], [], _ => List.Sublist.refl _
  | p :: ps, x :: xs, h => (self_sub p x).append (params_sub ps xs (Nat.succ.inj h))
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-! ## Environments that bind variables to values -/

/-- `ρ` binds the variables `xs` to the values `vs`. -/
def Bound (ρ : IEnv) (xs : List FVarId) (vs : List IVal) : Prop := xs.map ρ.find? = vs.map some

theorem Bound.append {ρ : IEnv} {xs ys : List FVarId} {vs ws : List IVal} (h : Bound ρ (xs ++ ys) (vs ++ ws))
    (hl : vs.length = xs.length) : Bound ρ xs vs ∧ Bound ρ ys ws := by
  unfold Bound at h ⊢
  rw [List.map_append, List.map_append] at h
  exact List.append_inj h (by simp [hl])

theorem Bound.congr {ρ ρ' : IEnv} {xs : List FVarId} {vs : List IVal} (h : Bound ρ xs vs) (he : ∀ x ∈ xs, ρ'.find? x = ρ.find? x) :
    Bound ρ' xs vs := by
  unfold Bound at h ⊢
  rw [← h]
  exact List.map_congr_left he

theorem Bound.cons {ρ : IEnv} {x : FVarId} {xs : List FVarId} {v : IVal} {vs : List IVal} (h : ρ.find? x = some v)
    (h' : Bound ρ xs vs) : Bound ρ (x :: xs) (v :: vs) := by
  unfold Bound at h' ⊢
  rw [List.map_cons, List.map_cons, h, h']


/-- Forms that are all open. -/
theorem all_any : ∀ {ps : List Pat}, ps.all Pat.isAny = true → ps = List.replicate ps.length .any
  | [], _ => rfl
  | .any :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.length_cons, List.replicate_succ, ← all_any h.2]
  | .pap _ _ :: _, h => by simp [Pat.isAny] at h
  | .ctor _ _ :: _, h => by simp [Pat.isAny] at h

/-- The copy that is chosen for a partial application is in the table, is one of `f`, the captured values have its forms, and the other places are open. -/
theorem findCopyP_ok {K : KEnv} {f g : Name} {ts : List KT} {bs : List Ar} : ∀ {T : Table}, findCopyP K f ts T = some (g, bs) →
    ∃ e ∈ T, ∃ qs k, e.fn = f ∧ e.name = g ∧ e.pats = qs ++ List.replicate k .any ∧ 0 < k ∧ matchPs K qs ts = some bs
  | [], h => by cases h
  | e :: T, h => by
    have rest : findCopyP K f ts T = some (g, bs) →
        ∃ e' ∈ e :: T, ∃ qs k, e'.fn = f ∧ e'.name = g ∧ e'.pats = qs ++ List.replicate k .any ∧ 0 < k ∧ matchPs K qs ts = some bs := by
      intro h
      obtain ⟨e', hm, h'⟩ := findCopyP_ok h
      exact ⟨e', List.mem_cons_of_mem _ hm, h'⟩
    simp only [findCopyP] at h
    split at h
    · rename_i hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨h1, h2⟩, h3⟩ := hf
      split at h
      · rename_i bs' hb
        cases h
        refine ⟨e, List.mem_cons_self, e.pats.take ts.length, (e.pats.drop ts.length).length, by simpa using h1, rfl, ?_, ?_, hb⟩
        · rw [← all_any h3, List.take_append_drop]
        · rw [List.length_drop]; omega
      · exact rest h
    · exact rest h

section Run

variable {P' : IProg}

theorem evalLet_pap_ok {ρ : IEnv} {f : Name} {as : Array Ar} {vs : List IVal} {a : Nat} (h : argVals ρ as = .ok vs)
    (har : P'.arity? f = some a) (hlt : vs.length < a) (n : Nat) : evalLet P' (n + 1) ρ (.pap f as) = .ok (.pap f vs) := by
  simp only [evalLet]
  refine bind_eq_ok.mpr ⟨vs, h, ?_⟩
  simp [har, hlt]

theorem evalLet_ctor_ok {ρ : IEnv} {i : CtorInfo} {as : Array Ar} {vs : List IVal} (h : argVals ρ as = .ok vs)
    (hl : vs.length = i.size) (n : Nat) : evalLet P' (n + 1) ρ (.ctor i as) = .ok (.ctor i vs []) := by
  simp only [evalLet]
  refine bind_eq_ok.mpr ⟨vs, h, ?_⟩
  simp [hl]

end Run

end Middle.Inline.Spec
