import Middle.E2E.RealRuns

/-!
# Runs of the source for recursion on a number

Rules to prove `RunsTo P c f` by induction on the argument, for a definition `c` by `Nat.rec`.

* `IsNum.runs`: a numeral evaluates to itself. `Runs.succ`, `Runs.beta`, `Runs.unfold`: successor, application of a function, a definition.
* `natRecB`: the check that the program declares `Nat` and its recursor.
* `Runs.natRec`: **the induction.** If the value of the zero case is `V 0`, and the value of the successor case takes `k` and `V k` to `V (k + 1)`,
  then the recursor takes `k` to `V k`.
-/

set_option autoImplicit false

namespace KleeneReal
open Lean Erasure EraseProof

variable {P : List ConstantInfo}

/-! ## Numerals -/

theorem IsNum.lift {v : Lean.Expr} {m : ℕ} (h : IsNum v m) (s d : ℕ) : v.liftLooseBVars' s d = v := by
  induction h with
  | lit k => rfl
  | zero => rfl
  | succ _ ih => exact congrArg (Lean.Expr.app _) ih

/-- The constructors of `Nat` and their numbers of parameters and fields. -/
def natCtorsOK (P : List ConstantInfo) : Bool := match findDecl P ``Nat.zero, findDecl P ``Nat.succ with
  | some (.ctorInfo z), some (.ctorInfo s) =>
    z.induct == ``Nat && z.cidx == 0 && z.numParams == 0 && z.numFields == 0 && (s.induct == ``Nat && s.cidx == 1 && s.numParams == 0 && s.numFields == 1)
  | _, _ => false

theorem natCtorsOK_ok (h : natCtorsOK P = true) :
    (∃ z, findDecl P ``Nat.zero = some (.ctorInfo z) ∧ z.induct = ``Nat ∧ z.cidx = 0 ∧ z.numParams = 0 ∧ z.numFields = 0) ∧
      ∃ s, findDecl P ``Nat.succ = some (.ctorInfo s) ∧ s.induct = ``Nat ∧ s.cidx = 1 ∧ s.numParams = 0 ∧ s.numFields = 1 := by
  unfold natCtorsOK at h
  split at h
  · rename_i z s hz hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, ⟨⟨a', b'⟩, c'⟩, d'⟩ := h
    exact ⟨⟨z, hz, a, b, c, d⟩, s, hs, a', b', c', d'⟩
  · cases h

theorem Runs.zero (hP : natCtorsOK P = true) : Runs P (.const ``Nat.zero .nil) (.const ``Nat.zero .nil) := fun _ => by
  obtain ⟨⟨z, hz, -, -, h1, h2⟩, -⟩ := natCtorsOK_ok hP
  exact SrcEval.ctor (as := .nil) (vs := .nil) hz (by rw [h1, h2]; rfl) rfl (fun _ _ _ h => nomatch h)

theorem Runs.succ (hP : natCtorsOK P = true) {a v : Lean.Expr} (h : Runs P a v) :
    Runs P (.app (.const ``Nat.succ .nil) a) (.app (.const ``Nat.succ .nil) v) := fun C => by
  obtain ⟨-, s, hs, -, -, h1, h2⟩ := natCtorsOK_ok hP
  refine SrcEval.ctor (c := ``Nat.succ) (us := .nil) (as := a :: .nil) (vs := v :: .nil) hs (by rw [h1, h2]; rfl) rfl (fun i a' v' h3 h4 => ?_)
  rcases i with _ | i <;> simp at h3 h4
  subst h3 h4
  exact h C

theorem Runs.lit (k : ℕ) : Runs P (.lit (.natVal k)) (.lit (.natVal k)) := fun _ => .lit

/-- A numeral evaluates to itself. -/
theorem IsNum.runs (hP : natCtorsOK P = true) {v : Lean.Expr} {m : ℕ} (h : IsNum v m) : Runs P v v := by
  induction h with
  | lit k => exact .lit k
  | zero => exact .zero hP
  | succ _ ih => exact .succ hP ih

/-! ## Functions and definitions -/

theorem Runs.lam (n : Name) (A b : Lean.Expr) (bi : BinderInfo) : Runs P (.lam n A b bi) (.lam n A b bi) := fun _ => .atom trivial

/-- The application of an abstraction. -/
theorem Runs.beta {n : Name} {A b a a' v : Lean.Expr} {bi : BinderInfo} (ha : Runs P a a') (hb : Runs P (b.instantiate1' a') v) :
    Runs P (.app (.lam n A b bi) a) v :=
  fun C => .beta (by rintro ⟨c, us, ar, h, -⟩; cases h) (.atom trivial) (ha C) (hb C)

/-- The application of an abstraction to two arguments. -/
theorem Runs.beta₂ {n n' : Name} {A A' b a a₁ c c₁ v : Lean.Expr} {bi bi' : BinderInfo} (ha : Runs P a a₁) (hc : Runs P c c₁)
    {b' : Lean.Expr} (hb' : (Lean.Expr.lam n' A' b bi').instantiate1' a₁ = .lam n' A' b' bi') (hb : Runs P (b'.instantiate1' c₁) v) :
    Runs P (.app (.app (.lam n A (.lam n' A' b bi') bi) a) c) v :=
  fun C => .beta (by rintro ⟨c, us, ar, h, -⟩; cases h)
    (.beta (by rintro ⟨c, us, ar, h, -⟩; cases h) (.atom trivial) (ha C) (by rw [hb']; exact .atom trivial)) (hc C) (hb C)

/-- The application of a definition whose value is an abstraction. -/
theorem Runs.unfold {c n : Name} {us : List Level} {ci : ConstantInfo} {A b body a a' v : Lean.Expr} {bi : BinderInfo}
    (hu : (srcEnv P).unfold? c = some (ci, body)) (hs : specialArity (srcEnv P) c = none)
    (hl : Pure.instLevels ci.levelParams us body = .lam n A b bi) (ha : Runs P a a') (hb : Runs P (b.instantiate1' a') v) :
    Runs P (.app (.const c us) a) v :=
  fun C => .beta (by rintro ⟨c', us', ar, h, h', -⟩; cases h; rw [hs] at h'; cases h') (.delta hu (by rw [hl]; exact .atom trivial)) (ha C) (hb C)

/-! ## The recursor -/

/-- The induction hypotheses of a constructor are about its last fields. -/
def trailingB (m : RecMinor) (n i : ℕ) : Bool :=
  m.fields.length == n && match m.ihs with
    | [] => i == 0
    | [h] => i == 1 && h.field + 1 == n && h.binders.isEmpty
    | _ => false

theorem trailingB_ok {m : RecMinor} {n i : ℕ} (h : trailingB m n i = true) :
    m.ihs.map (fun h => (h.field, h.binders)) = (List.range' (m.fields.length - m.ihs.length) m.ihs.length).map fun f => (f, .nil) := by
  unfold trailingB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · rename_i h; simp [h]
  · rename_i x h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1 h2
    simp only [h, List.map_cons, List.map_nil, List.length_cons, List.length_nil, h2.2, h1]
    rw [← h2.1.2]; rfl
  · cases h2

/-- The program declares `Nat`, its constructors and its recursor in the standard form. -/
def natRecB (P : List ConstantInfo) : Bool := natCtorsOK P && match findDecl P ``Nat.rec with
  | some (.recInfo rv) => rv.all == (``Nat :: .nil) && rv.numIndices == 0 && rv.numParams == 0 && rv.numMotives == 1 && rv.numMinors == 2 &&
    match (srcEnv P).recBlock? rv with
    | some ([_], cvs) => match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
      | some (_, [m₀, m₁]) => trailingB m₀ 0 0 && m₀.ihs.isEmpty && trailingB m₁ 1 1 && ((m₁.ihs.map (·.field)) == (0 :: .nil))
      | _ => false
    | _ => false
  | _ => false

/-- **Recursion on a number.** `vz` and `vs` are the values of the two cases. -/
theorem Runs.natRec (hP : natRecB P = true) (us : List Level) (M : Lean.Expr) {z s vz vs : Lean.Expr} (hz : Runs P z vz) (hs : Runs P s vs)
    (hz' : Runs P vz vz) (hs' : Runs P vs vs) (V : ℕ → Lean.Expr) (h0 : Runs P vz (V 0))
    (h1 : ∀ k, Runs P (.app (.app vs (.lit (.natVal k))) (V k)) (V (k + 1))) (k : ℕ) :
    Runs P (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) (.lit (.natVal k))) (V k) := by
  unfold natRecB at hP
  rw [Bool.and_eq_true] at hP
  obtain ⟨hc, hP⟩ := hP
  obtain ⟨⟨cz, z0, z1, z2, z3, z4⟩, cs, s0, s1, s2, s3, s4⟩ := natCtorsOK_ok hc
  split at hP
  case h_2 => cases hP
  rename_i rv hrv
  rw [Bool.and_eq_true] at hP
  obtain ⟨hr, hP⟩ := hP
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨ha, hi⟩, hp⟩, hm⟩, hn⟩ := hr
  split at hP
  case h_2 => cases hP
  rename_i iv cvs hblk
  split at hP
  case h_2 => cases hP
  rename_i mots m₀ m₁ hshape
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hP
  obtain ⟨⟨⟨t0, i0⟩, t1⟩, i1⟩ := hP
  have hshp : ∀ mi ∈ m₀ :: m₁ :: .nil, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, .nil) := by
    intro mi hmi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmi
    rcases hmi with rfl | rfl
    · exact trailingB_ok t0
    · exact trailingB_ok t1
  have two : ∀ {a b a' b' : Lean.Expr}, Runs P a a' → Runs P b b' → ∀ C (i : ℕ) m mv, (a :: b :: .nil)[i]? = some m →
      (a' :: b' :: .nil)[i]? = some mv → SrcEval (srcEnv P) C m mv := by
    intro a b a' b' h h' C i m mv e e'
    rcases i with _ | _ | i <;> simp at e e' <;> subst e e'
    · exact h C
    · exact h' C
  -- the two cases, for minors that evaluate to `vz` and `vs`
  have step0 : ∀ {z s : Lean.Expr}, Runs P z vz → Runs P s vs →
      Runs P (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) (.lit (.natVal 0))) (V 0) := by
    intro z s hz hs C
    exact SrcEval.recIota (ps := .nil) (ms := M :: .nil) (mins := z :: s :: .nil) (mvs := vz :: vs :: .nil) (fs := .nil) (rfs := .nil)
      (ihvs := .nil) (T := ``Nat) hrv ha rfl hblk hi hshape (SrcEval.binders_of_trailing hshp) hp.symm hm.symm hn.symm rfl (two hz hs C)
      (SrcEval.atom_of_trailing hshp) .lit ⟨``Nat.zero, .nil, cz, .nil, z0, z1, z2, z3.symm, z4.symm, rfl⟩ rfl rfl
      (by rw [i0]; rfl) rfl (fun _ _ _ h => nomatch h) (h0 C)
  have stepS : ∀ {k : ℕ}, Runs P (.app (.app (.app (.app (.const ``Nat.rec us) M) vz) vs) (.lit (.natVal k))) (V k) →
      ∀ {z s : Lean.Expr}, Runs P z vz → Runs P s vs →
        Runs P (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) (.lit (.natVal (k + 1)))) (V (k + 1)) := by
    intro k ih z s hz hs C
    refine SrcEval.recIota (ps := .nil) (ms := M :: .nil) (mins := z :: s :: .nil) (mvs := vz :: vs :: .nil)
      (fs := .lit (.natVal k) :: .nil) (rfs := .lit (.natVal k) :: .nil) (ihvs := V k :: .nil) (T := ``Nat) hrv ha rfl hblk hi hshape
      (SrcEval.binders_of_trailing hshp) hp.symm hm.symm hn.symm rfl (two hz hs C) (SrcEval.atom_of_trailing hshp) .lit
      ⟨``Nat.succ, .nil, cs, .nil, s0, s1, s2, s3.symm, s4.symm, rfl⟩ rfl rfl ?_ rfl ?_ (h1 k C)
    · rcases hh : m₁.ihs with _ | ⟨h, _ | ⟨h', hs⟩⟩ <;> simp [hh] at i1
      simp [i1]
    · intro i f w e e'
      rcases i with _ | i <;> simp at e e'
      subst e e'
      exact ih C
  have hv : ∀ k, Runs P (.app (.app (.app (.app (.const ``Nat.rec us) M) vz) vs) (.lit (.natVal k))) (V k) := fun k => by
    induction k with
    | zero => exact step0 hz' hs'
    | succ k ih => exact stepS ih hz' hs'
  cases k with
  | zero => exact step0 hz hs
  | succ k => exact stepS (hv k) hz hs

end KleeneReal
