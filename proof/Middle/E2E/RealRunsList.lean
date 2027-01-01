import Middle.E2E.RealRunsRec
import Middle.E2E.RealRunsData

/-!
# Runs of the source for recursion on a list

Rules to prove `RunsToD P c (.list a) b f` by induction on the list, for a definition `c` by `List.rec`.

* `Runs.nilE`, `Runs.consE`: the constructors. `listE_runs`: a list of values evaluates to itself.
* `listRecB`: the check that the program declares `List` and its recursor.
* `Runs.listRec`: **the induction.** If the value of the case of `nil` is `V []`, and the value of the case of `cons` takes `y`, `l` and `V l` to
  `V (y :: l)`, then the recursor takes `l` to `V l`.
-/

set_option autoImplicit false

namespace KleeneReal
open Lean Erasure EraseProof

variable {P : List ConstantInfo}

/-! ## Closed terms -/

theorem DTy.tyE_lift : ∀ {X : Type} (a : DTy X), a.plainB = true → ∀ (s d : ℕ), a.tyE.liftLooseBVars' s d = a.tyE
  | _, .nat, _, _, _ => rfl
  | _, .bool, _, _, _ => rfl
  | _, .list a, h, s, d => congrArg (Lean.Expr.app _) (a.tyE_lift h s d)
  | _, .prod a b, h, s, d => by
    simp only [DTy.plainB, Bool.and_eq_true] at h
    exact congr (congrArg Lean.Expr.app (congrArg (Lean.Expr.app _) (a.tyE_lift h.1 s d))) (b.tyE_lift h.2 s d)

theorem DTy.IsVal.lift' : ∀ {X : Type} {a : DTy X}, a.plainB = true → ∀ {v : Lean.Expr} {x : X}, a.IsVal v x → ∀ s d : ℕ,
    v.liftLooseBVars' s d = v
  | _, .nat, _, _, _, h, s, d => IsNum.lift h s d
  | _, .bool, _, _, x, h, _, _ => by cases h; cases x <;> rfl
  | _, .list a, hp, _, _, h, s, d => by
    have hp : a.plainB = true := hp
    change ListVal _ _ _ _ at h
    induction h with
    | nil => exact congrArg (Lean.Expr.app _) (a.tyE_lift hp s d)
    | @cons x v _ _ h1 _ ih =>
      show consE (a.tyE.liftLooseBVars' s d) (x.liftLooseBVars' s d) (v.liftLooseBVars' s d) = _
      rw [a.tyE_lift hp, DTy.IsVal.lift' hp h1, ih]
  | _, .prod a b, hp, v, z, h, s, d => by
    obtain ⟨x, y, h, h1, h2⟩ : ∃ x y, v = pairE a.tyE b.tyE x y ∧ a.IsVal x z.1 ∧ b.IsVal y z.2 := h
    simp only [DTy.plainB, Bool.and_eq_true] at hp
    subst h
    show pairE (a.tyE.liftLooseBVars' s d) (b.tyE.liftLooseBVars' s d) (x.liftLooseBVars' s d) (y.liftLooseBVars' s d) = _
    rw [a.tyE_lift hp.1, b.tyE_lift hp.2, DTy.IsVal.lift' hp.1 h1, DTy.IsVal.lift' hp.2 h2]

/-- A value of a type without subtypes has no loose variable. -/
theorem DTy.IsVal.lift {X : Type} {a : DTy X} {v : Lean.Expr} {x : X} (h : a.IsVal v x) (hp : a.plainB = true := by rfl) (s d : ℕ) :
    v.liftLooseBVars' s d = v := h.lift' hp s d

/-- The application of an abstraction to three arguments. -/
theorem Runs.beta₃ {n n' n'' : Name} {A A' A'' b a a₁ c c₁ e e₁ v : Lean.Expr} {bi bi' bi'' : BinderInfo} (ha : Runs P a a₁) (hc : Runs P c c₁)
    (he : Runs P e e₁) {b' b'' A₁ A₂ : Lean.Expr}
    (hb' : (Lean.Expr.lam n' A' (.lam n'' A'' b bi'') bi').instantiate1' a₁ = .lam n' A₁ (.lam n'' A₂ b' bi'') bi')
    (hb'' : (Lean.Expr.lam n'' A₂ b' bi'').instantiate1' c₁ = .lam n'' (A₂.instantiate1' c₁) b'' bi'') (hb : Runs P (b''.instantiate1' e₁) v) :
    Runs P (.app (.app (.app (.lam n A (.lam n' A' (.lam n'' A'' b bi'') bi') bi) a) c) e) v :=
  fun C => .beta (by rintro ⟨c, us, ar, h, -⟩; cases h)
    (.beta (by rintro ⟨c, us, ar, h, -⟩; cases h)
      (.beta (by rintro ⟨c, us, ar, h, -⟩; cases h) (.atom trivial) (ha C) (by rw [hb']; exact .atom trivial))
      (hc C) (by rw [hb'']; exact .atom trivial)) (he C) (hb C)

theorem IsNum.inst {v : Lean.Expr} {m : ℕ} (h : IsNum v m) (a : Lean.Expr) (d : ℕ) : v.instantiate1' a d = v := by
  induction h with
  | lit k => rfl
  | zero => rfl
  | succ _ ih => exact congrArg (Lean.Expr.app _) ih

/-- The application of a term to an argument, if the term evaluates to an abstraction and its head `c` is no constructor or recursor. -/
theorem Runs.app {f a a' v A b : Lean.Expr} {n c : Name} {us : List Level} {bi : BinderInfo} (hc : f.getAppFn = .const c us)
    (hs : specialArity (srcEnv P) c = none) (hf : Runs P f (.lam n A b bi)) (ha : Runs P a a') (hb : Runs P (b.instantiate1' a') v) :
    Runs P (.app f a) v :=
  fun C => .beta (by rintro ⟨c', us', ar, h, h', -⟩; rw [show (Lean.Expr.app f a).getAppFn = f.getAppFn from rfl, hc] at h; cases h; rw [hs] at h'; cases h')
    (hf C) (ha C) (hb C)

/-- The same for a recursor with more arguments than its arity `ar`. -/
theorem Runs.appOver {f a a' v A b : Lean.Expr} {n c : Name} {us : List Level} {bi : BinderInfo} {ar : ℕ} (hc : f.getAppFn = .const c us)
    (hs : specialArity (srcEnv P) c = some ar) (hn : ar < (Lean.Expr.app f a).getAppNumArgs) (hf : Runs P f (.lam n A b bi)) (ha : Runs P a a')
    (hb : Runs P (b.instantiate1' a') v) : Runs P (.app f a) v :=
  fun C => .beta (by
      rintro ⟨c', us', ar', h, h', h''⟩
      rw [show (Lean.Expr.app f a).getAppFn = f.getAppFn from rfl, hc] at h
      cases h
      rw [hs] at h'
      cases h'
      exact absurd h'' (Nat.not_le.2 hn)) (hf C) (ha C) (hb C)

/-! ## The constructors -/

/-- The constructors of `List` and their numbers of parameters and fields. -/
def listCtorsOK (P : List ConstantInfo) : Bool := match findDecl P ``List.nil, findDecl P ``List.cons with
  | some (.ctorInfo z), some (.ctorInfo s) =>
    z.induct == ``List && z.cidx == 0 && z.numParams == 1 && z.numFields == 0 && (s.induct == ``List && s.cidx == 1 && s.numParams == 1 && s.numFields == 2)
  | _, _ => false

theorem listCtorsOK_ok (h : listCtorsOK P = true) :
    (∃ z, findDecl P ``List.nil = some (.ctorInfo z) ∧ z.induct = ``List ∧ z.cidx = 0 ∧ z.numParams = 1 ∧ z.numFields = 0) ∧
      ∃ s, findDecl P ``List.cons = some (.ctorInfo s) ∧ s.induct = ``List ∧ s.cidx = 1 ∧ s.numParams = 1 ∧ s.numFields = 2 := by
  unfold listCtorsOK at h
  split at h
  · rename_i z s hz hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, ⟨⟨a', b'⟩, c'⟩, d'⟩ := h
    exact ⟨⟨z, hz, a, b, c, d⟩, s, hs, a', b', c', d'⟩
  · cases h

theorem Runs.nilE (hP : listCtorsOK P = true) {T T' : Lean.Expr} (hT : Runs P T T') : Runs P (nilE T) (nilE T') := fun C => by
  obtain ⟨⟨z, hz, -, -, h1, h2⟩, -⟩ := listCtorsOK_ok hP
  refine SrcEval.ctor (c := ``List.nil) (us := .zero :: .nil) (as := T :: .nil) (vs := T' :: .nil) hz (by rw [h1, h2]; rfl) rfl (fun i a' v' h3 h4 => ?_)
  rcases i with _ | i <;> simp at h3 h4
  subst h3 h4
  exact hT C

theorem Runs.consE (hP : listCtorsOK P = true) {T T' x x' l l' : Lean.Expr} (hT : Runs P T T') (hx : Runs P x x') (hl : Runs P l l') :
    Runs P (consE T x l) (consE T' x' l') := fun C => by
  obtain ⟨-, s, hs, -, -, h1, h2⟩ := listCtorsOK_ok hP
  refine SrcEval.ctor (c := ``List.cons) (us := .zero :: .nil) (as := T :: x :: l :: .nil) (vs := T' :: x' :: l' :: .nil) hs (by rw [h1, h2]; rfl) rfl
    (fun i a' v' h3 h4 => ?_)
  rcases i with _ | _ | _ | i <;> simp at h3 h4 <;> subst h3 h4
  · exact hT C
  · exact hx C
  · exact hl C

/-- A list of values evaluates to itself. -/
theorem listE_runs (hP : listCtorsOK P = true) {Y : Type} {T : Lean.Expr} {e : Y → Lean.Expr} (hT : Runs P T T) (he : ∀ y, Runs P (e y) (e y)) :
    ∀ l, Runs P (listE T e l) (listE T e l)
  | .nil => .nilE hP hT
  | .cons y l => .consE hP hT (he y) (listE_runs hP hT he l)

/-- The program declares `List`, its constructors and its recursor in the standard form. -/
def listRecB (P : List ConstantInfo) : Bool := listCtorsOK P && match findDecl P ``List.rec with
  | some (.recInfo rv) => rv.all == (``List :: .nil) && rv.numIndices == 0 && rv.numParams == 1 && rv.numMotives == 1 && rv.numMinors == 2 &&
    match (srcEnv P).recBlock? rv with
    | some ([_], cvs) => match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
      | some (_, [m₀, m₁]) => trailingB m₀ 0 0 && m₀.ihs.isEmpty && trailingB m₁ 2 1 && ((m₁.ihs.map (·.field)) == (1 :: .nil))
      | _ => false
    | _ => false
  | _ => false

/-- **Recursion on a list.** `vz` and `vs` are the values of the two cases. -/
theorem Runs.listRec (hP : listRecB P = true) (us : List Level) {T : Lean.Expr} (hT : Runs P T T) (M : Lean.Expr) {Y : Type} {e : Y → Lean.Expr}
    (he : ∀ y, Runs P (e y) (e y)) {z s vz vs : Lean.Expr} (hz : Runs P z vz) (hs : Runs P s vs)
    (hz' : Runs P vz vz) (hs' : Runs P vs vs) (V : List Y → Lean.Expr) (h0 : Runs P vz (V .nil))
    (h1 : ∀ y l, Runs P (.app (.app (.app vs (e y)) (listE T e l)) (V l)) (V (y :: l))) (l : List Y) :
    Runs P (.app (.app (.app (.app (.app (.const ``List.rec us) T) M) z) s) (listE T e l)) (V l) := by
  unfold listRecB at hP
  rw [Bool.and_eq_true] at hP
  obtain ⟨hc, hP⟩ := hP
  have hself := listE_runs hc hT he
  obtain ⟨⟨cz, z0, z1, z2, z3, z4⟩, cs, s0, s1, s2, s3, s4⟩ := listCtorsOK_ok hc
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
  have step0 : ∀ {z s : Lean.Expr}, Runs P z vz → Runs P s vs →
      Runs P (.app (.app (.app (.app (.app (.const ``List.rec us) T) M) z) s) (listE T e .nil)) (V .nil) := by
    intro z s hz hs C
    exact SrcEval.recIota (ps := T :: .nil) (ms := M :: .nil) (mins := z :: s :: .nil) (mvs := vz :: vs :: .nil) (fs := .nil) (rfs := .nil)
      (ihvs := .nil) (T := ``List) hrv ha rfl hblk hi hshape (SrcEval.binders_of_trailing hshp) hp.symm hm.symm hn.symm rfl (two hz hs C)
      (SrcEval.atom_of_trailing hshp) (hself .nil C) ⟨``List.nil, .zero :: .nil, cz, T :: .nil, z0, z1, z2, z3.symm, z4.symm, rfl⟩ rfl rfl
      (by rw [i0]; rfl) rfl (fun _ _ _ h => nomatch h) (h0 C)
  have stepS : ∀ {y : Y} {l : List Y}, Runs P (.app (.app (.app (.app (.app (.const ``List.rec us) T) M) vz) vs) (listE T e l)) (V l) →
      ∀ {z s : Lean.Expr}, Runs P z vz → Runs P s vs →
        Runs P (.app (.app (.app (.app (.app (.const ``List.rec us) T) M) z) s) (listE T e (y :: l))) (V (y :: l)) := by
    intro y l ih z s hz hs C
    refine SrcEval.recIota (ps := T :: .nil) (ms := M :: .nil) (mins := z :: s :: .nil) (mvs := vz :: vs :: .nil)
      (fs := e y :: listE T e l :: .nil) (rfs := listE T e l :: .nil) (ihvs := V l :: .nil) (T := ``List) hrv ha rfl hblk hi hshape
      (SrcEval.binders_of_trailing hshp) hp.symm hm.symm hn.symm rfl (two hz hs C) (SrcEval.atom_of_trailing hshp) (hself (y :: l) C)
      ⟨``List.cons, .zero :: .nil, cs, T :: .nil, s0, s1, s2, s3.symm, s4.symm, rfl⟩ rfl rfl ?_ rfl ?_ (h1 y l C)
    · rcases hh : m₁.ihs with _ | ⟨h, _ | ⟨h', hs⟩⟩ <;> simp [hh] at i1
      simp [i1]
    · intro i f w e e'
      rcases i with _ | i <;> simp at e e'
      subst e e'
      exact ih C
  have hv : ∀ l, Runs P (.app (.app (.app (.app (.app (.const ``List.rec us) T) M) vz) vs) (listE T e l)) (V l) := fun l => by
    induction l with
    | nil => exact step0 hz' hs'
    | cons y l ih => exact stepS ih hz' hs'
  cases l with
  | nil => exact step0 hz hs
  | cons y l => exact stepS (hv l) hz hs

end KleeneReal
