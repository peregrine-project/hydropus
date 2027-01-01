import LcnfProof.PassBN.Prog2

/-!
# Unique names of the lifted globals

The name of a lifted global is `passB.lam` or `passB.fix` extended by a number, the value of the
counter `nextFun` (`freshFun`). `NamesOK E st st'`: from `st` to `st'` the counter grows, and the declarations and
origins added have distinct names, each a lifted name numbered in `[st.nextFun, st'.nextFun)` (or,
for declarations, a name of `E`). `Fresh x`: every run of `x` satisfies `NamesOK []`.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations}

/-- A lifted name numbered in `[a, b)`. -/
def LiftedIn (a b : Nat) (n : Name) : Prop :=
  ∃ k, a ≤ k ∧ k < b ∧ (n = .num `passB.lam k ∨ n = .num `passB.fix k)

theorem LiftedIn.mono {a b a' b' : Nat} {n : Name} (h : LiftedIn a b n) (ha : a' ≤ a)
    (hb : b ≤ b') : LiftedIn a' b' n := by
  obtain ⟨k, h1, h2, h3⟩ := h
  exact ⟨k, by omega, by omega, h3⟩

theorem LiftedIn.disjoint {a b c : Nat} {n : Name} (h1 : LiftedIn a b n) (h2 : LiftedIn b c n) :
    False := by
  obtain ⟨k, -, hk, e⟩ := h1
  obtain ⟨k', hk', -, e'⟩ := h2
  rcases e with rfl | rfl <;> rcases e' with e' | e' <;> simp at e' <;> omega

/-- The declarations and origins added from `st` to `st'` have distinct lifted names in the range
of the counter (declarations: or names of `E`). -/
def NamesOK (E : List Name) (st st' : St) : Prop :=
  st.nextFun ≤ st'.nextFun ∧ ∃ ds os, st'.decls.toList = st.decls.toList ++ ds ∧
    st'.origins = os ++ st.origins ∧ (ds.map (·.name)).Nodup ∧ (os.map (·.1)).Nodup ∧
    (∀ d ∈ ds, LiftedIn st.nextFun st'.nextFun d.name ∨ d.name ∈ E) ∧
    ∀ p ∈ os, LiftedIn st.nextFun st'.nextFun p.1

theorem NamesOK.of_eq {st st' : St} (h1 : st'.decls = st.decls) (h2 : st'.origins = st.origins)
    (h3 : st.nextFun ≤ st'.nextFun) : NamesOK [] st st' :=
  ⟨h3, [], [], by simp [h1], by simp [h2], by simp, by simp, by simp, by simp⟩

theorem NamesOK.trans {a b c : St} (h1 : NamesOK [] a b) (h2 : NamesOK [] b c) :
    NamesOK [] a c := by
  obtain ⟨n1, ds1, os1, e1, f1, d1, o1, hd1, ho1⟩ := h1
  obtain ⟨n2, ds2, os2, e2, f2, d2, o2, hd2, ho2⟩ := h2
  refine ⟨Nat.le_trans n1 n2, ds1 ++ ds2, os2 ++ os1, by rw [e2, e1, List.append_assoc],
    by rw [f2, f1, List.append_assoc], ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨d1, d2, ?_⟩
    intro x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    have := (hd1 u hu).resolve_right (by simp)
    have h' := (hd2 w hw).resolve_right (by simp)
    rw [← e] at h'
    exact this.disjoint h'
  · rw [List.map_append, List.nodup_append]
    refine ⟨o2, o1, ?_⟩
    intro x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    have := ho2 u hu
    have h' := ho1 w hw
    rw [← e] at h'
    exact h'.disjoint this
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact Or.inl (((hd1 d hd).resolve_right (by simp)).mono (Nat.le_refl _) n2)
    · exact Or.inl (((hd2 d hd).resolve_right (by simp)).mono n1 (Nat.le_refl _))
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (ho2 p hp).mono n1 (Nat.le_refl _)
    · exact (ho1 p hp).mono (Nat.le_refl _) n2

/-- `NamesOK.trans` with names outside the counter. -/
theorem NamesOK.trans_E {E1 E2 : List Name} {a b c : St} (h1 : NamesOK E1 a b) (h2 : NamesOK E2 b c)
    (hE1 : ∀ n ∈ E1, ∀ x, ¬ LiftedIn a.nextFun x n) (hE2 : ∀ n ∈ E2, ∀ x, ¬ LiftedIn a.nextFun x n)
    (hE : ∀ n ∈ E1, n ∉ E2) : NamesOK (E1 ++ E2) a c := by
  obtain ⟨n1, ds1, os1, e1, f1, d1, o1, hd1, ho1⟩ := h1
  obtain ⟨n2, ds2, os2, e2, f2, d2, o2, hd2, ho2⟩ := h2
  refine ⟨Nat.le_trans n1 n2, ds1 ++ ds2, os2 ++ os1, by rw [e2, e1, List.append_assoc],
    by rw [f2, f1, List.append_assoc], ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨d1, d2, ?_⟩
    intro x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    have hw2 := hd2 w hw
    rw [← e] at hw2
    rcases hd1 u hu with h | h <;> rcases hw2 with h' | h'
    · exact h.disjoint h'
    · exact hE2 _ h' _ (h.mono (Nat.le_refl _) (Nat.le_refl _))
    · exact hE1 _ h _ (h'.mono n1 (Nat.le_refl _))
    · exact hE _ h h'
  · rw [List.map_append, List.nodup_append]
    refine ⟨o2, o1, ?_⟩
    intro x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    have := ho2 u hu
    have h' := ho1 w hw
    rw [← e] at h'
    exact h'.disjoint this
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · rcases hd1 d hd with h | h
      · exact Or.inl (h.mono (Nat.le_refl _) n2)
      · exact Or.inr (List.mem_append_left _ h)
    · rcases hd2 d hd with h | h
      · exact Or.inl (h.mono n1 (Nat.le_refl _))
      · exact Or.inr (List.mem_append_right _ h)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (ho2 p hp).mono n1 (Nat.le_refl _)
    · exact (ho1 p hp).mono (Nat.le_refl _) n2

theorem NamesOK.mono_E {E E' : List Name} {a b : St} (h : NamesOK E a b) (hE : ∀ n ∈ E, n ∈ E') :
    NamesOK E' a b := by
  obtain ⟨n1, ds, os, e1, f1, d1, o1, hd, ho⟩ := h
  exact ⟨n1, ds, os, e1, f1, d1, o1, fun d h => (hd d h).imp_right (hE _), ho⟩

/-- A segment that records origins only, followed by one whose names outside the counter were
numbered in the first segment. -/
theorem NamesOK.trans_rec {E : List Name} {a b c : St} (h1 : NamesOK [] a b)
    (hdec : b.decls = a.decls) (h2 : NamesOK E b c)
    (hE : ∀ n ∈ E, LiftedIn a.nextFun b.nextFun n) : NamesOK [] a c := by
  obtain ⟨n1, ds1, os1, e1, f1, d1, o1, hd1, ho1⟩ := h1
  obtain ⟨n2, ds2, os2, e2, f2, d2, o2, hd2, ho2⟩ := h2
  refine ⟨Nat.le_trans n1 n2, ds2, os2 ++ os1, by rw [e2, hdec],
    by rw [f2, f1, List.append_assoc], d2, ?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨o2, o1, ?_⟩
    intro x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    have := ho2 u hu
    have h' := ho1 w hw
    rw [← e] at h'
    exact h'.disjoint this
  · intro d hd
    rcases hd2 d hd with h | h
    · exact Or.inl (h.mono n1 (Nat.le_refl _))
    · exact Or.inl ((hE _ h).mono (Nat.le_refl _) n2)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (ho2 p hp).mono n1 (Nat.le_refl _)
    · exact (ho1 p hp).mono (Nat.le_refl _) n2

/-- The emission of one declaration. -/
theorem NamesOK.emit (st : St) (d : Decl .impure) :
    NamesOK [d.name] st { st with decls := st.decls.push d } :=
  ⟨Nat.le_refl _, [d], [], by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem runM_freshFuns_eq {hint : Name} : ∀ {α : Type} (l : List α) {st st' : St} {fs : List Name},
    runM (l.mapM fun _ => freshFun hint) lenv st = .ok (fs, st') →
    fs = (List.range l.length).map (fun k => .num hint (st.nextFun + k)) ∧
      st' = { st with nextFun := st.nextFun + l.length }
  | _, [], st, st', fs, h => by
    simp only [List.mapM_nil, runM_pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | _, a :: l, st, st', fs, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, st1, h1, h2⟩ := runM_bind_ok.mp h
    cases h1
    obtain ⟨ys', st2, h3, h4⟩ := runM_bind_ok.mp h2
    simp only [runM_pure_ok] at h4
    obtain ⟨rfl, rfl⟩ := h4
    obtain ⟨h5, rfl⟩ := runM_freshFuns_eq l h3
    refine ⟨?_, by simp; omega⟩
    rw [h5, List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro k _; simp only [Function.comp_apply]; congr 1; omega

/-- A loop whose body records `g a` adds the origins `g a`, the last first. -/
theorem forIn_record {α : Type} {g : α → Name × Origin}
    {body : α → PUnit → M (ForInStep PUnit)}
    (hb : ∀ a u st st' r, runM (body a u) lenv st = .ok (r, st') → r = .yield () ∧
      st' = { st with origins := g a :: st.origins }) :
    ∀ (l : List α) {st st' : St} {u : PUnit}, runM (ForIn.forIn l PUnit.unit body) lenv st = .ok (u, st') →
      st' = { st with origins := (l.map g).reverse ++ st.origins }
  | [], st, st', u, h => by
    simp only [List.forIn_nil, runM_pure_ok] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | b :: l, st, st', u, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := hb b _ _ _ _ h1
    simp only at h2
    rw [forIn_record hb l h2]
    simp

/-- Every run of `x` adds only distinct lifted names in the range of the counter. -/
structure Fresh {α : Type} (lenv : GlobalDeclarations) (x : M α) : Prop where
  run : ∀ st a st', runM x lenv st = .ok (a, st') → NamesOK [] st st'

theorem Fresh.bind_run {α β : Type} {x : M α} {f : α → M β} (hx : Fresh lenv x)
    (hf : ∀ a st st', runM x lenv st = .ok (a, st') → Fresh lenv (f a)) :
    Fresh lenv (x >>= f) := by
  refine ⟨fun st b st'' h => ?_⟩
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  exact (hx.run _ _ _ h1).trans ((hf a _ _ h1).run _ _ _ h2)

theorem Fresh.bind {α β : Type} {x : M α} {f : α → M β} (hx : Fresh lenv x)
    (hf : ∀ a, Fresh lenv (f a)) : Fresh lenv (x >>= f) :=
  Fresh.bind_run hx fun a _ _ _ => hf a

theorem Fresh.of_keep {α : Type} {x : M α}
    (hk : ∀ st a st', runM x lenv st = .ok (a, st') →
      st'.decls = st.decls ∧ st'.origins = st.origins ∧ st'.nextFun = st.nextFun) :
    Fresh lenv x := ⟨fun st a st' h => by
  obtain ⟨h1, h2, h3⟩ := hk st a st' h
  exact NamesOK.of_eq h1 h2 (by omega)⟩

theorem Fresh.pure {α : Type} (a : α) : Fresh lenv (Pure.pure a : M α) :=
  Fresh.of_keep fun st b st' h => by obtain ⟨-, rfl⟩ := runM_pure_ok.mp h; simp

theorem Fresh.throw {α : Type} (e : PassBError) : Fresh lenv (MonadExcept.throw e : M α) :=
  Fresh.of_keep fun _ _ _ h => by cases h

theorem Fresh.throw' {α : Type} (e : PassBError) : Fresh lenv (MonadExceptOf.throw e : M α) :=
  Fresh.of_keep fun _ _ _ h => by cases h

theorem Fresh.read : Fresh lenv (MonadReader.read : M GlobalDeclarations) :=
  Fresh.of_keep fun _ _ _ h => by cases h; simp

theorem Fresh.freshVar : Fresh lenv freshVar :=
  Fresh.of_keep fun _ _ _ h => by cases h; simp

theorem Fresh.freshFun (hint : Name) : Fresh lenv (PassB.freshFun hint) := ⟨fun _ _ _ h => by
  cases h
  exact NamesOK.of_eq rfl rfl (Nat.le_succ _)⟩

theorem Fresh.bindV (v : LetValue .impure) : Fresh lenv (PassB.bindV v) :=
  Fresh.bind Fresh.freshVar fun _ => Fresh.pure _

theorem Fresh.mapM {α β : Type} {f : α → M β} (hf : ∀ a, Fresh lenv (f a)) :
    ∀ l : List α, Fresh lenv (l.mapM f)
  | [] => by simpa using Fresh.pure (lenv := lenv) []
  | a :: l => by
    simp only [List.mapM_cons]
    exact Fresh.bind (hf a) fun _ => Fresh.bind (Fresh.mapM hf l) fun _ => Fresh.pure _

theorem Fresh.forIn {α β : Type} {f : α → β → M (ForInStep β)} (hf : ∀ a b, Fresh lenv (f a b)) :
    ∀ (l : List α) (b : β), Fresh lenv (ForIn.forIn l b f)
  | [], b => by simpa using Fresh.pure (lenv := lenv) b
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine Fresh.bind (hf a b) fun r => ?_
    cases r with
    | done b' => exact Fresh.pure _
    | yield b' => exact Fresh.forIn hf l b'

/-- One step of a proof of `Fresh`. -/
macro "nfresh_step" : tactic => `(tactic| first
  | exact Fresh.pure _ | exact Fresh.freshVar | exact Fresh.freshFun _ | exact Fresh.read
  | exact Fresh.throw _ | exact Fresh.throw' _ | exact Fresh.bindV _
  | apply Fresh.bind | apply Fresh.mapM | apply Fresh.forIn | (intro) | split)

theorem Fresh.ctorArity (ind : InductiveId) (c : Nat) : Fresh lenv (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity; repeat nfresh_step

theorem Fresh.materialize (a : Atom) : Fresh lenv (PassB.materialize a) := by
  unfold PassB.materialize; repeat nfresh_step

theorem Fresh.mat (p : Ctx × Atom) : Fresh lenv (PassB.mat p) := by
  unfold PassB.mat; repeat (first | exact Fresh.materialize _ | nfresh_step)

theorem Fresh.boxV : Fresh lenv PassB.boxV := Fresh.bindV _

theorem Fresh.boxes : ∀ n, Fresh lenv (PassB.boxes n)
  | 0 => Fresh.pure _
  | n + 1 => by
    unfold PassB.boxes
    exact Fresh.bind Fresh.boxV fun _ => Fresh.bind (Fresh.boxes n) fun _ => Fresh.pure _

theorem Fresh.lookupAll (Γ : List FVarId) (is : List Nat) : Fresh lenv (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll; repeat nfresh_step

theorem Fresh.fixVals (fs : List Name) (qs : List FVarId) : Fresh lenv (PassB.fixVals fs qs) := by
  unfold PassB.fixVals; repeat nfresh_step

theorem Fresh.fixPrelude (n : Nat) (fvs : List Nat) (fs : List Name) :
    Fresh lenv (PassB.fixPrelude n fvs fs) := by
  unfold PassB.fixPrelude; repeat (first | exact Fresh.fixVals _ _ | nfresh_step)

/-- One step of a proof of `Fresh` inside the compiler. -/
macro "nfresh_step'" : tactic => `(tactic| first
  | exact Fresh.mat _ | exact Fresh.boxV | exact Fresh.boxes _ | exact Fresh.lookupAll _ _
  | exact Fresh.fixPrelude _ _ _ | exact Fresh.ctorArity _ _ | exact Fresh.materialize _
  | nfresh_step)

theorem Fresh.appGenK {cf ca : M (Ctx × Atom)} (hf : Fresh lenv cf) (ha : Fresh lenv ca) :
    Fresh lenv (N.appGenK cf ca) := by
  unfold N.appGenK; repeat (first | exact hf | exact ha | nfresh_step')

theorem Fresh.boolConv (s : FVarId) : Fresh lenv (N.boolConv s) := by
  unfold N.boolConv; repeat nfresh_step'

theorem Fresh.natCall (op : AsmNat.NatOp) (xs : List FVarId) : Fresh lenv (N.natCall op xs) := by
  unfold N.natCall; repeat (first | exact Fresh.boolConv _ | nfresh_step')

/-- One more argument of a spine. -/
theorem Fresh.argSnoc {cs : M (Ctx × List FVarId)} {ca : M (Ctx × Atom)} (hs : Fresh lenv cs)
    (ha : Fresh lenv ca) : Fresh lenv (N.argSnoc cs ca) := by
  unfold N.argSnoc
  repeat (first | exact hs | exact ha | nfresh_step')

theorem Fresh.appNat (f : LBTerm) {cs : M (Ctx × List FVarId)} {ca cf : M (Ctx × Atom)}
    (hs : Fresh lenv cs) (ha : Fresh lenv ca) (hf : Fresh lenv cf) :
    Fresh lenv (N.appNat f cs ca cf) := by
  unfold N.appNat
  repeat (first | exact Fresh.argSnoc hs ha | exact Fresh.natCall _ _ | exact Fresh.appGenK hf ha |
    nfresh_step')

end LcnfProof.PassB.N
