import LcnfProof.PassBN.Kername

/-!
#Unique names of the globals of a compiled program

`NInv K st`: the declarations of `st` have distinct names, its origins have distinct names, every
origin is a lifted global numbered below the counter, and every declaration is a lifted global
numbered below the counter or has a name satisfying `K`. Along `compileProgramM`, `K` grows: the
globals of the constants, `mainName`, `boxName`, the wrappers.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations}

/-- The names of the state: distinct, lifted below the counter or satisfying `K`. -/
def NInv (K : Name → Prop) (st : St) : Prop :=
  (st.decls.toList.map (·.name)).Nodup ∧ (st.origins.map (·.1)).Nodup ∧
    (∀ p ∈ st.origins, LiftedIn 0 st.nextFun p.1) ∧
    ∀ d ∈ st.decls.toList, LiftedIn 0 st.nextFun d.name ∨ K d.name

theorem NInv.empty (K : Name → Prop) : NInv K ({} : St) := by
  simp [NInv]

theorem NInv.mono_K {K K' : Name → Prop} {st : St} (h : NInv K st) (hK : ∀ n, K n → K' n) :
    NInv K' st :=
  ⟨h.1, h.2.1, h.2.2.1, fun d hd => (h.2.2.2 d hd).imp_right (hK _)⟩

/-- A segment with distinct lifted names in the range of the counter. -/
theorem NInv.step {K : Name → Prop} {st st' : St} (h : NInv K st) (hN : NamesOK [] st st')
    (hK : ∀ n, K n → ∀ a b, ¬ LiftedIn a b n) : NInv K st' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨n1, ds, os, e1, f1, d1, o1, hd, ho⟩ := hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, List.map_append, List.nodup_append]
    refine ⟨h1, d1, ?_⟩
    intro x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    have hw' := (hd w hw).resolve_right (by simp)
    rw [← e] at hw'
    rcases h4 u hu with h | h
    · exact h.disjoint hw'
    · exact hK _ h _ _ hw'
  · rw [f1, List.map_append, List.nodup_append]
    refine ⟨o1, h2, ?_⟩
    intro x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    have := ho u hu
    rw [e] at this
    exact (h3 w hw).disjoint this
  · intro p hp
    rw [f1] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (ho p hp).mono (Nat.zero_le _) (Nat.le_refl _)
    · exact (h3 p hp).mono (Nat.le_refl _) n1
  · intro d hdm
    rw [e1] at hdm
    rcases List.mem_append.mp hdm with hdm | hdm
    · exact (h4 d hdm).imp_left fun h => h.mono (Nat.le_refl _) n1
    · exact Or.inl (((hd d hdm).resolve_right (by simp)).mono (Nat.zero_le _) (Nat.le_refl _))

/-- The emission of a declaration whose name is new. -/
theorem NInv.emit {K : Name → Prop} {st : St} (h : NInv K st) (d : Decl .impure)
    (hK : ¬ K d.name) (hl : ∀ a b, ¬ LiftedIn a b d.name) :
    NInv (fun n => K n ∨ n = d.name) { st with decls := st.decls.push d } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, h2, h3, ?_⟩
  · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨h1, by simp, ?_⟩
    intro x hx y hy e
    simp only [List.mem_singleton] at hy
    subst hy e
    simp only [List.mem_map] at hx
    obtain ⟨u, hu, eu⟩ := hx
    rcases h4 u hu with h | h
    · exact hl _ _ (eu ▸ h)
    · exact hK (eu ▸ h)
  · intro d' hd'
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
    rcases hd' with hd' | rfl
    · exact (h4 d' hd').imp_right Or.inl
    · exact Or.inr (Or.inr rfl)

theorem NInv.keep {K : Name → Prop} {st st' : St} (h : NInv K st) (h1 : st'.decls = st.decls)
    (h2 : st'.origins = st.origins) (h3 : st.nextFun ≤ st'.nextFun) : NInv K st' := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨by rw [h1]; exact a, by rw [h2]; exact b, fun p hp => ?_, fun x hx => ?_⟩
  · rw [h2] at hp; exact (c p hp).mono (Nat.le_refl _) h3
  · rw [h1] at hx; exact (d x hx).imp_left fun h => h.mono (Nat.le_refl _) h3

theorem not_lifted_of_const {n : Name} (h : IsConstN n) : ∀ a b, ¬ LiftedIn a b n :=
  fun _ _ hl => hl.not_const h

theorem not_lifted_of_wrap {n : Name} (h : IsWrapN n) : ∀ a b, ¬ LiftedIn a b n :=
  fun _ _ hl => hl.not_wrap h

/-! ## Loops -/

/-- An invariant of a loop. -/
theorem forIn_inv {α β : Type} {body : α → β → M (ForInStep β)} (I : β → St → Prop) :
    ∀ (l : List α) (b0 : β) {st st' : St} {b1 : β},
    (∀ a ∈ l, ∀ b st r st', I b st → runM (body a b) lenv st = .ok (r, st') →
      ∃ b', r = .yield b' ∧ I b' st') →
    I b0 st → runM (ForIn.forIn l b0 body) lenv st = .ok (b1, st') → I b1 st'
  | [], b0, st, st', b1, _, hI, h => by
    simp only [List.forIn_nil, runM_pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hI
  | a :: l, b0, st, st', b1, hb, hI, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨b', rfl, hI'⟩ := hb a (List.mem_cons_self ..) _ _ _ _ hI h1
    exact forIn_inv I l b' (fun a ha => hb a (List.mem_cons_of_mem _ ha)) hI' h2

/-- A loop over a list of names that only grows its state, and puts `S a` in it at the
element `a`, ends with all of them. -/
theorem forIn_cover {α : Type} {body : α → List Name → M (ForInStep (List Name))}
    (S : α → Name → Prop) :
    ∀ (l : List α) (b0 : List Name) {st st' : St} {b1 : List Name},
    (∀ a ∈ l, ∀ b st r st', runM (body a b) lenv st = .ok (r, st') →
      ∃ b', r = .yield b' ∧ (∀ n ∈ b, n ∈ b') ∧ ∀ n, S a n → n ∈ b') →
    runM (ForIn.forIn l b0 body) lenv st = .ok (b1, st') →
    (∀ n ∈ b0, n ∈ b1) ∧ ∀ a ∈ l, ∀ n, S a n → n ∈ b1
  | [], b0, st, st', b1, _, h => by
    simp only [List.forIn_nil, runM_pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun n h => h, by simp⟩
  | a :: l, b0, st, st', b1, hb, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨b', rfl, hsub, hS⟩ := hb a (List.mem_cons_self ..) _ _ _ _ h1
    obtain ⟨h3, h4⟩ := forIn_cover S l b' (fun a ha => hb a (List.mem_cons_of_mem _ ha)) h2
    refine ⟨fun n hn => h3 n (hsub n hn), fun a' ha' n hn => ?_⟩
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact h3 n (hS n hn)
    · exact h4 a' ha' n hn

/-! ## `reachable` has no repetition -/

theorem foldl_dedup_nodup (l : List Kername) :
    ∀ acc : List Kername, acc.Nodup →
      (l.foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) acc).Nodup := by
  induction l with
  | nil => intro acc h; exact h
  | cons r l ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    split
    · exact h
    · rename_i hc
      rw [List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro x hx y hy e
      simp only [List.mem_singleton] at hy
      subst hy e
      exact hc (List.contains_iff_mem.mpr hx)

theorem foldl_step_nodup (g : Kername → List Kername) :
    ∀ (l acc : List Kername), acc.Nodup →
      (l.foldl (fun acc kn => (g kn).foldl
        (fun acc r => if acc.contains r then acc else acc ++ [r]) acc) acc).Nodup := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons kn l ih =>
    intro acc h
    simp only [List.foldl_cons]
    exact ih _ (foldl_dedup_nodup _ _ h)

theorem reachStep_nodup (lenv : GlobalDeclarations) {kns : List Kername} (h : kns.Nodup) :
    (reachStep lenv kns).Nodup := by
  unfold reachStep
  exact foldl_step_nodup _ kns kns h

theorem reachable_nodup (lenv : GlobalDeclarations) (t : LBTerm) : (reachable lenv t).Nodup := by
  unfold reachable
  generalize (List.range (lenv.length + 1)) = rs
  have h0 := foldl_dedup_nodup (constsOf t) [] List.nodup_nil
  generalize (constsOf t).foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) [] = l0 at h0 ⊢
  induction rs generalizing l0 with
  | nil => exact h0
  | cons r rs ih =>
    simp only [List.foldl_cons]
    exact ih _ (reachStep_nodup lenv h0)

end LcnfProof.PassB.N
