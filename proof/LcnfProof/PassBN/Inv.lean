import LcnfProof.PassBN.Good

/-!
#Every origin recorded by the compilation has its code

`compileTerm_good`/`compileAlts_good`/`compileFix_good`: the compilation of a term whose free
indices are below the length of its environment (`Scoped`) and whose constants are in `R` is
`Good`: every origin that it records has its code (`LamCode` for a `λ`, from `lambda_code`;
`FixCode` for each definition of a fixpoint block, from the run of `compileFix`). Mutual induction
on the term, like `compileTerm_mono`.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin} {R : List Kername}

/-- The free indices of `t` are below `n`. -/
def Scoped (n : Nat) (t : LBTerm) : Prop := ∀ i, occ i t = true → i < n

/-- The constants of `t` are in `R`. -/
def ConstsIn (R : List Kername) (t : LBTerm) : Prop := ∀ kn ∈ constsOf t, kn ∈ R

/-! ## Runs of the helpers -/

theorem runM_boxes_length : ∀ (n : Nat) {st st' : St} {cb : Ctx} {ys : List FVarId},
    runM (boxes n) lenv st = .ok ((cb, ys), st') → ys.length = n
  | 0, st, st', cb, ys, h => by
    simp only [boxes, runM_pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  | n + 1, st, st', cb, ys, h => by
    simp only [boxes] at h
    obtain ⟨⟨c, x⟩, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨⟨cs, xs⟩, st3, h5, h6⟩ := runM_bind_ok.mp h2
    simp only [runM_pure_ok, Prod.mk.injEq] at h6
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
    simp [runM_boxes_length n h5]

theorem runM_fixDeclM_name {n : Nat} {fvs : List Nat} {fs : List Name} {i : Nat}
    {d : @FixDef LBTerm} {s s' : St} {dcl : Decl .impure}
    (h : runM (fixDeclM n fvs fs i d) lenv s = .ok (dcl, s')) :
    dcl.name = fs.getD i .anonymous := by
  obtain ⟨na, b, ra⟩ := d
  cases b
  case lambda nb bb =>
    simp only [fixDeclM] at h
    obtain ⟨_, _, _, h2⟩ := runM_bind_ok.mp h
    obtain ⟨_, _, _, h4⟩ := runM_bind_ok.mp h2
    obtain ⟨_, _, _, h6⟩ := runM_bind_ok.mp h4
    simp only [runM_pure_ok] at h6
    obtain ⟨rfl, rfl⟩ := h6
    rfl
  all_goals
    simp only [fixDeclM] at h
    obtain ⟨_, _, _, h2⟩ := runM_bind_ok.mp h
    obtain ⟨_, _, _, h4⟩ := runM_bind_ok.mp h2
    obtain ⟨_, _, _, h6⟩ := runM_bind_ok.mp h4
    obtain ⟨_, _, _, h8⟩ := runM_bind_ok.mp h6
    simp only [runM_pure_ok] at h8
    obtain ⟨rfl, rfl⟩ := h8
    rfl

/-- `compileFix` runs `fixDeclM` for each definition and emits its declaration. -/
theorem compileFix_runs {n : Nat} {fvs : List Nat} {fs : List Name} :
    ∀ (defs : List (@FixDef LBTerm)) (i : Nat) {st st' : St} {u : Unit},
    runM (compileFix n fvs fs i defs) lenv st = .ok (u, st') →
    ∀ k (hk : k < defs.length), ∃ s s' dcl,
      runM (fixDeclM n fvs fs (i + k) defs[k]) lenv s = .ok (dcl, s') ∧ St.Le s' st' ∧
      dcl ∈ st'.decls.toList
  | [], i, st, st', u, h, k, hk => by simp at hk
  | d :: ds, i, st, st', u, h, k, hk => by
    obtain ⟨dcl, s1, h1, h2⟩ := runM_compileFix_cons h
    have le2 := (compileFix_mono _ _ _ _ _).le _ _ _ _ h2
    cases k with
    | zero =>
      refine ⟨st, s1, dcl, by simpa using h1, ?_, ?_⟩
      · exact (show St.Le s1 { s1 with decls := s1.decls.push dcl } from
          ⟨⟨[dcl], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _⟩).trans le2
      · exact le2.mem_decls (by simp)
    | succ k =>
      obtain ⟨s, s', dcl', h3, h4, h5⟩ := compileFix_runs ds (i + 1) h2 k (by simp at hk; omega)
      exact ⟨s, s', dcl', by rw [show i + (k + 1) = i + 1 + k by omega]; simpa using h3, h4, h5⟩

/-- A loop whose body records `g a` for each element `a` adds only those origins. -/
theorem forIn_origins_inv {α : Type} {g : α → Name × Origin}
    {body : α → PUnit → M (ForInStep PUnit)}
    (hb : ∀ a u st st' r, runM (body a u) lenv st = .ok (r, st') → r = .yield () ∧
      st'.origins = g a :: st.origins) :
    ∀ (l : List α) {st st' : St} {u : PUnit}, runM (ForIn.forIn l PUnit.unit body) lenv st = .ok (u, st') →
      ∀ p ∈ st'.origins, p ∈ st.origins ∨ ∃ a ∈ l, p = g a
  | [], st, st', u, h, p, hp => by
    simp only [List.forIn_nil, runM_pure_ok] at h
    obtain ⟨-, rfl⟩ := h
    exact Or.inl hp
  | b :: l, st, st', u, h, p, hp => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨rfl, hg⟩ := hb b _ _ _ _ h1
    simp only at h2
    rcases forIn_origins_inv hb l h2 p hp with h3 | ⟨a, ha, rfl⟩
    · rw [hg] at h3
      rcases List.mem_cons.mp h3 with rfl | h3
      · exact Or.inr ⟨b, List.mem_cons_self .., rfl⟩
      · exact Or.inl h3
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, rfl⟩

theorem liftEnv_length (n : Nat) (fvs : List Nat) (ps : List FVarId) :
    (liftEnv n fvs ps).length = n := by simp [liftEnv]

theorem occB_of_mem {k : Nat} {ns : List BinderName} {t : LBTerm} :
    ∀ {brs : List (List BinderName × LBTerm)}, (ns, t) ∈ brs → occ (k + ns.length) t = true →
      occB k brs = true
  | [], h, _ => by simp at h
  | (ns', t') :: bs, h, ho => by
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [occB, ho]
    · simp [occB, occB_of_mem h ho]

theorem constsOfB_of_mem {ns : List BinderName} {t : LBTerm} :
    ∀ {brs : List (List BinderName × LBTerm)}, (ns, t) ∈ brs →
      ∀ kn ∈ constsOf t, kn ∈ constsOfB brs
  | [], h, _, _ => by simp at h
  | (ns', t') :: bs, h, kn, hk => by
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [constsOfB, hk]
    · simp [constsOfB, constsOfB_of_mem h kn hk]

theorem occD_of_mem {k : Nat} {d : @FixDef LBTerm} :
    ∀ {defs : List (@FixDef LBTerm)}, d ∈ defs → occ k d.body = true → occD k defs = true
  | [], h, _ => by simp at h
  | d' :: ds, h, ho => by
    rcases List.mem_cons.mp h with h | h
    · subst h; simp [occD, ho]
    · simp [occD, occD_of_mem h ho]

theorem constsOfD_of_mem {d : @FixDef LBTerm} :
    ∀ {defs : List (@FixDef LBTerm)}, d ∈ defs → ∀ kn ∈ constsOf d.body, kn ∈ constsOfD defs
  | [], h, _, _ => by simp at h
  | d' :: ds, h, kn, hk => by
    rcases List.mem_cons.mp h with h | h
    · subst h; simp [constsOfD, hk]
    · simp [constsOfD, constsOfD_of_mem h kn hk]

/-- One step of a proof of `Good` inside the compiler. -/
macro "ngood_step'" : tactic => `(tactic| first
  | exact Good.mat _ | exact Good.boxV | exact Good.boxes _ | exact Good.lookupAll _ _
  | exact Good.fixPrelude _ _ _ | exact Good.ctorArity _ _ | exact Good.materialize _
  | ngood_step)

theorem Good.appGenK {cf ca : M (Ctx × Atom)} (hf : Good lenv P O R cf) (ha : Good lenv P O R ca) :
    Good lenv P O R (N.appGenK cf ca) := by
  unfold N.appGenK; repeat (first | exact hf | exact ha | ngood_step')

theorem Good.boolConv (s : FVarId) : Good lenv P O R (N.boolConv s) := by
  unfold N.boolConv; repeat ngood_step'

theorem Good.natCall (op : AsmNat.NatOp) (xs : List FVarId) : Good lenv P O R (N.natCall op xs) := by
  unfold N.natCall; repeat (first | exact Good.boolConv _ | ngood_step')

/-- One more argument of a spine. -/
theorem Good.argSnoc {cs : M (Ctx × List FVarId)} {ca : M (Ctx × Atom)} (hs : Good lenv P O R cs)
    (ha : Good lenv P O R ca) : Good lenv P O R (N.argSnoc cs ca) := by
  unfold N.argSnoc
  repeat (first | exact hs | exact ha | ngood_step')

theorem Good.appNat (f : LBTerm) {cs : M (Ctx × List FVarId)} {ca cf : M (Ctx × Atom)}
    (hs : Good lenv P O R cs) (ha : Good lenv P O R ca) (hf : Good lenv P O R cf) :
    Good lenv P O R (N.appNat f cs ca cf) := by
  unfold N.appNat
  repeat (first | exact Good.argSnoc hs ha | exact Good.natCall _ _ | exact Good.appGenK hf ha |
    ngood_step')

end LcnfProof.PassB.N
