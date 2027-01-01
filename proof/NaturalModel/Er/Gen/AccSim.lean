import NaturalModel.Er.Gen.WalkRel

/-!
# The walk in larger declarations, and names of binders

`walk_sim`: if the walk accepts a term under the declarations `L`, then it accepts every term that differs from it only in names of
binders, under every `L'` that declares what `L` declares (`LSim`). This holds below recursive definitions too. So the check of a
recursive definition (`checkRecAt_sim`) can be done on the bodies of the model, before a run of the eraser.

These are the theorems of `WalkRel.lean` for the relation `AnEq`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open NaturalModel.Struct3.Anon (an anL anB anD anL_eq an_mkApps)

/-! ## Terms that differ in names of binders -/

/-- The terms are equal up to names of binders. -/
def AnEq (t t' : LBTerm) : Prop := an t' = an t

section inv

variable {t : LBTerm}

theorem AnEq.box (h : AnEq .box t) : t = .box := by cases t <;> first | rfl | cases h
theorem AnEq.bvar {i : Nat} (h : AnEq (.bvar i) t) : t = .bvar i := by cases t <;> first | exact h | cases h
theorem AnEq.const {kn : Kername} (h : AnEq (.const kn) t) : t = .const kn := by cases t <;> first | exact h | cases h
theorem AnEq.lambda {x : BinderName} {b : LBTerm} (h : AnEq (.lambda x b) t) : ∃ x' b', t = .lambda x' b' ∧ AnEq b b' := by
  cases t with
  | lambda x' b' => unfold AnEq at h; simp only [an, LBTerm.lambda.injEq, true_and] at h; exact ⟨x', b', rfl, h⟩
  | _ => cases h
theorem AnEq.letIn {x : BinderName} {a b : LBTerm} (h : AnEq (.letIn x a b) t) :
    ∃ x' a' b', t = .letIn x' a' b' ∧ AnEq a a' ∧ AnEq b b' := by
  cases t with
  | letIn x' a' b' => unfold AnEq at h; simp only [an, LBTerm.letIn.injEq, true_and] at h; exact ⟨x', a', b', rfl, h⟩
  | _ => cases h
theorem AnEq.app {a b : LBTerm} (h : AnEq (.app a b) t) : ∃ a' b', t = .app a' b' ∧ AnEq a a' ∧ AnEq b b' := by
  cases t with
  | app a' b' => unfold AnEq at h; simp only [an, LBTerm.app.injEq] at h; exact ⟨a', b', rfl, h⟩
  | _ => cases h
theorem AnEq.proj {p : ProjectionInfo} {a : LBTerm} (h : AnEq (.proj p a) t) : ∃ a', t = .proj p a' ∧ AnEq a a' := by
  cases t with
  | proj p' a' =>
    unfold AnEq at h
    simp only [an, LBTerm.proj.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨a', rfl, h⟩
  | _ => cases h
theorem AnEq.construct {i : InductiveId} {c : Nat} (h : AnEq (.construct i c .nil) t) : t = .construct i c .nil := by
  cases t with
  | construct i' c' as' =>
    unfold AnEq at h
    simp only [an, LBTerm.construct.injEq, anL_eq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    cases as' with
    | nil => rfl
    | cons => cases h
  | _ => cases h

theorem brs_an : ∀ {bs bs' : List (List BinderName × LBTerm)}, anB bs' = anB bs → List.Forall₂ (BrR AnEq) bs bs'
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [anB, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact .cons ⟨by simpa using congrArg List.length h1, h2⟩ (brs_an h3)

theorem defs_an : ∀ {ds ds' : List (@FixDef LBTerm)}, anD ds' = anD ds → List.Forall₂ (DefR AnEq) ds ds'
  | [], [], _ => .nil
  | [], ⟨_, _, _⟩ :: _, h => by cases h
  | ⟨_, _, _⟩ :: _, [], h => by cases h
  | ⟨_, _, _⟩ :: _, ⟨_, _, _⟩ :: _, h => by
    simp only [anD, List.cons.injEq, FixDef.mk.injEq, true_and] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact .cons ⟨h2, h1⟩ (defs_an h3)

theorem AnEq.case {p : InductiveId × Nat} {m : LBTerm} {bs : List (List BinderName × LBTerm)} (h : AnEq (.case p m bs) t) :
    ∃ m' bs', t = .case p m' bs' ∧ AnEq m m' ∧ List.Forall₂ (BrR AnEq) bs bs' := by
  cases t with
  | case p' m' bs' =>
    unfold AnEq at h
    simp only [an, LBTerm.case.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    exact ⟨m', bs', rfl, h1, brs_an h2⟩
  | _ => cases h
theorem AnEq.fix {ds : List (@FixDef LBTerm)} {i : Nat} (h : AnEq (.fix ds i) t) :
    ∃ ds', t = .fix ds' i ∧ List.Forall₂ (DefR AnEq) ds ds' := by
  cases t with
  | fix ds' i' =>
    unfold AnEq at h
    simp only [an, LBTerm.fix.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨ds', rfl, defs_an h1⟩
  | _ => cases h

end inv

theorem AnEq.symm {t t' : LBTerm} (h : AnEq t t') : AnEq t' t := Eq.symm h
theorem AnEq.refl (t : LBTerm) : AnEq t t := rfl

theorem list_an : ∀ {ts ts' : List LBTerm}, ts'.map an = ts.map an ↔ List.Forall₂ AnEq ts ts'
  | [], [] => ⟨fun _ => .nil, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | t :: ts, t' :: ts' => by
    rw [List.map_cons, List.map_cons, List.cons.injEq, List.forall₂_cons, list_an (ts := ts) (ts' := ts')]
    exact Iff.rfl

theorem lbSpine_an : ∀ (t : LBTerm) (as : List LBTerm), lbSpine (an t) (as.map an) = (an (lbSpine t as).1, (lbSpine t as).2.map an)
  | .app f a, as => by
    rw [an, lbSpine, lbSpine]
    exact lbSpine_an f (a :: as)
  | .box, _ | .bvar _, _ | .fvar _, _ | .lambda .., _ | .letIn .., _ | .const _, _ | .construct .., _ | .case .., _ | .proj .., _
  | .fix .., _ | .prim _, _ => by simp only [an, lbSpine]

theorem AnEq.spine {t t' : LBTerm} (h : AnEq t t') : AnEq (lbSpine t .nil).1 (lbSpine t' .nil).1 ∧
    List.Forall₂ AnEq (lbSpine t .nil).2 (lbSpine t' .nil).2 := by
  have h1 := lbSpine_an t .nil
  have h2 := lbSpine_an t' .nil
  rw [show an t' = an t from h, List.map_nil] at h2
  rw [List.map_nil, h2, Prod.mk.injEq] at h1
  exact ⟨h1.1, list_an.1 h1.2⟩

theorem isNum_an {nat : InductiveId} : ∀ {n : Nat} {t t' : LBTerm}, AnEq t t' → isNum nat n t = true → isNum nat n t' = true
  | 0, t, t', ht, h => by
    unfold isNum at h
    split at h
    · obtain rfl := ht.construct
      exact h
    · rename_i e; cases e
    · cases h
  | n + 1, t, t', ht, h => by
    unfold isNum at h
    split at h
    · rename_i e; cases e
    · rename_i e
      cases e
      obtain ⟨a', b', rfl, h1, h2⟩ := ht.app
      obtain rfl := h1.construct
      rw [Bool.and_eq_true] at h
      show (iidB _ nat && isNum nat n b') = true
      rw [Bool.and_eq_true]
      exact ⟨h.1, isNum_an h2 h.2⟩
    · cases h

/-- Equality up to names of binders is a relation for the walk. -/
theorem anEq_rel : TRel AnEq where
  box h := h.box
  box' h := h.symm.box
  bvar h := h.bvar
  const h := h.const
  const' h := h.symm.const
  lambda h := h.lambda
  lambda' h := have ⟨x, b, h, _⟩ := h.symm.lambda; ⟨x, b, h⟩
  letIn h := h.letIn
  app h := h.app
  proj h := h.proj
  construct h := h.construct
  case h := h.case
  fix h := h.fix
  spine h := .inl h.spine
  mkApps {f f' ts ts'} h hs := by
    unfold AnEq
    rw [an_mkApps, an_mkApps, show an f' = an f from h, list_an.2 hs]
  lift {t t'} h := by
    unfold AnEq
    rw [an_lbLift, an_lbLift, show an t' = an t from h]
  inst {a a' b b'} ha hb := by
    unfold AnEq
    rw [an_instAt, an_instAt, show an a' = an a from ha, show an b' = an b from hb]
  closed {t t' n} h hc := by rw [show an t' = an t from h]; exact hc
  cast {t t'} h hc := by rw [show an t' = an t from h]; exact hc
  recFix {t t' _ _ _ _ _} h hc := by rw [show an t' = an t from h]; exact hc
  num h hn := isNum_an h hn

/-! ## The simulation -/

/-- `L'` declares the constructors of `L` with the same data, and the bodies of `L` up to names of binders. -/
abbrev LSim (L L' : GlobalDeclarations) : Prop := LRel AnEq L L'

theorem declB_sim {L L' : GlobalDeclarations} (H : LSim L L') {decls : List ConstantInfo} {S : List At} {lps : List Name} {p : List Bool}
    {self : Option SelfW} {iv : InductiveVal} {prop : Bool} (h : WCtx.declB ⟨decls, L, S, lps, p, self⟩ iv prop = true) :
    WCtx.declB ⟨decls, L', S, lps, p, self⟩ iv prop = true := declB_rel H h

/-- **The walk in larger declarations, up to names of binders.** -/
theorem walk_sim {L L' : GlobalDeclarations} (H : LSim L L') {decls : List ConstantInfo} {S : List At} {lps : List Name}
    {p : List Bool} {self : Option SelfW} (f : Nat) :
    RecRel AnEq (walk ⟨decls, L, S, lps, p, self⟩ f) (walk ⟨decls, L', S, lps, p, self⟩ f) := walk_rel anEq_rel H f

theorem checkRecAt_sim {L L' : GlobalDeclarations} (H : LSim L L') {decls : List ConstantInfo} {S : List At} {sw : SelfW} {a : At}
    (h : checkRecAt decls L S sw a = true) : checkRecAt decls L' S sw a = true := checkRecAt_rel anEq_rel H h

end NaturalModel.E4.Gen
