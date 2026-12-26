import Middle.Shrink.Pass

/-!
# Recursor inlining (Peregrine's `RecursorInlining`)

`recProg (lenv, t)`: every occurrence of a recursor constant (`isRecName`: a constant whose last
name component is `rec`, `recOn`, `brecOn`, `binductionOn`, or ends in `_rec`/`_rect`) that has a
closed body in `lenv` is replaced by that body, in the main term and in every constant body.
Peregrine adds the recursors of the program to the inlinings and then runs MetaRocq's verified
inlining; here the rewrite is the rule `inline` of the shrink relation `Sim`
(`Middle/Shrink/Sim.lean`). The shrink reduction `shrIter`, run after it, β-reduces the inlined recursors. The environment is unchanged except for the rewritten bodies.
-/

open Lean EraseProof EraseProof.Boundary IRSem.LBox Pipeline

namespace Middle.PG

/-- The recursor names. -/
def isRecName (k : Kername) : Bool :=
  k.id == "rec" || k.id == "recOn" || k.id == "brecOn" || k.id == "binductionOn" ||
    k.id.endsWith "_rec" || k.id.endsWith "_rect"

/-- The body to inline for a constant, if it is a recursor with a closed body. -/
def recBody (lenv : GlobalDeclarations) (k : Kername) : Option LBTerm :=
  if isRecName k then
    match lookupConst lenv k with
    | some ⟨some b⟩ => if closedn 0 b then some b else none
    | _ => none
  else none

section
variable (lenv : GlobalDeclarations)

mutual
/-- Inline the recursors. -/
def recT : LBTerm → LBTerm
  | .lambda na b => .lambda na (recT b)
  | .letIn na b c => .letIn na (recT b) (recT c)
  | .app f a => .app (recT f) (recT a)
  | .const k => match recBody lenv k with
    | some b => b
    | none => .const k
  | .construct i c as => .construct i c (recL as)
  | .case ip d bs => .case ip (recT d) (recB bs)
  | .proj p d => .proj p (recT d)
  | .fix ds i => .fix (recD ds) i
  | t => t
/-- `recT` on argument lists. -/
def recL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => recT a :: recL as
/-- `recT` on case branches. -/
def recB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, recT b) :: recB bs
/-- `recT` on fixpoint bodies. -/
def recD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, recT b, r⟩ :: recD ds
end
end

/-- A declaration with its body rewritten. -/
def recDecl (lenv : GlobalDeclarations) : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl ⟨some b⟩) => (kn, .constantDecl ⟨some (recT lenv b)⟩)
  | d => d

/-- **Recursors inlined.** -/
def recProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (p.1.map (recDecl p.1), recT p.1 p.2)

/-! ## Correctness -/

section
variable {lenv : GlobalDeclarations}

theorem recBody_spec {k : Kername} {b : LBTerm} (h : recBody lenv k = some b) :
    lookupConst lenv k = some ⟨some b⟩ ∧ closedn 0 b = true := by
  unfold recBody at h
  split at h
  · split at h
    · rename_i b' e
      split at h
      · cases h; exact ⟨e, by assumption⟩
      · cases h
    · cases h
  · cases h

mutual
theorem recT_sim : ∀ t : LBTerm, Sim lenv t (recT lenv t)
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => by rw [recT]; exact .lambda (recT_sim b)
  | .letIn _ b c => by rw [recT]; exact .letIn (recT_sim b) (recT_sim c)
  | .app f a => by rw [recT]; exact .app (recT_sim f) (recT_sim a)
  | .const k => by
    rw [recT]
    split
    · rename_i b h
      obtain ⟨hl, hc⟩ := recBody_spec h
      exact .inline hl rfl (Sim.refl b) hc
    · exact .const k
  | .construct _ _ as => by rw [recT]; exact .construct (recL_sim as)
  | .case _ d bs => by rw [recT]; exact .case (recT_sim d) (recB_sim bs)
  | .proj _ d => by rw [recT]; exact .proj (recT_sim d)
  | .fix ds _ => by rw [recT]; exact .fix (recD_sim ds)
  | .prim p => .prim p
theorem recL_sim : ∀ as : List LBTerm, SimL lenv as (recL lenv as)
  | [] => .nil
  | a :: as => .cons (recT_sim a) (recL_sim as)
theorem recB_sim : ∀ bs : List (List BinderName × LBTerm), SimB lenv bs (recB lenv bs)
  | [] => .nil
  | (_, b) :: bs => .cons (recT_sim b) (recB_sim bs)
theorem recD_sim : ∀ ds : List (@FixDef LBTerm), SimD lenv ds (recD lenv ds)
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (recT_sim b) (recD_sim ds)
end

theorem recDecl_fst : ∀ d : Kername × GlobalDecl, (recDecl lenv d).1 = d.1
  | (_, .inductiveDecl _) => rfl
  | (_, .constantDecl ⟨none⟩) => rfl
  | (_, .constantDecl ⟨some _⟩) => rfl

theorem find?_map_recDecl (k : Kername) : ∀ (L : GlobalDeclarations),
    (L.map (recDecl lenv)).find? (·.1 == k) = (L.find? (·.1 == k)).map (recDecl lenv)
  | [] => rfl
  | (kn, d) :: L => by
    have e : (recDecl lenv (kn, d)).1 = kn := recDecl_fst _
    simp only [List.map_cons, List.find?_cons, e]
    split
    · rfl
    · exact find?_map_recDecl k L

theorem recProg_env (p : GlobalDeclarations × LBTerm) : EnvSim p.1 (recProg p).1 where
  const c cb b hl hb := by
    simp only [recProg]
    unfold lookupConst at hl ⊢
    rw [find?_map_recDecl]
    revert hl
    cases e : p.1.find? (·.1 == c) with
    | none => intro h; cases h
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => intro h; cases h
      | constantDecl cb' =>
        intro h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨body⟩ := cb'
        simp only at hb
        subst hb
        exact ⟨_, _, rfl, rfl, recT_sim b⟩
  ind i := by
    simp only [recProg]
    unfold lookupInd
    rw [find?_map_recDecl]
    cases p.1.find? (·.1 == i.mutualBlockName) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

end

/-- **Recursor inlining preserves first-order results.** -/
theorem recProg_correct {p : GlobalDeclarations × LBTerm} {v : LBTerm} (hcl : BodiesClosed p.1)
    (ht : closedn 0 p.2 = true) (hv : Ref p.1 p.2 v) (hs : FoSat p.1 v) :
    Ref (recProg p).1 (recProg p).2 v ∧ FoSat (recProg p).1 v := by
  obtain ⟨v', ev, sv, -⟩ := sim_eval hcl (recProg_env p) hv ht (recT_sim p.2)
  rw [Sim.eq_of_foSat hs sv] at ev
  exact ⟨ev, (recProg_env p).foSat hs⟩

/-- **Recursor inlining as a pass** (`RecursorInlining`). -/
def recPass : Pass LBoxFO LBoxFO where
  Err := Empty
  compile p := .ok (recProg p)
  check := shrinkCheck
  Rel _ v w := w = v
  correct := by
    rintro p q v hk hq ⟨hv, hs⟩
    cases hq
    simp only [shrinkCheck, Bool.and_eq_true] at hk
    exact ⟨v, recProg_correct (NaturalModel.LBEvalFuel.bodiesClosed_of_B hk.2) hk.1 hv hs, rfl⟩

end Middle.PG
