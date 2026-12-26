import Middle.Peregrine.PEval

/-!
# Constant lifting (Peregrine's `ELiftConstants`)

`liftProg (lenv, t)`: every maximal closed constructor tree of at least two constructors in a
constant body or in the main term (`collect`) is replaced by a reference to a fresh constant whose
body is that tree; structurally equal trees share one constant (`tEq`). The new constants
`PGLift.lifted_<i>` are appended to the environment. A tree is replaced only if the name is
not declared in `lenv` and the appended declarations give it that tree as body (`okName`, both
Boolean); otherwise it stays. The rewrite is the rule `lift` of the relation `PSS`
(`Middle/LBoxNat/PSS.lean`).
-/

open Lean EraseProof

namespace Middle.PG

open LcnfProof.PassB (tEq tEq_sound)

/-- The number of constructor nodes of a constructor tree. -/
def ctSize : LBTerm → Nat
  | .construct .. => 1
  | .app f a => ctSize f + ctSize a
  | _ => 0

/-- A subterm that the pass lifts: an application that is a constructor tree with at least two
constructors. -/
def liftable (t : LBTerm) : Bool :=
  match t with
  | .app .. => CT t && decide (2 ≤ ctSize t)
  | _ => false

/-- Add `t` to the list unless an equal term is in it. -/
def addUniq (t : LBTerm) (acc : List LBTerm) : List LBTerm :=
  if acc.any (tEq · t) then acc else acc ++ [t]

mutual
/-- The maximal liftable subterms, added to `acc`. -/
def collect (acc : List LBTerm) : LBTerm → List LBTerm
  | .lambda _ b => collect acc b
  | .letIn _ b c => collect (collect acc b) c
  | .app f a =>
    if liftable (.app f a) then addUniq (.app f a) acc else collect (collect acc f) a
  | .construct _ _ as => collectL acc as
  | .case _ d bs => collectB (collect acc d) bs
  | .proj _ d => collect acc d
  | .fix ds _ => collectD acc ds
  | _ => acc
/-- `collect` on argument lists. -/
def collectL (acc : List LBTerm) : List LBTerm → List LBTerm
  | [] => acc
  | a :: as => collectL (collect acc a) as
/-- `collect` on case branches. -/
def collectB (acc : List LBTerm) : List (List BinderName × LBTerm) → List LBTerm
  | [] => acc
  | (_, b) :: bs => collectB (collect acc b) bs
/-- `collect` on fixpoint bodies. -/
def collectD (acc : List LBTerm) : List (@FixDef LBTerm) → List LBTerm
  | [] => acc
  | ⟨_, b, _⟩ :: ds => collectD (collect acc b) ds
end

/-- The name of the `i`-th lifted constant. -/
def liftName (i : Nat) : Kername := { mp := .MPdot (.MPfile []) "PGLift", id := s!"lifted_{i}" }

/-- The table: each collected tree with its name. -/
def mkTable (vs : List LBTerm) : List (LBTerm × Kername) :=
  (List.range vs.length).zip vs |>.map fun (i, v) => (v, liftName i)

/-- The appended declarations. -/
def newDecls (tbl : List (LBTerm × Kername)) : GlobalDeclarations :=
  tbl.map fun (v, k) => (k, .constantDecl ⟨some v⟩)

/-- The name of a tree in the table. -/
def findName (t : LBTerm) : List (LBTerm × Kername) → Option Kername
  | [] => none
  | (v, k) :: r => if tEq v t then some k else findName t r

/-- The name is not declared in `lenv`, and the appended declarations give it the body `t`. -/
def okName (lenv new : GlobalDeclarations) (k : Kername) (t : LBTerm) : Bool :=
  (lenv.find? (·.1 == k)).isNone &&
    match lookupConst new k with
    | some ⟨some b⟩ => tEq b t
    | _ => false

/-- The lifted constant of `t`, when there is one. -/
def liftRef (lenv new : GlobalDeclarations) (tbl : List (LBTerm × Kername)) (t : LBTerm) :
    Option Kername :=
  if liftable t then
    match findName t tbl with
    | some k => if okName lenv new k t then some k else none
    | none => none
  else none

section
variable (lenv new : GlobalDeclarations) (tbl : List (LBTerm × Kername))

mutual
/-- Replace the liftable subterms by their constants. -/
def liftT : LBTerm → LBTerm
  | .lambda na b => .lambda na (liftT b)
  | .letIn na b c => .letIn na (liftT b) (liftT c)
  | .app f a =>
    match liftRef lenv new tbl (.app f a) with
    | some k => .const k
    | none => .app (liftT f) (liftT a)
  | .construct i c as => .construct i c (liftL as)
  | .case ip d bs => .case ip (liftT d) (liftB bs)
  | .proj p d => .proj p (liftT d)
  | .fix ds i => .fix (liftD ds) i
  | t => t
/-- `liftT` on argument lists. -/
def liftL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => liftT a :: liftL as
/-- `liftT` on case branches. -/
def liftB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, liftT b) :: liftB bs
/-- `liftT` on fixpoint bodies. -/
def liftD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, liftT b, r⟩ :: liftD ds
end
end

/-- A declaration with its body lifted. -/
def liftDecl (lenv new : GlobalDeclarations) (tbl : List (LBTerm × Kername)) :
    Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl ⟨some b⟩) => (kn, .constantDecl ⟨some (liftT lenv new tbl b)⟩)
  | d => d

/-- The trees of the program, from the deepest declaration up, then the main term. -/
def collectProg (p : GlobalDeclarations × LBTerm) : List LBTerm :=
  let acc := p.1.reverse.foldl (fun acc (_, d) => match d with
    | .constantDecl ⟨some b⟩ => collect acc b
    | _ => acc) []
  collect acc p.2

/-- **Constant lifting.** -/
def liftProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let tbl := mkTable (collectProg p)
  let new := newDecls tbl
  (p.1.map (liftDecl p.1 new tbl) ++ new, liftT p.1 new tbl p.2)

/-! ## Correctness -/

section
variable {lenv new : GlobalDeclarations} {tbl : List (LBTerm × Kername)}

theorem liftDecl_fst (lenv new : GlobalDeclarations) (tbl : List (LBTerm × Kername)) :
    ∀ d : Kername × GlobalDecl, (liftDecl lenv new tbl d).1 = d.1
  | (_, .inductiveDecl _) => rfl
  | (_, .constantDecl ⟨none⟩) => rfl
  | (_, .constantDecl ⟨some _⟩) => rfl

theorem find?_map_liftDecl (lenv new : GlobalDeclarations) (tbl : List (LBTerm × Kername))
    (k : Kername) : ∀ (L : GlobalDeclarations),
    (L.map (liftDecl lenv new tbl)).find? (·.1 == k) =
      (L.find? (·.1 == k)).map (liftDecl lenv new tbl)
  | [] => rfl
  | (kn, d) :: L => by
    have e : (liftDecl lenv new tbl (kn, d)).1 = kn := liftDecl_fst lenv new tbl _
    simp only [List.map_cons, List.find?_cons, e]
    split
    · rfl
    · exact find?_map_liftDecl lenv new tbl k L

/-- Lookups in the target environment. -/
theorem find?_target (k : Kername) :
    (lenv.map (liftDecl lenv new tbl) ++ new).find? (·.1 == k) =
      match lenv.find? (·.1 == k) with
      | some d => some (liftDecl lenv new tbl d)
      | none => new.find? (·.1 == k) := by
  rw [List.find?_append, find?_map_liftDecl]
  cases lenv.find? (·.1 == k) <;> rfl

theorem lookupConst_target_fresh {k : Kername} (hk : (lenv.find? (·.1 == k)).isNone = true) :
    lookupConst (lenv.map (liftDecl lenv new tbl) ++ new) k = lookupConst new k := by
  unfold lookupConst
  rw [find?_target]
  rw [Option.isNone_iff_eq_none] at hk
  rw [hk]

theorem lookupConst_target {k : Kername} {cb : ConstantBody} (h : lookupConst lenv k = some cb) :
    lookupConst (lenv.map (liftDecl lenv new tbl) ++ new) k =
      some ⟨cb.cst_body.map (liftT lenv new tbl)⟩ := by
  unfold lookupConst at h ⊢
  rw [find?_target]
  revert h
  cases e : lenv.find? (·.1 == k) with
  | none => intro h; cases h
  | some d =>
    obtain ⟨kn, d⟩ := d
    cases d with
    | inductiveDecl _ => intro h; cases h
    | constantDecl cb' =>
      intro h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨b⟩ := cb'
      cases b <;> rfl

theorem lookupInd_target (i : InductiveId) :
    lookupInd (lenv.map (liftDecl lenv (newDecls tbl) tbl) ++ newDecls tbl) i = lookupInd lenv i := by
  unfold lookupInd
  rw [find?_target]
  cases e : lenv.find? (·.1 == i.mutualBlockName) with
  | some d =>
    obtain ⟨kn, d⟩ := d
    cases d with
    | inductiveDecl _ => rfl
    | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl
  | none =>
    simp only
    have : ∀ (T : List (LBTerm × Kername)),
        ((newDecls T).find? (·.1 == i.mutualBlockName)).bind
          (fun e => match e with | (_, .inductiveDecl mib) => some mib | _ => none) = none := by
      intro T
      induction T with
      | nil => rfl
      | cons x T ih =>
        simp only [newDecls, List.map_cons, List.find?_cons] at ih ⊢
        split
        · rfl
        · exact ih
    have h := this tbl
    revert h
    cases (newDecls tbl).find? (·.1 == i.mutualBlockName) with
    | none => intro _; rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | constantDecl _ => intro _; rfl
      | inductiveDecl _ => intro h; cases h

theorem liftRef_spec {t : LBTerm} {k : Kername} (h : liftRef lenv new tbl t = some k) :
    liftable t = true ∧ okName lenv new k t = true := by
  unfold liftRef at h
  split at h
  · rename_i hl
    split at h
    · split at h
      · cases h; exact ⟨hl, by assumption⟩
      · cases h
    · cases h
  · cases h

theorem lift_rel {t : LBTerm} {k : Kername}
    (h : liftRef lenv new tbl t = some k) :
    PS lenv (lenv.map (liftDecl lenv new tbl) ++ new) t (.const k) := by
  obtain ⟨hl, hok⟩ := liftRef_spec h
  unfold okName at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hf, hb⟩ := hok
  have hlk := lookupConst_target_fresh (new := new) (tbl := tbl) hf
  split at hb
  · rename_i b e
    have e2 := tEq_sound _ _ hb
    rw [e2] at e
    cases t with
    | app f a =>
      simp only [liftable, Bool.and_eq_true] at hl
      exact .lift hl.1 (by rw [hlk, e]) rfl
    | _ => simp [liftable] at hl
  · cases hb

mutual
theorem liftT_rel : ∀ t : LBTerm,
    PS lenv (lenv.map (liftDecl lenv new tbl) ++ new) t (liftT lenv new tbl t)
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => by rw [liftT]; exact .lambda (liftT_rel b)
  | .letIn _ b c => by rw [liftT]; exact .letIn (liftT_rel b) (liftT_rel c)
  | .app f a => by
    rw [liftT]
    split
    · rename_i k h; exact lift_rel h
    · exact .app (liftT_rel f) (liftT_rel a)
  | .const kn => .const kn
  | .construct _ _ as => by rw [liftT]; exact .construct (liftL_rel as)
  | .case _ d bs => by rw [liftT]; exact .case (liftT_rel d) (liftB_rel bs)
  | .proj _ d => by rw [liftT]; exact .proj (liftT_rel d)
  | .fix ds _ => by rw [liftT]; exact .fix (liftD_rel ds)
  | .prim p => .prim p
theorem liftL_rel : ∀ as : List LBTerm,
    PSL lenv (lenv.map (liftDecl lenv new tbl) ++ new) as (liftL lenv new tbl as)
  | [] => .nil
  | a :: as => .cons (liftT_rel a) (liftL_rel as)
theorem liftB_rel : ∀ bs : List (List BinderName × LBTerm),
    PSB lenv (lenv.map (liftDecl lenv new tbl) ++ new) bs (liftB lenv new tbl bs)
  | [] => .nil
  | (_, b) :: bs => .cons (liftT_rel b) (liftB_rel bs)
theorem liftD_rel : ∀ ds : List (@FixDef LBTerm),
    PSD lenv (lenv.map (liftDecl lenv new tbl) ++ new) ds (liftD lenv new tbl ds)
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (liftT_rel b) (liftD_rel ds)
end

theorem liftProg_env (p : GlobalDeclarations × LBTerm) :
    PEnv p.1 (liftProg p).1 where
  const c cb b hl hb := by
    refine ⟨_, _, lookupConst_target hl, by rw [hb]; rfl, liftT_rel b⟩
  ind i := lookupInd_target i

theorem liftProg_rel (p : GlobalDeclarations × LBTerm) :
    PS p.1 (liftProg p).1 p.2 (liftProg p).2 := liftT_rel p.2

end

end Middle.PG
