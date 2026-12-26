import Middle.Peregrine.AppLet

/-!
# Dead-argument elimination for constants (MetaRocq's `dearg_consts`)

`deargProg (lenv, t)`: for every constant `f := λ x. b` whose parameter `x` is dead
(`noOcc 0 b`) a constant `g = f.PGdearg` with body `b` without the parameter (`csubst □ 0 b`) is
appended, and every application `f a` (in the main term and in the constant bodies) becomes `g`;
the argument is not evaluated any more. The replacement is made only when `g` is not declared in
`lenv` and the appended declarations give it that body (`deargOk`, Boolean: the decidable side
condition of the pass). A second round removes the next dead parameter (of `g`). The rewrite is
the rule `deargC` of the relation `PSS` (`Middle/LBoxNat/PSS.lean`).

MetaRocq's dearging (its `dearg_ctors`, `dearg_consts`) reads the dead parameters from the types and
also removes them from constructors; on untyped λ□ the parameters of constructors are kept (pass B
compiles them as fields), and the dead parameters are those that the body does not use.
-/

open Lean EraseProof

namespace Middle.PG

open LcnfProof.PassB (tEq tEq_sound)

/-- The name of the constant without the dead parameter. -/
def deargName (f : Kername) : Kername := { mp := .MPdot f.mp f.id, id := "PGdearg" }

/-- The constants with a dead first parameter and closed body. -/
def deargTable (lenv : GlobalDeclarations) : List (Kername × Kername) :=
  lenv.filterMap fun (f, d) => match d with
    | .constantDecl ⟨some (.lambda _ b)⟩ =>
      if noOcc 0 b && closedn 1 b then some (f, deargName f) else none
    | _ => none

/-- The appended declarations. -/
def deargNew (lenv : GlobalDeclarations) (tbl : List (Kername × Kername)) : GlobalDeclarations :=
  tbl.filterMap fun (f, g) => match lookupConst lenv f with
    | some ⟨some (.lambda _ b)⟩ => some (g, .constantDecl ⟨some (csubst .box 0 b)⟩)
    | _ => none

/-- The side condition of the replacement of `f a` by `g`. -/
def deargOk (lenv new : GlobalDeclarations) (f g : Kername) : Bool :=
  (lenv.find? (·.1 == g)).isNone &&
    match lookupConst lenv f, lookupConst new g with
    | some ⟨some (.lambda _ b)⟩, some ⟨some B⟩ => noOcc 0 b && tEq B (csubst .box 0 b)
    | _, _ => false

/-- The replacement of an application, if any. -/
def deargRef (lenv new : GlobalDeclarations) (tbl : List (Kername × Kername)) :
    LBTerm → Option Kername
  | .app (.const f) _ => match tbl.find? (·.1 == f) with
    | some (_, g) => if deargOk lenv new f g then some g else none
    | none => none
  | _ => none

section
variable (lenv new : GlobalDeclarations) (tbl : List (Kername × Kername))

mutual
/-- Replace the applications of the constants with a dead parameter. -/
def deT : LBTerm → LBTerm
  | .lambda na b => .lambda na (deT b)
  | .letIn na b c => .letIn na (deT b) (deT c)
  | .app f a => match deargRef lenv new tbl (.app f a) with
    | some g => .const g
    | none => .app (deT f) (deT a)
  | .construct i c as => .construct i c (deL as)
  | .case ip d bs => .case ip (deT d) (deB bs)
  | .proj p d => .proj p (deT d)
  | .fix ds i => .fix (deD ds) i
  | t => t
/-- `deT` on argument lists. -/
def deL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => deT a :: deL as
/-- `deT` on case branches. -/
def deB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, deT b) :: deB bs
/-- `deT` on fixpoint bodies. -/
def deD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, deT b, r⟩ :: deD ds
end
end

/-- **Dead first parameters of constants removed** (one round). -/
def deargProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let tbl := deargTable p.1
  let new := deargNew p.1 tbl
  (mapBodies (deT p.1 new tbl) p.1 ++ new, deT p.1 new tbl p.2)

/-! ## Lookups in `mapBodies g lenv ++ new` -/

section
variable {g : LBTerm → LBTerm} {lenv new : GlobalDeclarations}

theorem find?_mapBodies_app (k : Kername) :
    (mapBodies g lenv ++ new).find? (·.1 == k) =
      match lenv.find? (·.1 == k) with
      | some d => some (mapDecl g d)
      | none => new.find? (·.1 == k) := by
  unfold mapBodies
  rw [List.find?_append, find?_mapDecl]
  cases lenv.find? (·.1 == k) <;> rfl

theorem lookupConst_mapBodies_fresh {k : Kername} (hk : (lenv.find? (·.1 == k)).isNone = true) :
    lookupConst (mapBodies g lenv ++ new) k = lookupConst new k := by
  unfold lookupConst
  rw [find?_mapBodies_app]
  rw [Option.isNone_iff_eq_none] at hk
  rw [hk]

theorem mapBodies_app_env (hg : ∀ b, PS lenv (mapBodies g lenv ++ new) b (g b))
    (hnew : ∀ e ∈ new, ∃ cb, e.2 = .constantDecl cb) :
    PEnv lenv (mapBodies g lenv ++ new) where
  const c cb b hl hb := by
    unfold lookupConst at hl ⊢
    rw [find?_mapBodies_app]
    revert hl
    cases e : lenv.find? (·.1 == c) with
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
        exact ⟨_, _, rfl, rfl, hg b⟩
  ind i := by
    unfold lookupInd
    rw [find?_mapBodies_app]
    cases e : lenv.find? (·.1 == i.mutualBlockName) with
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl
    | none =>
      simp only
      cases h : new.find? (·.1 == i.mutualBlockName) with
      | none => rfl
      | some d =>
        obtain ⟨cb, hc⟩ := hnew d (List.mem_of_find?_eq_some h)
        obtain ⟨kn, d⟩ := d
        simp only at hc
        subst hc
        rfl

end

/-! ## Correctness -/

section
variable {lenv new : GlobalDeclarations} {tbl : List (Kername × Kername)}

theorem deargRef_spec {t : LBTerm} {g : Kername} (h : deargRef lenv new tbl t = some g) :
    ∃ f a, t = .app (.const f) a ∧ deargOk lenv new f g = true := by
  unfold deargRef at h
  split at h
  · rename_i f a
    split at h
    · split at h
      · cases h; exact ⟨f, a, rfl, by assumption⟩
      · cases h
    · cases h
  · cases h

theorem dearg_rel {t : LBTerm} {g : Kername} (h : deargRef lenv new tbl t = some g) :
    PS lenv (mapBodies (deT lenv new tbl) lenv ++ new) t (.const g) := by
  obtain ⟨f, a, rfl, hok⟩ := deargRef_spec h
  unfold deargOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hf, hm⟩ := hok
  have hlk := lookupConst_mapBodies_fresh (g := deT lenv new tbl) (new := new) hf
  split at hm
  · rename_i na b B e1 e2
    simp only [Bool.and_eq_true] at hm
    obtain ⟨hn, hB⟩ := hm
    have eB := tEq_sound _ _ hB
    exact .deargC e1 rfl (by rw [hlk, e2]) (by rw [eB]) (PS.refl b) hn
  · cases hm

mutual
theorem deT_rel : ∀ t : LBTerm,
    PS lenv (mapBodies (deT lenv new tbl) lenv ++ new) t (deT lenv new tbl t)
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => by rw [deT]; exact .lambda (deT_rel b)
  | .letIn _ b c => by rw [deT]; exact .letIn (deT_rel b) (deT_rel c)
  | .app f a => by
    rw [deT]
    split
    · rename_i g h; exact dearg_rel h
    · exact .app (deT_rel f) (deT_rel a)
  | .const kn => .const kn
  | .construct _ _ as => by rw [deT]; exact .construct (deL_rel as)
  | .case _ d bs => by rw [deT]; exact .case (deT_rel d) (deB_rel bs)
  | .proj _ d => by rw [deT]; exact .proj (deT_rel d)
  | .fix ds _ => by rw [deT]; exact .fix (deD_rel ds)
  | .prim p => .prim p
theorem deL_rel : ∀ as : List LBTerm,
    PSL lenv (mapBodies (deT lenv new tbl) lenv ++ new) as (deL lenv new tbl as)
  | [] => .nil
  | a :: as => .cons (deT_rel a) (deL_rel as)
theorem deB_rel : ∀ bs : List (List BinderName × LBTerm),
    PSB lenv (mapBodies (deT lenv new tbl) lenv ++ new) bs (deB lenv new tbl bs)
  | [] => .nil
  | (_, b) :: bs => .cons (deT_rel b) (deB_rel bs)
theorem deD_rel : ∀ ds : List (@FixDef LBTerm),
    PSD lenv (mapBodies (deT lenv new tbl) lenv ++ new) ds (deD lenv new tbl ds)
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (deT_rel b) (deD_rel ds)
end

end

theorem deargNew_const (lenv : GlobalDeclarations) (tbl : List (Kername × Kername)) :
    ∀ e ∈ deargNew lenv tbl, ∃ cb, e.2 = .constantDecl cb := by
  intro e he
  unfold deargNew at he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨f, g⟩, -, h⟩ := he
  simp only at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem deargProg_env (p : GlobalDeclarations × LBTerm) : PEnv p.1 (deargProg p).1 :=
  mapBodies_app_env (fun b => deT_rel b) (deargNew_const _ _)

theorem deargProg_rel (p : GlobalDeclarations × LBTerm) :
    PS p.1 (deargProg p).1 p.2 (deargProg p).2 := deT_rel p.2

end Middle.PG
