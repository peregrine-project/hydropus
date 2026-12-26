import Middle.Peregrine.PEval

/-!
# Identity cases (Peregrine's `case_id` of `ELboxOpts`)

`cidProg (lenv, t)`: bottom-up, `case (I, 0) d brs` becomes `d` when `I` is not propositional, has
no parameters (`indIsPropAndPars lenv I = some (false, 0)`) and every branch rebuilds its
constructor from its fields (`IdBrs`). The constant bodies are rewritten in place. The rewrite
is the rule `caseId` of the relation `PSS` (`Middle/LBoxNat/PSS.lean`).

Peregrine's pass runs after the removal of parameters, so that it also applies to inductives with
parameters; on λ□ with parameters (pass B's input) the parameters of the scrutinee's value are not
in the branch, and the rule is restricted to inductives without parameters.
-/

open Lean EraseProof

namespace Middle.PG

/-- The condition of the rewrite. -/
def cidOk (lenv : GlobalDeclarations) (ip : InductiveId × Nat)
    (brs : List (List BinderName × LBTerm)) : Bool :=
  decide (ip.2 = 0) && decide (indIsPropAndPars lenv ip.1 = some (false, 0)) && IdBrs ip.1 0 brs

section
variable (lenv : GlobalDeclarations)

mutual
/-- Remove the identity cases. -/
def cidT : LBTerm → LBTerm
  | .lambda na b => .lambda na (cidT b)
  | .letIn na b c => .letIn na (cidT b) (cidT c)
  | .app f a => .app (cidT f) (cidT a)
  | .construct i c as => .construct i c (cidL as)
  | .case ip d bs => if cidOk lenv ip bs then cidT d else .case ip (cidT d) (cidB bs)
  | .proj p d => .proj p (cidT d)
  | .fix ds i => .fix (cidD ds) i
  | t => t
/-- `cidT` on argument lists. -/
def cidL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => cidT a :: cidL as
/-- `cidT` on case branches. -/
def cidB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, cidT b) :: cidB bs
/-- `cidT` on fixpoint bodies. -/
def cidD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, cidT b, r⟩ :: cidD ds
end
end

/-- A declaration with its body rewritten. -/
def cidDecl (lenv : GlobalDeclarations) : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl ⟨some b⟩) => (kn, .constantDecl ⟨some (cidT lenv b)⟩)
  | d => d

/-- **Identity cases removed.** -/
def cidProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (p.1.map (cidDecl p.1), cidT p.1 p.2)

/-! ## Correctness -/

section
variable {lenv : GlobalDeclarations}

mutual
theorem cidT_rel : ∀ t : LBTerm, PS lenv (lenv.map (cidDecl lenv)) t (cidT lenv t)
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => by rw [cidT]; exact .lambda (cidT_rel b)
  | .letIn _ b c => by rw [cidT]; exact .letIn (cidT_rel b) (cidT_rel c)
  | .app f a => by rw [cidT]; exact .app (cidT_rel f) (cidT_rel a)
  | .const kn => .const kn
  | .construct _ _ as => by rw [cidT]; exact .construct (cidL_rel as)
  | .case ip d bs => by
    rw [cidT]
    split
    · rename_i h
      obtain ⟨ind, n⟩ := ip
      simp only [cidOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      subst h1
      exact .caseId h2 h3 (cidT_rel d)
    · exact .case (cidT_rel d) (cidB_rel bs)
  | .proj _ d => by rw [cidT]; exact .proj (cidT_rel d)
  | .fix ds _ => by rw [cidT]; exact .fix (cidD_rel ds)
  | .prim p => .prim p
theorem cidL_rel : ∀ as : List LBTerm, PSL lenv (lenv.map (cidDecl lenv)) as (cidL lenv as)
  | [] => .nil
  | a :: as => .cons (cidT_rel a) (cidL_rel as)
theorem cidB_rel : ∀ bs : List (List BinderName × LBTerm),
    PSB lenv (lenv.map (cidDecl lenv)) bs (cidB lenv bs)
  | [] => .nil
  | (_, b) :: bs => .cons (cidT_rel b) (cidB_rel bs)
theorem cidD_rel : ∀ ds : List (@FixDef LBTerm),
    PSD lenv (lenv.map (cidDecl lenv)) ds (cidD lenv ds)
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (cidT_rel b) (cidD_rel ds)
end

theorem cidDecl_fst : ∀ d : Kername × GlobalDecl, (cidDecl lenv d).1 = d.1
  | (_, .inductiveDecl _) => rfl
  | (_, .constantDecl ⟨none⟩) => rfl
  | (_, .constantDecl ⟨some _⟩) => rfl

theorem find?_map_cidDecl (k : Kername) : ∀ (L : GlobalDeclarations),
    (L.map (cidDecl lenv)).find? (·.1 == k) = (L.find? (·.1 == k)).map (cidDecl lenv)
  | [] => rfl
  | (kn, d) :: L => by
    have e : (cidDecl lenv (kn, d)).1 = kn := cidDecl_fst _
    simp only [List.map_cons, List.find?_cons, e]
    split
    · rfl
    · exact find?_map_cidDecl k L

theorem cidProg_env (p : GlobalDeclarations × LBTerm) : PEnv p.1 (cidProg p).1 where
  const c cb b hl hb := by
    simp only [cidProg]
    unfold lookupConst at hl ⊢
    rw [find?_map_cidDecl]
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
        exact ⟨_, _, rfl, rfl, cidT_rel b⟩
  ind i := by
    simp only [cidProg]
    unfold lookupInd
    rw [find?_map_cidDecl]
    cases p.1.find? (·.1 == i.mutualBlockName) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

theorem cidProg_rel (p : GlobalDeclarations × LBTerm) :
    PS p.1 (cidProg p).1 p.2 (cidProg p).2 := cidT_rel p.2

end

end Middle.PG
