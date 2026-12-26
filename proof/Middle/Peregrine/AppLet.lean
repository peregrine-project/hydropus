import Middle.Peregrine.PEval

/-!
# Applied lets and applied cases (the applied lets and matches of Peregrine's `let_fun`)

`alProg (lenv, t)`: bottom-up, `(let x := b in f) a` becomes `let x := b in f a↑`, and
`(case d of Cᵢ xs ⇒ bᵢ) a` with an atomic argument `a` (a variable, `□`, a nullary constructor, a
primitive) becomes `case d of Cᵢ xs ⇒ bᵢ a↑` (`floatApp`, one level). The constant bodies are rewritten in place. The rewrites are the rules
`appLet` and `appCase` of the relation `PSS` (`Middle/LBoxNat/PSS.lean`).
The shrink reduction `shrIter`, run again after this pass, contracts the β-redexes `(λ y. e) a↑`
that the rewrite exposes (the convoy pattern of the matchers).

`mapBodies g lenv` rewrites every constant body with `g`.
-/

open Lean EraseProof

namespace Middle.PG

/-! ## Rewriting the bodies of an environment -/

/-- A declaration with its body rewritten by `g`. -/
def mapDecl (g : LBTerm → LBTerm) : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl ⟨some b⟩) => (kn, .constantDecl ⟨some (g b)⟩)
  | d => d

/-- Every constant body rewritten by `g`. -/
def mapBodies (g : LBTerm → LBTerm) (lenv : GlobalDeclarations) : GlobalDeclarations :=
  lenv.map (mapDecl g)

theorem mapDecl_fst (g : LBTerm → LBTerm) : ∀ d : Kername × GlobalDecl, (mapDecl g d).1 = d.1
  | (_, .inductiveDecl _) => rfl
  | (_, .constantDecl ⟨none⟩) => rfl
  | (_, .constantDecl ⟨some _⟩) => rfl

theorem find?_mapDecl (g : LBTerm → LBTerm) (k : Kername) : ∀ (L : GlobalDeclarations),
    (L.map (mapDecl g)).find? (·.1 == k) = (L.find? (·.1 == k)).map (mapDecl g)
  | [] => rfl
  | (kn, d) :: L => by
    have e : (mapDecl g (kn, d)).1 = kn := mapDecl_fst g _
    simp only [List.map_cons, List.find?_cons, e]
    split
    · rfl
    · exact find?_mapDecl g k L

theorem mapBodies_env {g : LBTerm → LBTerm} {lenv : GlobalDeclarations}
    (hg : ∀ b, PS lenv (mapBodies g lenv) b (g b)) : PEnv lenv (mapBodies g lenv) where
  const c cb b hl hb := by
    unfold lookupConst at hl ⊢
    unfold mapBodies
    rw [find?_mapDecl]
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
    unfold lookupInd mapBodies
    rw [find?_mapDecl]
    cases lenv.find? (·.1 == i.mutualBlockName) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

/-! ## The rewrite -/

/-- The arguments that are pushed into the branches of an applied `case` (as Peregrine's atomic
arguments: no computation is duplicated). -/
def atomicArg : LBTerm → Bool
  | .bvar _ | .box | .construct _ _ [] | .prim _ => true
  | _ => false

/-- One level of floating: an application of a `let` becomes the `let` of the application, an
application of a `case` to an atomic argument the `case` of the applications. -/
def floatApp (f a : LBTerm) : LBTerm :=
  match f with
  | .letIn na b g => .letIn na b (.app g (lbLift 1 0 a))
  | .case ip d (br :: brs) =>
    if atomicArg a then .case ip d (pushB a (br :: brs)) else .app (.case ip d (br :: brs)) a
  | f => .app f a

mutual
/-- Float the applied lets, bottom-up. -/
def alT : LBTerm → LBTerm
  | .lambda na b => .lambda na (alT b)
  | .letIn na b c => .letIn na (alT b) (alT c)
  | .app f a => floatApp (alT f) (alT a)
  | .construct i c as => .construct i c (alL as)
  | .case ip d bs => .case ip (alT d) (alB bs)
  | .proj p d => .proj p (alT d)
  | .fix ds i => .fix (alD ds) i
  | t => t
/-- `alT` on argument lists. -/
def alL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => alT a :: alL as
/-- `alT` on case branches. -/
def alB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, alT b) :: alB bs
/-- `alT` on fixpoint bodies. -/
def alD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, alT b, r⟩ :: alD ds
end

/-- **Applied lets floated.** -/
def alProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (mapBodies alT p.1, alT p.2)

section
variable {lenv lenv' : GlobalDeclarations}

theorem floatApp_rel {f f' a a' : LBTerm} (hf : PS lenv lenv' f f') (ha : PS lenv lenv' a a') :
    PS lenv lenv' (.app f a) (floatApp f' a') := by
  unfold floatApp
  split
  · exact .appLet hf ha
  · split
    · exact .appCase hf (List.cons_ne_nil _ _) ha
    · exact .app hf ha
  · exact .app hf ha

mutual
theorem alT_rel : ∀ t : LBTerm, PS lenv lenv' t (alT t)
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => by rw [alT]; exact .lambda (alT_rel b)
  | .letIn _ b c => by rw [alT]; exact .letIn (alT_rel b) (alT_rel c)
  | .app f a => by rw [alT]; exact floatApp_rel (alT_rel f) (alT_rel a)
  | .const kn => .const kn
  | .construct _ _ as => by rw [alT]; exact .construct (alL_rel as)
  | .case _ d bs => by rw [alT]; exact .case (alT_rel d) (alB_rel bs)
  | .proj _ d => by rw [alT]; exact .proj (alT_rel d)
  | .fix ds _ => by rw [alT]; exact .fix (alD_rel ds)
  | .prim p => .prim p
theorem alL_rel : ∀ as : List LBTerm, PSL lenv lenv' as (alL as)
  | [] => .nil
  | a :: as => .cons (alT_rel a) (alL_rel as)
theorem alB_rel : ∀ bs : List (List BinderName × LBTerm), PSB lenv lenv' bs (alB bs)
  | [] => .nil
  | (_, b) :: bs => .cons (alT_rel b) (alB_rel bs)
theorem alD_rel : ∀ ds : List (@FixDef LBTerm), PSD lenv lenv' ds (alD ds)
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (alT_rel b) (alD_rel ds)
end

end

theorem alProg_env (p : GlobalDeclarations × LBTerm) : PEnv p.1 (alProg p).1 :=
  mapBodies_env fun b => alT_rel b

theorem alProg_rel (p : GlobalDeclarations × LBTerm) : PS p.1 (alProg p).1 p.2 (alProg p).2 :=
  alT_rel p.2

end Middle.PG
