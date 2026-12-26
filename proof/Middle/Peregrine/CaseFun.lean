import Middle.Peregrine.AppLet

/-!
# Case/function permutation (Peregrine's `case_fun` of `ELboxOpts`)

`cfProg (lenv, t)`: bottom-up, `case (I, 0) x [C₁ ⇒ λ y. e₁ | … | Cₖ ⇒ λ y. eₖ]` on a variable `x`
of a non-propositional inductive `I` without parameters, whose branches bind no field, becomes
`λ y. case (I, 0) x↑ [C₁ ⇒ e₁ | … | Cₖ ⇒ eₖ]` (`cfOk`, Boolean). The case is then evaluated when the
function is applied instead of when it is built; the shrink reduction `shrIter` contracts the resulting
`(λ y. case …) a`. The constant bodies are rewritten in place. The rewrite is the rule `caseFun` of
the relation `PSS` (`Middle/LBoxNat/PSS.lean`); its values are related by the rule `lamCase`.

Peregrine's pass also permutes branches with fields (the λ is moved above the field binders, with
the indices of the body permuted); here it is restricted to branches without fields.
-/

open Lean EraseProof

namespace Middle.PG

/-- A λ. -/
def lamName? : LBTerm → Option BinderName
  | .lambda na _ => some na
  | _ => none

/-- Every branch binds no field and is a λ. -/
def cfBrs : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (ns, b) :: bs => ns.isEmpty && (lamName? b).isSome && cfBrs bs

/-- The condition of the rewrite; the result is the binder name of the first branch's λ. -/
def cfOk (lenv : GlobalDeclarations) (ip : InductiveId × Nat) (d : LBTerm)
    (brs : List (List BinderName × LBTerm)) : Option BinderName :=
  match d, brs with
  | .bvar _, (_, b) :: _ =>
    if decide (ip.2 = 0) && decide (indIsPropAndPars lenv ip.1 = some (false, 0)) && cfBrs brs
    then lamName? b else none
  | _, _ => none

section
variable (lenv : GlobalDeclarations)

mutual
/-- Move the λs of the branches above the case. -/
def cfT : LBTerm → LBTerm
  | .lambda na b => .lambda na (cfT b)
  | .letIn na b c => .letIn na (cfT b) (cfT c)
  | .app f a => .app (cfT f) (cfT a)
  | .construct i c as => .construct i c (cfL as)
  | .case ip d bs => match cfOk lenv ip d bs with
    | some na => .lambda na (.case ip (lbLift 1 0 (cfT d)) (cfF bs))
    | none => .case ip (cfT d) (cfB bs)
  | .proj p d => .proj p (cfT d)
  | .fix ds i => .fix (cfD ds) i
  | t => t
/-- `cfT` on argument lists. -/
def cfL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => cfT a :: cfL as
/-- `cfT` on case branches. -/
def cfB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, cfT b) :: cfB bs
/-- The branches without their λ. -/
def cfF : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, .lambda _ e) :: bs => (ns, cfT e) :: cfF bs
  | (ns, b) :: bs => (ns, cfT b) :: cfF bs
/-- `cfT` on fixpoint bodies. -/
def cfD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, cfT b, r⟩ :: cfD ds
end
end

/-- **Case/function permutation.** -/
def cfProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (mapBodies (cfT p.1) p.1, cfT p.1 p.2)

/-! ## Correctness -/

section
variable {lenv lenv' : GlobalDeclarations}

theorem cfOk_spec {ip : InductiveId × Nat} {d : LBTerm} {brs : List (List BinderName × LBTerm)}
    {na : BinderName} (h : cfOk lenv ip d brs = some na) :
    ip.2 = 0 ∧ indIsPropAndPars lenv ip.1 = some (false, 0) ∧ (∃ i, d = .bvar i) ∧
      cfBrs brs = true := by
  cases d with
  | bvar i =>
    cases brs with
    | nil => simp [cfOk] at h
    | cons br bs =>
      obtain ⟨ns, b⟩ := br
      simp only [cfOk] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨hc.1.1, hc.1.2, ⟨i, rfl⟩, hc.2⟩
      · cases h
  | _ => simp [cfOk] at h

mutual
theorem cfT_rel : ∀ t : LBTerm, PS lenv lenv' t (cfT lenv t)
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => by rw [cfT]; exact .lambda (cfT_rel b)
  | .letIn _ b c => by rw [cfT]; exact .letIn (cfT_rel b) (cfT_rel c)
  | .app f a => by rw [cfT]; exact .app (cfT_rel f) (cfT_rel a)
  | .const kn => .const kn
  | .construct _ _ as => by rw [cfT]; exact .construct (cfL_rel as)
  | .case ip d bs => by
    rw [cfT]
    split
    · rename_i na h
      obtain ⟨h1, h2, ⟨i, rfl⟩, h3⟩ := cfOk_spec h
      obtain ⟨ind, n⟩ := ip
      simp only at h1 h2
      subst h1
      exact .caseFun h2 (cfT_rel _) (cfF_rel bs h3)
    · exact .case (cfT_rel d) (cfB_rel bs)
  | .proj _ d => by rw [cfT]; exact .proj (cfT_rel d)
  | .fix ds _ => by rw [cfT]; exact .fix (cfD_rel ds)
  | .prim p => .prim p
theorem cfL_rel : ∀ as : List LBTerm, PSL lenv lenv' as (cfL lenv as)
  | [] => .nil
  | a :: as => .cons (cfT_rel a) (cfL_rel as)
theorem cfB_rel : ∀ bs : List (List BinderName × LBTerm), PSB lenv lenv' bs (cfB lenv bs)
  | [] => .nil
  | (_, b) :: bs => .cons (cfT_rel b) (cfB_rel bs)
theorem cfF_rel : ∀ bs : List (List BinderName × LBTerm), cfBrs bs = true →
    PSF lenv lenv' bs (cfF lenv bs)
  | [], _ => .nil
  | ([], .lambda _ e) :: bs, h => by
    simp only [cfBrs, Bool.and_eq_true] at h
    rw [cfF]
    exact .cons (cfT_rel e) (cfF_rel bs h.2)
  | (_ :: _, _) :: _, h => by simp [cfBrs] at h
  | ([], .box) :: _, h | ([], .bvar _) :: _, h | ([], .fvar _) :: _, h | ([], .letIn ..) :: _, h
  | ([], .app ..) :: _, h | ([], .const _) :: _, h | ([], .construct ..) :: _, h
  | ([], .case ..) :: _, h | ([], .proj ..) :: _, h | ([], .fix ..) :: _, h
  | ([], .prim _) :: _, h => by simp [cfBrs, lamName?] at h
theorem cfD_rel : ∀ ds : List (@FixDef LBTerm), PSD lenv lenv' ds (cfD lenv ds)
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (cfT_rel b) (cfD_rel ds)
end

end

theorem cfProg_env (p : GlobalDeclarations × LBTerm) : PEnv p.1 (cfProg p).1 :=
  mapBodies_env fun b => cfT_rel b

theorem cfProg_rel (p : GlobalDeclarations × LBTerm) : PS p.1 (cfProg p).1 p.2 (cfProg p).2 :=
  cfT_rel p.2

end Middle.PG
