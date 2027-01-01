import Middle.Peregrine.AppLet
import LcnfProof.PassBN.Sat

/-!
# Common subexpression elimination at application arguments (Peregrine's `ECommonSubexpr`)

`cseProg (lenv, t)`: top-down, an application `f a` whose argument `a` is a computation (an
application, a `case`, a `let` or a projection) that also occurs in `f` becomes
`let x := b in F x`, where `F` is `f` with the occurrences of `a` replaced by `x` (`absT`) and `b`
is `a` rewritten; the replacement is made only when `F[a/x]` is `f` (`tEq`, Boolean) and `f a` is not a primitive that
waits for further arguments (`spineNeed`). The argument
is evaluated once instead of at each occurrence. The constant bodies are rewritten in place. The
rewrite is the rule `cseArg` of the relation `PSS` (`Middle/LBoxNat/PSS.lean`); the occurrences of
`a` in `f` are related by the rule `cseVal`.

Peregrine's pass binds any closed subterm with at least two occurrences in evaluated positions;
here the binding is placed at an application whose argument is the subterm (an evaluated position,
which the forward simulation reads directly), and the subterm need not be closed.
-/

open Lean EraseProof

namespace Middle.PG

open LcnfProof.PassB (tEq tEq_sound)

/-- A subterm worth sharing: a computation. -/
def cseWorth : LBTerm → Bool
  | .app .. | .case .. | .letIn .. | .proj .. => true
  | _ => false

mutual
/-- The occurrences of `a` (lifted by the binders crossed) as the index `j`; the other loose
indices from `j` on are raised by one. -/
def absT (a : LBTerm) (j : Nat) (t : LBTerm) : LBTerm :=
  if tEq t (lbLift j 0 a) then .bvar j else
  match t with
  | .bvar i => if j ≤ i then .bvar (i + 1) else .bvar i
  | .lambda na b => .lambda na (absT a (j + 1) b)
  | .letIn na b c => .letIn na (absT a j b) (absT a (j + 1) c)
  | .app f x => .app (absT a j f) (absT a j x)
  | .construct i c as => .construct i c (absL a j as)
  | .case ip d bs => .case ip (absT a j d) (absB a j bs)
  | .proj p d => .proj p (absT a j d)
  | .fix ds i => .fix (absD a (j + ds.length) ds) i
  | t => t
/-- `absT` on argument lists. -/
def absL (a : LBTerm) (j : Nat) : List LBTerm → List LBTerm
  | [] => []
  | x :: xs => absT a j x :: absL a j xs
/-- `absT` on case branches. -/
def absB (a : LBTerm) (j : Nat) : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, absT a (j + ns.length) b) :: absB a j bs
/-- `absT` on fixpoint bodies. -/
def absD (a : LBTerm) (j : Nat) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, absT a j b, r⟩ :: absD a j ds
end

/-- `a` occurs in `f` (lifted by the binders crossed). -/
def occursIn (a f : LBTerm) : Bool := !tEq (absT a 0 f) (lbLift 1 0 f)

/-- The number of arguments that the primitive at the head of the application spine `f` still takes
(`0` when the head is no primitive). -/
def spineNeed : LBTerm → Nat
  | .const c => LcnfProof.PassB.N.axAr c
  | .app f _ => spineNeed f - 1
  | .box | .bvar _ | .fvar _ | .prim _ | .lambda _ _ | .letIn _ _ _ | .construct _ _ _
  | .case _ _ _ | .proj _ _ | .fix _ _ => 0

/-- The abstraction of `a` in `f`, when the sharing applies. A primitive that takes more arguments
than `f a` gives is left alone: the `let` would separate it from them. -/
def cseAbs? (f a : LBTerm) : Option LBTerm :=
  if (cseWorth a && occursIn a f) && decide (spineNeed f ≤ 1) then
    let F := absT a 0 f
    if tEq (subst a 0 F) f then some F else none
  else none

mutual
/-- Share the arguments of applications with their occurrences in the function. -/
def cseT : LBTerm → LBTerm
  | .lambda na b => .lambda na (cseT b)
  | .letIn na b c => .letIn na (cseT b) (cseT c)
  | .app f a => match cseAbs? f a with
    | some F => .letIn .anon (cseT a) (.app F (.bvar 0))
    | none => .app (cseT f) (cseT a)
  | .construct i c as => .construct i c (cseL as)
  | .case ip d bs => .case ip (cseT d) (cseB bs)
  | .proj p d => .proj p (cseT d)
  | .fix ds i => .fix (cseD ds) i
  | t => t
/-- `cseT` on argument lists. -/
def cseL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => cseT a :: cseL as
/-- `cseT` on case branches. -/
def cseB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, cseT b) :: cseB bs
/-- `cseT` on fixpoint bodies. -/
def cseD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, cseT b, r⟩ :: cseD ds
end

/-- **Common subexpressions at application arguments shared.** -/
def cseProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (mapBodies cseT p.1, cseT p.2)

/-! ## Correctness -/

section
variable {lenv lenv' : GlobalDeclarations}

theorem cseAbs?_spec {f a F : LBTerm} (h : cseAbs? f a = some F) : f = subst a 0 F := by
  unfold cseAbs? at h
  split at h
  · simp only at h
    split at h
    · rename_i he
      cases h
      exact (tEq_sound _ _ he).symm
    · cases h
  · cases h

mutual
theorem cseT_rel : ∀ t : LBTerm, PS lenv lenv' t (cseT t)
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => by rw [cseT]; exact .lambda (cseT_rel b)
  | .letIn _ b c => by rw [cseT]; exact .letIn (cseT_rel b) (cseT_rel c)
  | .app f a => by
    rw [cseT]
    split
    · rename_i F h
      have e := cseAbs?_spec h
      rw [e]
      exact .cseArg (PS.refl F) (cseT_rel a)
    · exact .app (cseT_rel f) (cseT_rel a)
  | .const kn => .const kn
  | .construct _ _ as => by rw [cseT]; exact .construct (cseL_rel as)
  | .case _ d bs => by rw [cseT]; exact .case (cseT_rel d) (cseB_rel bs)
  | .proj _ d => by rw [cseT]; exact .proj (cseT_rel d)
  | .fix ds _ => by rw [cseT]; exact .fix (cseD_rel ds)
  | .prim p => .prim p
theorem cseL_rel : ∀ as : List LBTerm, PSL lenv lenv' as (cseL as)
  | [] => .nil
  | a :: as => .cons (cseT_rel a) (cseL_rel as)
theorem cseB_rel : ∀ bs : List (List BinderName × LBTerm), PSB lenv lenv' bs (cseB bs)
  | [] => .nil
  | (_, b) :: bs => .cons (cseT_rel b) (cseB_rel bs)
theorem cseD_rel : ∀ ds : List (@FixDef LBTerm), PSD lenv lenv' ds (cseD ds)
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (cseT_rel b) (cseD_rel ds)
end

end

theorem cseProg_env (p : GlobalDeclarations × LBTerm) : PEnv p.1 (cseProg p).1 :=
  mapBodies_env fun b => cseT_rel b

theorem cseProg_rel (p : GlobalDeclarations × LBTerm) : PS p.1 (cseProg p).1 p.2 (cseProg p).2 :=
  cseT_rel p.2

end Middle.PG
