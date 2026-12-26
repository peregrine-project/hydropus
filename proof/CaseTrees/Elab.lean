import CaseTrees.Syntax

/-!
# Elaboration of case trees into recursor terms

`«elab» E ct` (the name is quoted because `elab` is a keyword) replaces each split by a recursor application `.recr` on the split variable (the last
variable of the context). The motive is computed from the result type (`motiveFor`); the minor
premise of constructor `c` abstracts the case telescope of the recursor (fields, recursive fields,
induction hypotheses) over the elaborated branch, weakened past the induction hypotheses, which the
branch does not use. Parameters, motive and minor premises are built over the context without the
split variable and weakened into it.
-/

namespace CaseTrees

open Metalean

variable {ζ : Sigs} {ℓ : Nat}

/-- The minor premise of constructor `c` of sort `s'` over the context without the split
variable. -/
def minorFor (E : Env ζ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (M : Expr ζ ℓ n) (s' : Fin ι.nsorts) (c : Fin (ι.nctors s'))
    (b : Expr ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields)) : Expr ζ ℓ n :=
  Ctx.lam (b.wkN (ι.ctors s' c).nrecFields)
    ((E.get η).block.caseTele η ls ps (fun _ => M) s' c)

/-- The recursor term of a split of the last variable with result type `T` and branch bodies
`bs`. -/
def splitTerm (E : Env ζ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (T : Expr ζ ℓ (n + 1))
    (bs : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      Expr ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields)) : Expr ζ ℓ (n + 1) :=
  .recr η s ls l (fun p => (ps p).wk) (fun _ => (motiveFor E η s ls ps T).wk)
    (fun s' c => (minorFor E η ls ps (motiveFor E η s ls ps T) s' c (bs s' c)).wk)
    (fun i => (is i).wk) (.var (Fin.last _))

/-- Elaboration of a case tree into a Metalean term with one `.recr` per split. A split of a
non-last variable (`splitAt`) is the split of that variable at the result type `Ctx.pi T Θ`,
whose branches abstract the later variables, applied to the later variables. -/
def «elab» (E : Env ζ) : {n : Nat} → CaseTree ζ ℓ n → Expr ζ ℓ n
  | _, .leaf rhs => rhs
  | _, .split η s ls l ps is T br =>
    splitTerm E η s ls l ps is T fun s' c => «elab» E (br s' c)
  | _, .splitAt (r := r) η s ls l ps is Θ T br =>
    (splitTerm E η s ls l ps is (Ctx.pi T Θ) fun s' c =>
      Ctx.lam («elab» E (br s' c)) (Θ.substN (ctorSubst η s' c ls ps) r)).applyBound r

@[simp] theorem elab_leaf (E : Env ζ) {n : Nat} (rhs : Expr ζ ℓ n) :
    «elab» E (.leaf rhs) = rhs := rfl

end CaseTrees
