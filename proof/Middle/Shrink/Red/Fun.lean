import Middle.InstSpec.Spec
import Middle.LBoxNat.Preserve

/-!
# The local reducer whose steps do not grow the program

`red lenv`: one bottom-up pass that calls the operation of a known instance directly, so that
`(Mod.mk f).1 a b` becomes `f a b`. It takes the steps of `specAux` (`Middle/InstSpec/Spec.lean`):

* β along the λs of the source, when the argument is a `specVal`;
* a match and a projection on a constructor application of `specVal`s;
* a `let` of an instance.

Each step is taken only if its result has no more nodes than the redex (`small`). Without this
condition nested redexes `(λ x. (x, x)) (…)` grow exponentially in one pass. With it no pass grows the program:
`size_red` in `Middle/Shrink/Red/Pass.lean`.

* `redProg`: one pass on a program;
* `redIter n`: at most `n` passes, as long as the result is closed and has no binder `limbs`.
-/

open Lean EraseProof

namespace Middle.Red

open Middle (size sizeL)
open Middle.InstSpec (specVal lamCount ctorSpine substArgs zetaOK)
open Middle.LBoxNat (inv0)

/-- The step from `old` to `new` adds no node. -/
def small (old new : LBTerm) : Bool := decide (size new ≤ size old)

/-- At most `n` β steps of a λ before its arguments. -/
def betaR (lenv : GlobalDeclarations) : Nat → LBTerm → List LBTerm → LBTerm
  | _, body, [] => body
  | 0, body, a :: args => mkApps body (a :: args)
  | n + 1, .lambda na b, a :: args =>
    if specVal lenv a && small (.app (.lambda na b) a) (Middle.subst a 0 b) then
      betaR lenv n (Middle.subst a 0 b) args
    else mkApps (.lambda na b) (a :: args)
  | _ + 1, body, a :: args => mkApps body (a :: args)

/-- A match on a constructor application of `specVal`s. -/
def iotaR (lenv : GlobalDeclarations) (ip : InductiveId × Nat) (disc : LBTerm)
    (brs : List (List BinderName × LBTerm)) : LBTerm :=
  match ctorSpine disc with
  | some (_, c, cargs) =>
    match brs[c]? with
    | some br =>
      if (cargs.drop ip.2).length == br.1.length && cargs.all (specVal lenv) &&
          small (.case ip disc brs) (substArgs (cargs.drop ip.2) br.2) then
        substArgs (cargs.drop ip.2) br.2
      else .case ip disc brs
    | none => .case ip disc brs
  | none => .case ip disc brs

/-- A projection from a constructor application of `specVal`s. -/
def projR (lenv : GlobalDeclarations) (p : ProjectionInfo) (disc : LBTerm) : LBTerm :=
  match ctorSpine disc with
  | some (_, 0, cargs) =>
    match cargs[p.paramCount + p.fieldIdx]? with
    | some a => if cargs.all (specVal lenv) then a else .proj p disc
    | none => .proj p disc
  | _ => .proj p disc

/-- A `let` of an instance. -/
def zetaR (lenv : GlobalDeclarations) (na : BinderName) (v b : LBTerm) : LBTerm :=
  if zetaOK lenv v && specVal lenv v && small (.letIn na v b) (Middle.subst v 0 b) then Middle.subst v 0 b
  else .letIn na v b

mutual
/-- **One bottom-up pass**, on a term before the arguments `args`, which are reduced already. -/
def red (lenv : GlobalDeclarations) (args : List LBTerm) : LBTerm → LBTerm
  | .app f a => red lenv (red lenv .nil a :: args) f
  | .lambda na b => betaR lenv (lamCount b + 1) (.lambda na (red lenv .nil b)) args
  | .case ip d brs => mkApps (iotaR lenv ip (red lenv .nil d) (redB lenv brs)) args
  | .proj p d => mkApps (projR lenv p (red lenv .nil d)) args
  | .letIn na v b => mkApps (zetaR lenv na (red lenv .nil v) (red lenv .nil b)) args
  | .construct i c as => mkApps (.construct i c (redL lenv as)) args
  | .fix ds i => mkApps (.fix (redD lenv ds) i) args
  | .box => mkApps .box args
  | .bvar n => mkApps (.bvar n) args
  | .fvar x => mkApps (.fvar x) args
  | .const kn => mkApps (.const kn) args
  | .prim p => mkApps (.prim p) args
/-- `red` on argument lists. -/
def redL (lenv : GlobalDeclarations) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => red lenv .nil a :: redL lenv as
/-- `red` on case branches. -/
def redB (lenv : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, red lenv .nil b) :: redB lenv bs
/-- `red` on fixpoint bodies. -/
def redD (lenv : GlobalDeclarations) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, red lenv .nil b, r⟩ :: redD lenv ds
end

/-- `red` on a declaration. -/
def redDecl (lenv : GlobalDeclarations) : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl ⟨some b⟩) => (kn, .constantDecl ⟨some (red lenv .nil b)⟩)
  | d => d

/-- **One pass on a program.** -/
def redProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (p.1.map (redDecl p.1), red p.1 .nil p.2)

/-- The nodes of a declaration. -/
def declSize (d : Kername × GlobalDecl) : Nat :=
  match d.2 with
  | .constantDecl ⟨some b⟩ => size b
  | _ => 0

/-- The nodes of a program. -/
def progSize (p : GlobalDeclarations × LBTerm) : Nat := size p.2 + (p.1.map declSize).sum

/-- **At most `n` passes**, as long as the result passes `inv0`. -/
def redIter : Nat → GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm
  | 0, p => p
  | n + 1, p => if inv0 (redProg p) then redIter n (redProg p) else p

end Middle.Red
