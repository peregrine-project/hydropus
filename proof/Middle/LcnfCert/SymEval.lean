import Middle.LcnfCert.Cert

/-!
# Evaluation of λ□ terms with variables

`symE lenv D H n t` evaluates `t` as `LBEval` does, with two additions:

* a variable of `D` is a value (it stands for a closed value);
* `H` is a list of known calls `(f, as, r)`: the application of the value `f` to the values `as` has the value `r`.

It gives the recursion equations of a builtin by a run: with `H` = "`mod n (m + 1)` is `q` and `gcd q (m + 1)` is `r`", the body of
`Nat.gcd` on `m + 1` and `n` runs to `r`. The soundness is `symE_sound` (`SymSound.lean`); the equations of the builtins, which
use it, are in `NatEqs.lean`.
-/

open Lean EraseProof
open LcnfProof.KlSim (teq fsub tfind)
open NaturalModel.LBEvalFuel (decompApps caseStep projStep)

set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-- A known call: the function, its arguments and the result, all values. -/
structure Known where
  f : LBTerm
  as : List LBTerm
  r : LBTerm

/-- The arguments after `ks`, if `as` starts with them. -/
def stripArgs : List LBTerm → List LBTerm → Option (List LBTerm)
  | [], as => some as
  | _ :: _, [] => none
  | k :: ks, a :: as => if teq k a then stripArgs ks as else none

/-- The first known call that `f` applied to `as` starts with: its result and the other arguments. -/
def findKnown (f : LBTerm) (as : List LBTerm) : List Known → Option (LBTerm × List LBTerm)
  | [] => none
  | k :: H => if teq k.f f then
      match stripArgs k.as as with
      | some rest => some (k.r, rest)
      | none => findKnown f as H
    else findKnown f as H

/-- The application of the value `f` to the value `a`; nothing for a variable `f`. -/
def symApp (ev : LBTerm → Option LBTerm) (lenv : GlobalDeclarations) (f a : LBTerm) : Option LBTerm :=
  match f with
  | .box => some .box
  | .lambda _ b => ev (csubst a 0 b)
  | _ =>
    match decompApps f with
    | (.fix mfix idx, argsv) =>
      match cunfoldFix mfix idx with
      | some (narg, fn) =>
        if narg = argsv.length then ev (.app (mkApps fn argsv) a)
        else if argsv.length < narg then some (.app f a)
        else none
      | none => none
    | (.construct ind c [], args) =>
      match lookupCtor lenv ind c with
      | some (mdecl, _, cdecl) =>
        if args.length < mdecl.npars + cdecl.nargs then some (.app f a) else none
      | none => none
    | _ => none

/-- One step: `ev` evaluates a term, `ap` applies a value to values. -/
def symStep (lenv : GlobalDeclarations) (D : List FVarId) (ev : LBTerm → Option LBTerm)
    (ap : LBTerm → List LBTerm → Option LBTerm) : LBTerm → Option LBTerm
  | .box => some .box
  | .lambda na b => some (.lambda na b)
  | .fix d i => some (.fix d i)
  | .prim _ => none
  | .bvar _ => none
  | .fvar x => if D.contains x then some (.fvar x) else none
  | .construct ind c args =>
    match args with
    | [] => if (lookupCtor lenv ind c).isSome then some (.construct ind c []) else none
    | _ :: _ => none
  | .const kn => (lookupConst lenv kn).bind fun cb => cb.cst_body.bind ev
  | .letIn _ b0 b1 => (ev b0).bind fun v => ev (csubst v 0 b1)
  | .app f a =>
    match decompApps (.app f a) with
    | (h, as) => (ev h).bind fun v => (as.mapM ev).bind fun vs => ap v vs
  | .case (ind, pars) d brs => (ev d).bind fun v => caseStep ev lenv ind pars brs v
  | .proj p d => (ev d).bind fun v => projStep ev lenv p v

/-- One step of an application of a value to values. -/
def symArgs (lenv : GlobalDeclarations) (H : List Known) (ev : LBTerm → Option LBTerm)
    (ap : LBTerm → List LBTerm → Option LBTerm) (f : LBTerm) : List LBTerm → Option LBTerm
  | [] => some f
  | a :: as =>
    match findKnown f (a :: as) H with
    | some (r, rest) => ap r rest
    | none => (symApp ev lenv f a).bind fun v => ap v as

/-- The evaluator and the application, with fuel. -/
def symN (lenv : GlobalDeclarations) (D : List FVarId) (H : List Known) :
    Nat → (LBTerm → Option LBTerm) × (LBTerm → List LBTerm → Option LBTerm)
  | 0 => (fun _ => none, fun _ _ => none)
  | n + 1 =>
    let p := symN lenv D H n
    (symStep lenv D p.1 p.2, symArgs lenv H p.1 p.2)

/-- `t` with the variables `D` as values and the known calls `H` evaluates to the result. -/
def symE (lenv : GlobalDeclarations) (D : List FVarId) (H : List Known) (n : Nat) (t : LBTerm) : Option LBTerm :=
  (symN lenv D H n).1 t

/-- The run of `t` ends in `v`. -/
def symIs (lenv : GlobalDeclarations) (D : List FVarId) (H : List Known) (t v : LBTerm) : Bool :=
  match symE lenv D H 400 t with
  | some v' => teq v' v
  | none => false

end LcnfGen
