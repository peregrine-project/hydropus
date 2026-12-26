import EraseProof.Target

/-!
# The steps of a computable evaluator for λ□

The functions of this file compute the rules of the weak call-by-value evaluation of λ□
(`EraseProof.LBEval`) on applications (`appStep`), `case` (`caseStep`) and projections (`projStep`),
for the flags `defaultFlags = ⟨with_prop_case := true, with_guarded_fix := true,
with_constructor_as_block := false⟩`, the flags of MetaRocq's `erases_correct` and of the programs
`#erase` emits (constructors are applied with `app`, `construct ind c []` heads).

β, ι and the unfolding of a fixpoint substitute the evaluated values into the body (`csubst`,
`substl`), as the rules of `LBEval` do. Each function takes an evaluator `ev` for the premises of
the rules. The result `none` means that `ev` fails on a premise or that no rule applies (a stuck
term).
-/

open Lean EraseProof

namespace NaturalModel.LBEvalFuel

-- Decidable equality of kernel names and inductive identifiers: the rules `iota` and `proj` of
-- `LBEval` require the inductive of the constructor to be that of the `case`.
deriving instance DecidableEq for ModPath
deriving instance DecidableEq for Kername
deriving instance DecidableEq for InductiveId

/-- `t = mkApps h args` with `h` not an application. -/
def decompApps : LBTerm → LBTerm × List LBTerm
  | .app f a => ((decompApps f).1, (decompApps f).2 ++ [a])
  | t => (t, [])

/-- The application `f' a'` of two values: the rules `box`, `beta`, `fix`, `fixValue`, `construct`
and `appCong` of `LBEval` (for `defaultFlags`), after the premises on `f` and `a`. -/
def appStep (ev : LBTerm → Option LBTerm) (lenv : GlobalDeclarations) (f' a' : LBTerm) :
    Option LBTerm :=
  match f' with
  | .box => some .box
  | .lambda _ b => ev (csubst a' 0 b)
  | _ =>
    match decompApps f' with
    | (.fix mfix idx, argsv) =>
      match cunfoldFix mfix idx with
      | some (narg, fn) =>
        if narg = argsv.length then ev (.app (mkApps fn argsv) a')
        else if argsv.length < narg then some (.app f' a')
        else none
      | none => none
    | (.construct ind c [], args) =>
      match lookupCtor lenv ind c with
      | some (mdecl, _, cdecl) =>
        if args.length < mdecl.npars + cdecl.nargs then some (.app f' a') else none
      | none => none
    | _ =>
      if (isLambdaT f' || isFixApp f' || isBoxT f' || isConstructApp f' || isPrimApp f') = false
      then some (.app f' a') else none

/-- The `case` on the value `v`: the rules `iotaSing` and `iota`. -/
def caseStep (ev : LBTerm → Option LBTerm) (lenv : GlobalDeclarations) (ind : InductiveId)
    (pars : Nat) (brs : List (List BinderName × LBTerm)) (v : LBTerm) : Option LBTerm :=
  match v with
  | .box =>
    match indIsPropAndPars lenv ind, brs with
    | some (true, pars'), [(n, f)] =>
      if pars' = pars then ev (substl (List.replicate n.length .box) f) else none
    | _, _ => none
  | _ =>
    match decompApps v with
    | (.construct ind' c [], args) =>
      if ind' = ind then
        match ctorIsPropParsDecl lenv ind c, brs[c]? with
        | some (false, pars', cdecl), some br =>
          if pars' = pars ∧ args.length = pars + cdecl.nargs ∧ (args.drop pars).length = br.1.length
          then ev (iotaRed pars args br) else none
        | _, _ => none
      else none
    | _ => none

/-- The projection `p` of the value `v`: the rules `projProp` and `proj`. -/
def projStep (ev : LBTerm → Option LBTerm) (lenv : GlobalDeclarations) (p : ProjectionInfo)
    (v : LBTerm) : Option LBTerm :=
  match v with
  | .box =>
    match indIsPropAndPars lenv p.indType with
    | some (true, pars') => if pars' = p.paramCount then some .box else none
    | _ => none
  | _ =>
    match decompApps v with
    | (.construct ind' c [], args) =>
      if ind' = p.indType ∧ c = 0 then
        match ctorIsPropParsDecl lenv p.indType 0 with
        | some (false, pars', cdecl) =>
          if pars' = p.paramCount ∧ args.length = p.paramCount + cdecl.nargs then
            match args[p.paramCount + p.fieldIdx]? with
            | some a => ev a
            | none => none
          else none
        | _ => none
      else none
    | _ => none

/-- One step of evaluation, `ev` evaluating the premises. -/
def step (ev : LBTerm → Option LBTerm) (lenv : GlobalDeclarations) : LBTerm → Option LBTerm
  | .box => some .box
  | .lambda na b => some (.lambda na b)
  | .fix d i => some (.fix d i)
  | .prim p => some (.prim p)
  | .construct ind c args =>
    match args with
    | [] => if (lookupCtor lenv ind c).isSome then some (.construct ind c []) else none
    | _ :: _ => none
  | .bvar _ => none
  | .fvar _ => none
  | .const kn =>
    match lookupConst lenv kn with
    | some decl =>
      match decl.cst_body with
      | some body => ev body
      | none => none
    | none => none
  | .letIn _ b0 b1 =>
    match ev b0 with
    | some v => ev (csubst v 0 b1)
    | none => none
  | .app f a =>
    match ev f, ev a with
    | some f', some a' => appStep ev lenv f' a'
    | _, _ => none
  | .case (ind, pars) discr brs =>
    match ev discr with
    | some v => caseStep ev lenv ind pars brs v
    | none => none
  | .proj p discr =>
    match ev discr with
    | some v => projStep ev lenv p v
    | none => none

/-- The fuel-indexed evaluator of λ□ for `defaultFlags`. -/
def lbEvalFuel : Nat → GlobalDeclarations → LBTerm → Option LBTerm
  | 0, _, _ => none
  | n + 1, lenv, t => step (lbEvalFuel n lenv) lenv t

end NaturalModel.LBEvalFuel
