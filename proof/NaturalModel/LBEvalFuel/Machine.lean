import NaturalModel.LBEvalFuel.Basic

/-!
# An environment machine for λ□

`mev n lenv env t` evaluates `t` in the environment `env` of values for its de Bruijn indices
(`bvar i` is `env[i]`): β, ζ, ι and the unfolding of a fixpoint extend the environment instead of
substituting into the body. Values (`Val`) are closures (`lam`, `fix` with the arguments it has
received), constructor applications, `□` and primitive values. The number `n` bounds the
recursion depth. `bodiesClosedB lenv` checks that the constant bodies of `lenv` are closed.

Flags: `defaultFlags`. The rule `appCong` is not implemented: in a closed program
every evaluated head is a λ, a fixpoint, a constructor, `□` or a primitive value, so `appCong`
never applies; the machine returns `none` on a primitive in head position.
-/

open Lean EraseProof

namespace NaturalModel.LBEvalFuel

/-- Values of the machine. -/
inductive Val where
  | box : Val
  | prim : PrimVal → Val
  /-- `λ na. b` in the environment `env`. -/
  | lam : BinderName → LBTerm → List Val → Val
  /-- `fix defs idx` (bodies under `defs.length` binders, then `env`) applied to `args`. -/
  | fix : List (@FixDef LBTerm) → Nat → List Val → List Val → Val
  /-- `construct ind c []` applied to `args`. -/
  | ctor : InductiveId → Nat → List Val → Val
  deriving Inhabited

/-- The substitution of `ts` for the indices `k, k+1, …` of `b` (`substl` at depth `k`). -/
def substlAt (k : Nat) (ts : List LBTerm) (b : LBTerm) : LBTerm :=
  ts.foldl (fun b t => csubst t k b) b

/-- `substlAt` on the bodies of fixpoint definitions. -/
def substlAtD (k : Nat) (ts : List LBTerm) (ds : List (@FixDef LBTerm)) : List (@FixDef LBTerm) :=
  ds.map fun d => { d with body := substlAt k ts d.body }

mutual
/-- Read-back of a value. -/
def rb : Val → LBTerm
  | .box => .box
  | .prim p => .prim p
  | .lam na b env => .lambda na (substlAt 1 (rbL env) b)
  | .fix defs idx env args => mkApps (.fix (substlAtD defs.length (rbL env) defs) idx) (rbL args)
  | .ctor ind c args => mkApps (.construct ind c []) (rbL args)
/-- Read-back of a list of values. -/
def rbL : List Val → List LBTerm
  | [] => []
  | v :: vs => rb v :: rbL vs
end

/-- The environment of the body of `fix defs _` in `env`: `[fix defs (n-1); …; fix defs 0]`
(`fixSubst`) followed by `env`. -/
def fixEnv (defs : List (@FixDef LBTerm)) (env : List Val) : List Val :=
  (List.range defs.length).reverse.map (fun i => Val.fix defs i env []) ++ env

mutual
/-- The machine: evaluation of `t` in `env`. -/
def mev : Nat → GlobalDeclarations → List Val → LBTerm → Option Val
  | 0, _, _, _ => none
  | n + 1, lenv, env, t =>
    match t with
    | .box => some .box
    | .prim p => some (.prim p)
    | .bvar i => env[i]?
    | .fvar _ => none
    | .lambda na b => some (.lam na b env)
    | .fix defs idx => some (.fix defs idx env [])
    | .construct ind c args =>
      match args with
      | [] => if (lookupCtor lenv ind c).isSome then some (.ctor ind c []) else none
      | _ :: _ => none
    | .const kn =>
      match lookupConst lenv kn with
      | some decl =>
        match decl.cst_body with
        | some body => mev n lenv [] body
        | none => none
      | none => none
    | .letIn _ b0 b1 =>
      match mev n lenv env b0 with
      | some v0 => mev n lenv (v0 :: env) b1
      | none => none
    | .app f a =>
      match mev n lenv env f, mev n lenv env a with
      | some vf, some va => mapp n lenv vf va
      | _, _ => none
    | .case (ind, pars) discr brs =>
      match mev n lenv env discr with
      | some .box =>
        match indIsPropAndPars lenv ind, brs with
        | some (true, pars'), [(ns, f)] =>
          if pars' = pars then mev n lenv (List.replicate ns.length .box ++ env) f else none
        | _, _ => none
      | some (.ctor ind' c args) =>
        if ind' = ind then
          match ctorIsPropParsDecl lenv ind c, brs[c]? with
          | some (false, pars', cdecl), some br =>
            if pars' = pars ∧ args.length = pars + cdecl.nargs ∧
                (args.drop pars).length = br.1.length
            then mev n lenv ((args.drop pars).reverse ++ env) br.2 else none
          | _, _ => none
        else none
      | _ => none
    | .proj p discr =>
      match mev n lenv env discr with
      | some .box =>
        match indIsPropAndPars lenv p.indType with
        | some (true, pars') => if pars' = p.paramCount then some .box else none
        | _ => none
      | some (.ctor ind' c args) =>
        if ind' = p.indType ∧ c = 0 then
          match ctorIsPropParsDecl lenv p.indType 0 with
          | some (false, pars', cdecl) =>
            if pars' = p.paramCount ∧ args.length = p.paramCount + cdecl.nargs then
              args[p.paramCount + p.fieldIdx]?
            else none
          | _ => none
        else none
      | _ => none
/-- Application of the value `vf` to the value `va`. -/
def mapp : Nat → GlobalDeclarations → Val → Val → Option Val
  | 0, _, _, _ => none
  | n + 1, lenv, vf, va =>
    match vf with
    | .box => some .box
    | .lam _ b env => mev n lenv (va :: env) b
    | .fix defs idx env args =>
      match defs[idx]? with
      | some d =>
        if d.principalArgIdx = args.length then
          match mev n lenv (fixEnv defs env) d.body with
          | some vfn => (args ++ [va]).foldlM (fun v w => mapp n lenv v w) vfn
          | none => none
        else if args.length < d.principalArgIdx then some (.fix defs idx env (args ++ [va]))
        else none
      | none => none
    | .ctor ind c args =>
      match lookupCtor lenv ind c with
      | some (mdecl, _, cdecl) =>
        if args.length < mdecl.npars + cdecl.nargs then some (.ctor ind c (args ++ [va]))
        else none
      | none => none
    | .prim _ => none
end

/-- The machine run from the empty environment, read back. -/
def lbEvalM (n : Nat) (lenv : GlobalDeclarations) (t : LBTerm) : Option LBTerm :=
  (mev n lenv [] t).map rb

/-- The stored bodies are closed (decided; `BodiesClosed` in `MachineSound.lean`). -/
def bodiesClosedB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun e => match e.2 with
    | .constantDecl cb => match cb.cst_body with
      | some b => closedn 0 b
      | none => true
    | .inductiveDecl _ => true

/-- The environment machine with its preconditions checked: `none` unless the term and the
stored bodies are closed. -/
def lbEvalEnv (n : Nat) (lenv : GlobalDeclarations) (t : LBTerm) : Option LBTerm :=
  if closedn 0 t && bodiesClosedB lenv then lbEvalM n lenv t else none

end NaturalModel.LBEvalFuel
