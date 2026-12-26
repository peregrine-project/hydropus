import Middle.Shrink.Subst
import LcnfProof.PassB.Check

/-!
# Instance specialisation (Peregrine's `EInstanceSpecialize`)

A port of peregrine-tool `theories/erasure/EInstanceSpecialize.v` (the definitions up to
`specialize_instances_program`) to the shipping λ□ AST `LBTerm`. The names after `Reference:` are
Peregrine's. Deviations:

* the local reducer `specAux` (`spec_aux`): β (`Middle.subst`, the substitution with lifting), ι
  on a constructor application `mkApps (.construct i c []) cargs` (D1: no block constructors on the
  route) and the projection of a constructor application (D4: the route keeps `.proj`); each of β,
  ι, the projection and ζ fires only when what it substitutes or drops is a `specVal` (a value, a
  variable, a constant without a body, or a constructor application of such terms), so that the
  reducer removes no diverging evaluation of the source (λ□'s evaluation is strict; Peregrine
  contracts with arbitrary arguments);
* `dictValue` (`dict_value`): a closed saturated constructor application of a
  single-constructor inductive, or a constant whose body is one;
* `specBody` (`spec_body`): a fixpoint-bodied constant is unfolded once only when the principal
  argument index of the fixpoint is `0` (D2: guarded fixpoints);
* `specName` (`spec_name`): suffix `_spec<i>`;
* ζ for a let-bound dictionary (D5): on the route the shrinking turns the β-redex
  `(λ self. proj self) d` that Peregrine's `betared` substitutes into `let self := d in proj self`;
  the reducer substitutes a let-bound closed saturated application of a record constructor
  (`zetaOK`), the let analogue of its β step. It reads the environment for that test
  (`specAux lenv`).

The functions on subterms are written as mutual definitions with list helpers (`…L` on
arguments, `…B` on branches, `…D` on fixpoint bodies), as `csubst` in `EraseProof/Target.lean`,
in place of Peregrine's higher-order `spec_map_subterms`.
-/

open Lean EraseProof

namespace Middle.InstSpec

open LcnfProof.PassB (tEq tEqL)

/-! ## Constructor applications -/

/-- `t = mkApps (.construct i c []) as`: the constructor, its index and its arguments. -/
def ctorSpine : LBTerm → Option (InductiveId × Nat × List LBTerm)
  | .construct i c [] => some (i, c, [])
  | .app f a => (ctorSpine f).map fun (i, c, as) => (i, c, as ++ [a])
  | _ => none

/-- The parallel substitution of `args` for the binders of a branch body (the first argument for
the outermost binder), each lifted by the binders it crosses: `subst (List.rev args) 0 b` of
MetaRocq. -/
def substArgs : List LBTerm → LBTerm → LBTerm
  | [], b => b
  | a :: as, b => substArgs as (Middle.subst a as.length b)

/-- `ind` is an inductive with one constructor (the shape of a dictionary). Reference:
`is_record_ind`. -/
def isRecordInd (lenv : GlobalDeclarations) (ind : InductiveId) : Bool :=
  match lookupInd lenv ind with
  | some (_, oib) => oib.ctors.length == 1
  | none => false

/-- `t` is a closed saturated application of the constructor of a single-constructor inductive
(D1). -/
def isDictCtor (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  match ctorSpine t with
  | some (ind, c, args) =>
    isRecordInd lenv ind && closedn 0 t &&
      match lookupCtor lenv ind c with
      | some (mib, _, cb) => args.length == mib.npars + cb.nargs
      | none => false
  | none => false

/-- The let-bound terms that the reducer substitutes (D5): closed saturated applications of a record
constructor. -/
def zetaOK (lenv : GlobalDeclarations) (v : LBTerm) : Bool := isDictCtor lenv v

/-! ## The local reducer (`spec_beta`, `spec_aux`, `specialize_instances`) -/

mutual
/-- **The terms the local reducer substitutes or drops**: `□`, a λ, a fixpoint, a
primitive, a nullary constructor, a bound variable (bound to a value under λ□'s strict
evaluation), a constant declared without a body in `lenv`, and a
constructor application whose arguments are such terms. Evaluating such a term (with values for
its variables) unfolds no constant's body and applies no function or fixpoint, so substituting or
dropping it removes no diverging evaluation of the source. -/
def specVal (lenv : GlobalDeclarations) : LBTerm → Bool
  | .box | .lambda .. | .fix .. | .prim _ | .bvar _ | .construct _ _ [] => true
  | .const kn => match lookupConst lenv kn with
    | some ⟨none⟩ => true
    | _ => false
  | .app f a => specValSpine lenv f && specVal lenv a
  | _ => false
/-- `t = mkApps (.construct i c []) as` with every element of `as` a `specVal`. -/
def specValSpine (lenv : GlobalDeclarations) : LBTerm → Bool
  | .construct _ _ [] => true
  | .app f a => specValSpine lenv f && specVal lenv a
  | _ => false
end

/-- Apply an already reduced `body` to already reduced `args`, firing β as far as `body` is a
λ and the argument a `specVal` (β with any other argument is left to the value-only
rounds after the specialisation, which turn it into a `let`). Reference: `spec_beta`. -/
def specBeta (lenv : GlobalDeclarations) : LBTerm → List LBTerm → LBTerm
  | body, [] => body
  | .lambda na b, a :: args =>
    if specVal lenv a then specBeta lenv (Middle.subst a 0 b) args
    else mkApps (.lambda na b) (a :: args)
  | body, a :: args => mkApps body (a :: args)

/-- The number of leading λs of a term. -/
def lamCount : LBTerm → Nat
  | .lambda _ b => lamCount b + 1
  | _ => 0

/-- `specBeta` firing at most `n` β steps: the local reducer contracts a chain of
arguments only along the λs that its source term has, not along a λ that the reduction of the body
or a substitution creates; such a redex is left to the value-only rounds after the specialisation
(`specVIter 3`), as a redex whose argument is not a `specVal`. -/
def specBetaN (lenv : GlobalDeclarations) : Nat → LBTerm → List LBTerm → LBTerm
  | _, body, [] => body
  | 0, body, a :: args => mkApps body (a :: args)
  | n + 1, .lambda na b, a :: args =>
    if specVal lenv a then specBetaN lenv n (Middle.subst a 0 b) args
    else mkApps (.lambda na b) (a :: args)
  | _ + 1, body, a :: args => mkApps body (a :: args)

/-- ι on a reduced scrutinee: the branch of the constructor with its arguments substituted, when
the scrutinee is a constructor application and the branch binds as many variables as the
constructor has arguments after the parameters, and every argument of the constructor is a
`specVal`. -/
def iotaStep (lenv : GlobalDeclarations) (ind : InductiveId) (npar : Nat) (disc : LBTerm)
    (brs : List (List BinderName × LBTerm)) : LBTerm :=
  match ctorSpine disc with
  | some (_, c, cargs) =>
    match brs[c]? with
    | some br =>
      if (cargs.drop npar).length == br.1.length && cargs.all (specVal lenv) then
        substArgs (cargs.drop npar) br.2
      else .case (ind, npar) disc brs
    | none => .case (ind, npar) disc brs
  | none => .case (ind, npar) disc brs

/-- The projection of a reduced constructor application whose arguments are `specVal`s: the field
(D4; restricted to `specVal` arguments). -/
def projStep (lenv : GlobalDeclarations) (p : ProjectionInfo) (disc : LBTerm) : LBTerm :=
  match ctorSpine disc with
  | some (_, 0, cargs) =>
    match cargs[p.paramCount + p.fieldIdx]? with
    | some a => if cargs.all (specVal lenv) then a else .proj p disc
    | none => .proj p disc
  | _ => .proj p disc

/-- ζ on a reduced let: the body with the bound term substituted when `zetaOK` (D5) and the bound
term a `specVal`. -/
def zetaStep (lenv : GlobalDeclarations) (na : BinderName) (v b : LBTerm) : LBTerm :=
  if zetaOK lenv v && specVal lenv v then Middle.subst v 0 b else .letIn na v b

mutual
/-- Bottom-up single pass: children first, then one head β (through the collected spine, along the
λs of the source, `specBetaN`), ι, or ζ of a dictionary. Reference: `spec_aux`. -/
def specAux (lenv : GlobalDeclarations) (args : List LBTerm) : LBTerm → LBTerm
  | .app hd arg => specAux lenv (specAux lenv [] arg :: args) hd
  | .lambda na body => specBetaN lenv (lamCount body + 1) (.lambda na (specAux lenv [] body)) args
  | .case (ind, npar) disc brs =>
    mkApps (iotaStep lenv ind npar (specAux lenv [] disc) (specAuxB lenv brs)) args
  | .proj p disc => mkApps (projStep lenv p (specAux lenv [] disc)) args
  | .letIn na v b => mkApps (zetaStep lenv na (specAux lenv [] v) (specAux lenv [] b)) args
  | .construct i c as => mkApps (.construct i c (specAuxL lenv as)) args
  | .fix ds i => mkApps (.fix (specAuxD lenv ds) i) args
  | .box => mkApps .box args
  | .bvar n => mkApps (.bvar n) args
  | .fvar x => mkApps (.fvar x) args
  | .const kn => mkApps (.const kn) args
  | .prim p => mkApps (.prim p) args
/-- `specAux []` on argument lists. -/
def specAuxL (lenv : GlobalDeclarations) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => specAux lenv [] a :: specAuxL lenv as
/-- `specAux []` on case branches. -/
def specAuxB (lenv : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, specAux lenv [] b) :: specAuxB lenv bs
/-- `specAux []` on fixpoint bodies. -/
def specAuxD (lenv : GlobalDeclarations) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, specAux lenv [] b, r⟩ :: specAuxD lenv ds
end

/-- Reference: `specialize_instances`. -/
def specializeInstances (lenv : GlobalDeclarations) : LBTerm → LBTerm := specAux lenv []

/-! ## The cloning driver -/

/-- A specialisation key: the callee and the dictionaries (with the erased arguments before
them). Reference: `dkey`. -/
abbrev DKey := Kername × List LBTerm

/-- Reference: `eqb_key`. -/
def eqbKey (k₁ k₂ : DKey) : Bool := k₁.1 == k₂.1 && tEqL k₁.2 k₂.2

/-- The `i`-th candidate name for a specialisation of `nm`. Reference: `spec_name`. -/
def specName (nm : Kername) (i : Nat) : Kername := { nm with id := nm.id ++ "_spec" ++ toString i }

/-- `lookup_env Σ c` is `none`. -/
def undeclared (lenv : GlobalDeclarations) (c : Kername) : Bool :=
  (lenv.find? (·.1 == c)).isNone

/-- The first candidate from index `i` on that is declared neither in `lenv` nor for an earlier
specialisation. Reference: `fresh_from`. -/
def freshFrom (lenv : GlobalDeclarations) (seen : List (DKey × Kername)) (nm : Kername) :
    Nat → Nat → Option Kername
  | 0, _ => none
  | fuel + 1, i =>
    let c := specName nm i
    if undeclared lenv c then
      if seen.any (fun p => p.2 == c) then freshFrom lenv seen nm fuel (i + 1) else some c
    else freshFrom lenv seen nm fuel (i + 1)

/-- Reference: `fresh_name`. -/
def freshName (lenv : GlobalDeclarations) (seen : List (DKey × Kername)) (nm : Kername) :
    Option Kername :=
  freshFrom lenv seen nm (lenv.length + seen.length + 1) seen.length

/-- A statically known dictionary value: the constructor application itself, or the body of a
constant whose body is one. Reference: `dict_value`. -/
def dictValue (lenv : GlobalDeclarations) (t : LBTerm) : Option LBTerm :=
  match t with
  | .const c =>
    match lookupConst lenv c with
    | some cb => match cb.cst_body with
      | some b => if isDictCtor lenv b then some b else none
      | none => none
    | none => none
  | t => if isDictCtor lenv t then some t else none

/-- An element of a specialisation prefix: an erased argument or a dictionary; the Boolean says
whether it is a dictionary. Reference: `prefix_elt`. -/
def prefixElt (lenv : GlobalDeclarations) (t : LBTerm) : Option (Bool × LBTerm) :=
  match dictValue lenv t with
  | some d => some (true, d)
  | none => match t with
    | .box => some (false, .box)
    | _ => none

/-- The leading prefix of erased arguments and dictionaries (resolved), the rest of the spine,
and whether the prefix holds a dictionary. Reference: `split_dicts`. -/
def splitDicts (lenv : GlobalDeclarations) : List LBTerm → Bool × List LBTerm × List LBTerm
  | [] => (false, [], [])
  | a :: rest =>
    match prefixElt lenv a with
    | some (isd, v) =>
      let r := splitDicts lenv rest
      (isd || r.1, v :: r.2.1, r.2.2)
    | none => (false, [], a :: rest)

/-- Reference: `callee_body`. -/
def calleeBody (lenv : GlobalDeclarations) (nm : Kername) : Option LBTerm :=
  match lookupConst lenv nm with
  | some cb => cb.cst_body
  | none => none

/-- The body of a specialised copy: the dictionaries substituted into the callee's body (a
fixpoint of principal argument `0` unfolded once first, D2), then the local reducer. Reference:
`spec_body`. -/
def specBody (lenv : GlobalDeclarations) (b : LBTerm) (dicts : List LBTerm) : LBTerm :=
  match b with
  | .fix mfix idx =>
    match cunfoldFix mfix idx with
    | some (0, fn) => specializeInstances lenv (specBeta lenv fn dicts)
    | _ => specializeInstances lenv (mkApps b dicts)
  | _ => specializeInstances lenv (specBeta lenv b dicts)

/-- The key of a specialisable call `nm @ spine`, with the rest of the spine. Reference:
`mk_key`. -/
def mkKey (lenv : GlobalDeclarations) (nm : Kername) (spine : List LBTerm) :
    Option (DKey × List LBTerm) :=
  match calleeBody lenv nm with
  | some _ =>
    let r := splitDicts lenv spine
    if r.1 then some ((nm, r.2.1), r.2.2) else none
  | none => none

mutual
/-- Every specialisation key of a term (spine accumulated at the head, as `specAux`).
Reference: `collect_keys`. -/
def collectKeys (lenv : GlobalDeclarations) (spine : List LBTerm) : LBTerm → List DKey
  | .app hd arg => collectKeys lenv [] arg ++ collectKeys lenv (arg :: spine) hd
  | .const nm => match mkKey lenv nm spine with
    | some (k, _) => [k]
    | none => []
  | .lambda _ b => collectKeys lenv [] b
  | .letIn _ v b => collectKeys lenv [] v ++ collectKeys lenv [] b
  | .case _ d brs => collectKeys lenv [] d ++ collectKeysB lenv brs
  | .proj _ c => collectKeys lenv [] c
  | .fix ds _ => collectKeysD lenv ds
  | .construct _ _ as => collectKeysL lenv as
  | _ => []
/-- `collectKeys` on argument lists. -/
def collectKeysL (lenv : GlobalDeclarations) : List LBTerm → List DKey
  | [] => []
  | a :: as => collectKeys lenv [] a ++ collectKeysL lenv as
/-- `collectKeys` on case branches. -/
def collectKeysB (lenv : GlobalDeclarations) : List (List BinderName × LBTerm) → List DKey
  | [] => []
  | (_, b) :: bs => collectKeys lenv [] b ++ collectKeysB lenv bs
/-- `collectKeys` on fixpoint bodies. -/
def collectKeysD (lenv : GlobalDeclarations) : List (@FixDef LBTerm) → List DKey
  | [] => []
  | ⟨_, b, _⟩ :: ds => collectKeys lenv [] b ++ collectKeysD lenv ds
end

/-- Reference: `lookup_spec`. -/
def lookupSpec (seen : List (DKey × Kername)) (k : DKey) : Option Kername :=
  (seen.find? (fun p => eqbKey p.1 k)).map (·.2)

mutual
/-- Redirect the specialisable calls to their copies (the memo table `seen` fixed).
Reference: `redirect`. -/
def redirect (lenv : GlobalDeclarations) (seen : List (DKey × Kername)) (spine : List LBTerm) :
    LBTerm → LBTerm
  | .app hd arg => redirect lenv seen (redirect lenv seen [] arg :: spine) hd
  | .const nm =>
    match mkKey lenv nm spine with
    | some (k, rest) =>
      match lookupSpec seen k with
      | some fn => mkApps (.const fn) rest
      | none => mkApps (.const nm) spine
    | none => mkApps (.const nm) spine
  | .lambda na b => mkApps (.lambda na (redirect lenv seen [] b)) spine
  | .letIn na v b => mkApps (.letIn na (redirect lenv seen [] v) (redirect lenv seen [] b)) spine
  | .case ip d brs => mkApps (.case ip (redirect lenv seen [] d) (redirectB lenv seen brs)) spine
  | .proj p c => mkApps (.proj p (redirect lenv seen [] c)) spine
  | .fix ds i => mkApps (.fix (redirectD lenv seen ds) i) spine
  | .construct i c as => mkApps (.construct i c (redirectL lenv seen as)) spine
  | .box => mkApps .box spine
  | .bvar n => mkApps (.bvar n) spine
  | .fvar x => mkApps (.fvar x) spine
  | .prim p => mkApps (.prim p) spine
/-- `redirect []` on argument lists. -/
def redirectL (lenv : GlobalDeclarations) (seen : List (DKey × Kername)) :
    List LBTerm → List LBTerm
  | [] => []
  | a :: as => redirect lenv seen [] a :: redirectL lenv seen as
/-- `redirect []` on case branches. -/
def redirectB (lenv : GlobalDeclarations) (seen : List (DKey × Kername)) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, redirect lenv seen [] b) :: redirectB lenv seen bs
/-- `redirect []` on fixpoint bodies. -/
def redirectD (lenv : GlobalDeclarations) (seen : List (DKey × Kername)) :
    List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, redirect lenv seen [] b, r⟩ :: redirectD lenv seen ds
end

/-- Reference: `specialize_fuel`. -/
def specializeFuel : Nat := 1000

/-- The memo table, the output environment built so far (newest first), the remaining budget.
Reference: `spec_state`. -/
abbrev SpecState := (List (DKey × Kername) × GlobalDeclarations) × Nat

/-- Generate the specialisation of `k` after those its body needs (depth first) and put it on
top of the output environment; the state is unchanged when `k` is already specialised or on the
stack, has no body, or when budget, depth or name search run out. Reference: `spec_key`. -/
def specKey (lenv : GlobalDeclarations) : Nat → List DKey → SpecState → DKey → SpecState
  | 0, _, st, _ => st
  | fuel + 1, stack, st, k =>
    match st with
    | ((seen, env), budget) =>
      match budget with
      | 0 => st
      | budget' + 1 =>
        if seen.any (fun p => eqbKey p.1 k) || stack.any (eqbKey k) then st
        else
          match calleeBody lenv k.1 with
          | none => st
          | some b =>
            let body := specBody lenv b k.2
            let st' := (collectKeys lenv [] body).foldl (specKey lenv fuel (k :: stack))
              ((seen, env), budget')
            match freshName lenv st'.1.1 k.1 with
            | none => st'
            | some fn =>
              let body' := specializeInstances lenv (redirect lenv st'.1.1 [] body)
              (((k, fn) :: st'.1.1, (fn, .constantDecl ⟨some body'⟩) :: st'.1.2), st'.2)

/-- The specialisations that `keys` need, with a fresh budget. Reference: `spec_keys`. -/
def specKeys (lenv : GlobalDeclarations) (keys : List DKey) (seen : List (DKey × Kername))
    (env : GlobalDeclarations) : List (DKey × Kername) × GlobalDeclarations :=
  (keys.foldl (specKey lenv specializeFuel []) ((seen, env), specializeFuel)).1

/-- Reference: `body_keys`. -/
def bodyKeys (lenv : GlobalDeclarations) : GlobalDecl → List DKey
  | .constantDecl cb => match cb.cst_body with
    | some b => collectKeys lenv [] b
    | none => []
  | .inductiveDecl _ => []

/-- Reference: `red_decl`. -/
def redDecl (lenv : GlobalDeclarations) (seen : List (DKey × Kername)) : GlobalDecl → GlobalDecl
  | .constantDecl cb =>
    .constantDecl ⟨cb.cst_body.map fun b => specializeInstances lenv (redirect lenv seen [] b)⟩
  | d => d

/-- One declaration of the input, given the output for the older ones: the specialisations its
body needs go right below it. Reference: `drive_decl`. -/
def driveDecl (lenv : GlobalDeclarations) (kd : Kername × GlobalDecl)
    (acc : List (DKey × Kername) × GlobalDeclarations) :
    List (DKey × Kername) × GlobalDeclarations :=
  let r := specKeys lenv (bodyKeys lenv kd.2) acc.1 acc.2
  (r.1, (kd.1, redDecl lenv r.1 kd.2) :: r.2)

/-- The whole-program driver: the declarations oldest first, then the specialisations of the
main term on top; bodies and the main term redirected and reduced. Reference: `drive_env`. -/
def driveEnv (lenv : GlobalDeclarations) (main : LBTerm) : GlobalDeclarations × LBTerm :=
  let acc := lenv.foldr (driveDecl lenv) ([], [])
  let r := specKeys lenv (collectKeys lenv [] main) acc.1 acc.2
  (r.2, specializeInstances lenv (redirect lenv r.1 [] main))

/-- **Instance specialisation.** Reference: `specialize_instances_program`. -/
def specializeInstancesProgram (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  driveEnv p.1 p.2

end Middle.InstSpec

namespace Middle.InstSpec

/-! ## Rounds of the local reducer -/

/-- The local reducer on every constant body and on the main term. -/
def reduceProgram (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (p.1.map fun (kn, d) => (kn, match d with
    | .constantDecl cb => .constantDecl ⟨cb.cst_body.map (specializeInstances p.1)⟩
    | d => d), specializeInstances p.1 p.2)

/-- `n` rounds of `reduceProgram`. -/
def reduceRounds : Nat → GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm
  | 0, p => p
  | n + 1, p => reduceRounds n (reduceProgram p)

/-- **The route's stage**: instance specialisation followed by `n` rounds of the local reducer
(each round reduces what the substitutions of the previous one exposed). -/
def specProgram (n : Nat) (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  reduceRounds n (specializeInstancesProgram p)

end Middle.InstSpec
