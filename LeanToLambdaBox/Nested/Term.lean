import LeanToLambdaBox.Nested.Elim

/-!
# σ on terms

The block translation `elimBlock` turns a nested block into a mutual block
`T₁ … Tₙ, Aux₁ … Aux_k`. Code outside the block still uses the container at the nested
occurrences (`List Rose`, `@List.cons Rose h t`, `List.casesOn`, `@List.rec Rose …`). The term
pass `tsig` replaces them. Here `Aux` is the auxiliary type of the occurrence:

* a nested occurrence `J.{us} Ds[As] is` (a key `J Ds` of the nest map, its parameters
  instantiated at `As`) becomes `Aux.{us} As is` (`ruleType`);
* a constructor application `@J.c.{us} Ds[As] as` becomes `@Aux.c.{us} As as` (`ruleCtor`);
* a container recursor `@J.rec.{v, us} Ds[As] Ms ms rest` becomes the recursor of `Aux` with the
  motives of the other types of the mutual block padded by `fun … => PUnit.{v}`, their minors by
  `fun … => PUnit.unit.{v}`, and each own minor `m` by `fun fs ihs => m fs ihs'` where `ihs'` are
  the induction hypotheses on fields whose type is in the container's copy group (`ruleRec`,
  `padRec`); the application `m fs ihs'` is β-reduced as far as `m` is a λ;
* a restored auxiliary recursor name `T.rec_i` becomes the auxiliary recursor `Aux_i.rec`
  (`ruleRecName`, as in the block translation's `sigmaNode`);
* a definition `c` of the closure applied to type arguments that make an instance of a nested
  occurrence (`List.length Rose`) becomes a clone `c'.{us, ws} As rest` (`ruleClone`), whose body is
  σ of `c`'s body at the abstracted type arguments (`Clone.lean`); `J.casesOn` at a key is cloned
  under the name `Aux.casesOn`.

The parameters `As` of a nested occurrence are found by first-order matching (`matchX`) of the
key, whose loose indices are the block's parameters, against the term. `tsigF` is defined with
fuel: every recursive call is on a subterm whose `xsize` is smaller than the term, so the fuel
`xsize e` used by `tsig` never runs out (stated, not proved; the residual check `SpecClosed`
of `Clone.lean` would detect an unchanged occurrence).
-/

namespace LeanToLambdaBox.Nested

open Lean (Name)

/-! ## Declarations of a closure in export syntax -/

/-- The kind of a declaration, with the inductive data where there is any. -/
inductive XKind where
  | defn
  | thm
  | opaq
  | ax
  | quot (k : Metalean.Export.QuotKind)
  | induct (v : XInd)
  | ctor (v : XCtor)
  | recursor (v : XRec)
deriving DecidableEq, Repr, Inhabited

/-- A declaration of the program's closure: the counterpart of `Lean.ConstantInfo` over the
export syntax. -/
structure XConst where
  name : Name
  levelParams : List Name
  type : X
  value? : Option X
  kind : XKind
deriving DecidableEq, Repr, Inhabited

/-! ## Size, β -/

/-- Number of nodes (indices not counted, so `lowerB` and `liftB` preserve it). -/
def xsize : X → Nat
  | .app f a => xsize f + xsize a + 1
  | .lam t b => xsize t + xsize b + 1
  | .forallE t b => xsize t + xsize b + 1
  | .letE t v b => xsize t + xsize v + xsize b + 1
  | .proj _ _ e => xsize e + 1
  | _ => 1

/-- Every loose index is `< k`. -/
def looseBelow : Nat → X → Bool
  | k, .bvar i => decide (i < k)
  | k, .app f a => looseBelow k f && looseBelow k a
  | k, .lam t b => looseBelow k t && looseBelow (k + 1) b
  | k, .forallE t b => looseBelow k t && looseBelow (k + 1) b
  | k, .letE t v b => looseBelow k t && looseBelow k v && looseBelow (k + 1) b
  | k, .proj _ _ e => looseBelow k e
  | _, _ => true

/-- A closed term. -/
abbrev Closed (e : X) : Prop := looseBelow 0 e = true

/-- `f vs`, β-reduced as long as `f` is a λ. -/
def betaApps : X → List X → X
  | .lam _ b, v :: vs => betaApps (substTop 1 [v] 0 b) vs
  | f, vs => mkApps f vs

/-- Replace the `∀`-telescope of a type by a `λ`-telescope with the given body (at the depth of
the telescope). -/
def lamsOfPis (body : X) : X → X
  | .forallE t b => .lam t (lamsOfPis body b)
  | _ => body

/-- `λ doms, body`. -/
def mkLams (doms : List X) (body : X) : X := doms.foldr (fun t b => .lam t b) body

/-- Strip `n` leading `λ`s and substitute `Ds` (the counterpart of `instPi` on values). -/
def instLam : Nat → List X → X → Option X
  | n, Ds, e => (peel n e).map fun body => substTop n Ds 0 body
where
  peel : Nat → X → Option X
    | 0, e => some e
    | n + 1, .lam _ b => peel n b
    | _ + 1, _ => none

/-! ## First-order matching of keys -/

/-- A partial assignment of the block's parameters (by position, outermost first) and level
parameters. -/
structure Subst where
  ts : List (Option X)
  ls : List (Option XLevel)
deriving DecidableEq, Repr

/-- Assign position `i`, or check agreement with the assigned value. -/
def setOpt {α : Type} [DecidableEq α] (xs : List (Option α)) (i : Nat) (v : α) :
    Option (List (Option α)) :=
  match xs[i]? with
  | some none => some (xs.set i (some v))
  | some (some w) => if w = v then some xs else none
  | none => none

/-- Match a level pattern (the block's level parameters `lps` are the variables). -/
def matchL (lps : List Name) : XLevel → XLevel → List (Option XLevel) → Option (List (Option XLevel))
  | .param n, l, s => match lps.idxOf? n with
    | some i => setOpt s i l
    | none => if l = .param n then some s else none
  | .zero, .zero, s => some s
  | .succ p, .succ l, s => matchL lps p l s
  | .max p q, .max l m, s => (matchL lps p l s).bind (matchL lps q m)
  | .imax p q, .imax l m, s => (matchL lps p l s).bind (matchL lps q m)
  | _, _, _ => none

/-- Match lists of levels of equal length. -/
def matchLs (lps : List Name) : List XLevel → List XLevel → List (Option XLevel) →
    Option (List (Option XLevel))
  | [], [], s => some s
  | p :: ps, l :: ls, s => (matchL lps p l s).bind (matchLs lps ps ls)
  | _, _, _ => none

/-- Match a pattern at binder depth `d` inside the pattern: a loose index `d + j` (`j < np`) of the
pattern is the parameter `np - 1 - j`, matched by a term free of the `d` local indices (and
lowered by `d`). -/
def matchX (np : Nat) (lps : List Name) : Nat → X → X → Subst → Option Subst
  | d, .bvar j, e, s =>
    if j < d then (if e = .bvar j then some s else none)
    else if j - d < np ∧ freeRange 0 d e = true then
      (setOpt s.ts (np - 1 - (j - d)) (lowerB 0 d e)).map fun ts => { s with ts }
    else none
  | _, .sort p, .sort l, s => (matchL lps p l s.ls).map fun ls => { s with ls }
  | _, .const n ps, .const m ls, s =>
    if n = m then (matchLs lps ps ls s.ls).map fun ls => { s with ls } else none
  | d, .app f a, .app g b, s => (matchX np lps d f g s).bind (matchX np lps d a b)
  | d, .lam t b, .lam t' b', s => (matchX np lps d t t' s).bind (matchX np lps (d + 1) b b')
  | d, .forallE t b, .forallE t' b', s =>
    (matchX np lps d t t' s).bind (matchX np lps (d + 1) b b')
  | d, .letE t v b, .letE t' v' b', s =>
    ((matchX np lps d t t' s).bind (matchX np lps d v v')).bind (matchX np lps (d + 1) b b')
  | d, .proj n i e, .proj n' i' e', s =>
    if n = n' ∧ i = i' then matchX np lps d e e' s else none
  | _, .natLit n, .natLit m, s => if n = m then some s else none
  | _, .stringLit a, .stringLit b, s => if a = b then some s else none
  | _, _, _, _ => none

/-- Match a list of patterns against a list of terms of the same length (depth 0). -/
def matchXs (np : Nat) (lps : List Name) : List X → List X → Subst → Option Subst
  | [], [], s => some s
  | p :: ps, e :: es, s => (matchX np lps 0 p e s).bind (matchXs np lps ps es)
  | _, _, _ => none

/-- Every parameter and level is assigned. -/
def Subst.full (s : Subst) : Option (List X × List XLevel) :=
  match s.ts.mapM id, s.ls.mapM id with
  | some ts, some ls => some (ts, ls)
  | _, _ => none

/-- Match the head `.const m ls` with arguments `args` against the pattern `.const n ps` applied to
`Ds`: the full assignment `(As, us)` and the remaining arguments. -/
def matchHead (np : Nat) (lps : List Name) (n : Name) (ps : List XLevel) (Ds : List X)
    (m : Name) (ls : List XLevel) (args : List X) : Option ((List X × List XLevel) × List X) :=
  if n = m ∧ Ds.length ≤ args.length then
    let s0 : Subst := ⟨List.replicate np none, List.replicate lps.length none⟩
    match (matchLs lps ps ls s0.ls).bind fun ls' => matchXs np lps Ds (args.take Ds.length)
        { s0 with ls := ls' } with
    | some s => s.full.map fun r => (r, args.drop Ds.length)
    | none => none
  else none

/-! ## The blocks -/

/-- A nested block of the closure with its translation. -/
structure BlockInfo where
  main : Name
  /-- What `gather` collected: the block, its recursors, the containers and their constructors. -/
  env : XEnv
  out : NestOut
  /-- The block's level parameters. -/
  lps : List Name
  /-- The parameter domains of the block (outermost first). -/
  pdoms : List X
  /-- The recursors of the containers of the keys (from the environment). -/
  crecs : List XRec := []
deriving DecidableEq, Repr, Inhabited

namespace BlockInfo

variable (b : BlockInfo)

def np : Nat := b.out.rho.nparams

/-- The original type names of the block. -/
def typeNames : List Name := ((b.env.findInd b.main).map (·.all)).getD []

/-- The head constant and arguments of a key. -/
def keyParts (K : X) : Option (Name × List XLevel × List X) :=
  match getAppFn K with
  | .const J us => some (J, us, getAppArgs K)
  | _ => none

/-- The container's block (`J.all`) and its constructors, from the gathered environment. -/
def containerAll (J : Name) : List Name := ((b.env.findInd J).map (·.all)).getD []

def containerCtors (J : Name) : List Name :=
  (b.containerAll J).flatMap fun J' => ((b.env.findInd J').map (·.ctors)).getD []

/-- The auxiliary type of the translated block whose key is `J'.{us} Ds`, if any. -/
def auxOf (J' : Name) (us : List XLevel) (Ds : List X) : Option Name :=
  (b.out.rho.aux.find? fun p => decide (p.1 = mkApps (.const J' us) Ds)).map (·.2)

/-- The translated recursor of the type `a`. -/
def recOf (a : Name) : Option XRec := b.out.recs.find? fun r => decide (r.name = Name.str a "rec")

end BlockInfo

/-! ## Clone keys -/

/-- A clone: the definition `c` at the template level arguments `ws` (over the block's level
parameters followed by `nextra` fresh ones) and template arguments `tmpl` (over the block's
parameters as loose indices, `paramsAt`); a position `none` stays a parameter of the clone. -/
structure CloneKey where
  c : Name
  blk : Nat
  ws : List XLevel
  tmpl : List (Option X)
  nextra : Nat
deriving DecidableEq, Repr, Inhabited

/-- The name of the `j`-th extra level parameter of a clone. -/
def extraLevelName (j : Nat) : Name := Name.num `_nest_u j

/-- The term pass's environment: the blocks, the closure, the clone table. -/
structure Spec where
  blocks : List BlockInfo
  consts : List XConst
  clones : List (CloneKey × Name)
  /-- The `casesOn` definitions of the types of the nested blocks: name, level parameters and σ
  of the body, taken from the pass's input declarations `consts` (`casesTable`, `Clone.lean`).
  σ replaces such a constant by its δ-unfolding (`ruleCases`). -/
  cases : List (Name × List Name × X) := []
deriving Inhabited

/-! ## Recursor padding -/

/-- The motive index targeted by an induction-hypothesis binder at position `p` of a minor
premise `D` (raw, under `i` binders of the recursor's telescope, `np` parameters first). -/
def ihTarget (np i p : Nat) (B : X) : Option Nat :=
  let rec go (q : Nat) : X → Option Nat
    | .forallE _ b => go (q + 1) b
    | e => match getAppFn e with
      | .bvar x => if q + p ≤ x ∧ x - q - p < i ∧ np ≤ i - 1 - (x - q - p) then
          some (i - 1 - (x - q - p) - np) else none
      | _ => none
  go 0 B

/-- The domains of the binders of a `∀`-telescope. -/
def piDoms : X → List X
  | .forallE t b => t :: piDoms b
  | _ => []

/-- Padding motive `fun … => PUnit.{v}` for a motive domain `∀ is x, Sort v`. -/
def padMotive (v : XLevel) (dom : X) : X := lamsOfPis (.const `PUnit [v]) dom

/-- Padding minor `fun … => PUnit.unit.{v}`. -/
def padMinor (v : XLevel) (dom : X) : X := lamsOfPis (.const `PUnit.unit [v]) dom

/-- The own minor `fun fs ihs => m fs ihs'`, `ihs'` the induction hypotheses at the positions
`kept` (absolute positions in the minor's telescope), β-reduced. -/
def keepMinor (m dom : X) (nf : Nat) (kept : List Nat) : X :=
  let a := (piDoms dom).length
  let vals := (List.range nf).map (fun f => (Metalean.Export.Expr.bvar (a - 1 - f) : X)) ++
    kept.map fun p => (Metalean.Export.Expr.bvar (a - 1 - p) : X)
  lamsOfPis (betaApps (liftB 0 a m) vals) dom

/-- The padded recursor application. `As` the parameters of the occurrence, `us` the block's
levels, `v` the motive level, `Ms`/`ms` the container recursor's motives and minors (already
translated), `rest` the remaining arguments. -/
def padRec (b : BlockInfo) (J : Name) (DsK : List X) (usK : List XLevel) (aRec : XRec)
    (v : XLevel) (us : List XLevel) (As Ms ms rest : List X) : Option X := do
  let np := b.np
  let M := b.out.types.length
  let N := b.out.ctors.length
  let Jall := b.containerAll J
  let Jctors := b.containerCtors J
  let rty := instL aRec.levelParams (v :: us) aRec.type
  let (doms, _) ← splitPis (np + M + N) rty
  -- group membership of a type of the translated block: the index of its container type
  let member (tn : Name) : Option Nat :=
    Jall.findIdx? fun J' => decide (b.auxOf J' usK DsK = some tn)
  let mut vals : List X := As
  for t in List.range M do
    let i := np + t
    let dom := substTop i vals 0 (doms.getD i (.bvar 0))
    let tn := (b.out.types[t]?.map (·.name)).getD .anonymous
    let mot := match member tn with
      | some gi => Ms.getD gi (.bvar 0)
      | none => padMotive v dom
    vals := vals ++ [mot]
  for j in List.range N do
    let i := np + M + j
    let raw := doms.getD i (.bvar 0)
    let dom := substTop i vals 0 raw
    let c' := b.out.ctors.getD j default
    let minor := match member c'.induct with
      | some _ =>
        let orig := (b.out.rho.restoreCtorName c'.name).getD c'.name
        match Jctors.idxOf? orig with
        | some oi =>
          let bs := piDoms raw
          let kept := ((List.range bs.length).filter fun p => c'.numFields ≤ p).filter fun p =>
            match ihTarget np i p (bs.getD p (.bvar 0)) with
            | some t => (member ((b.out.types[t]?.map (·.name)).getD .anonymous)).isSome
            | none => false
          keepMinor (ms.getD oi (.bvar 0)) dom c'.numFields kept
        | none => padMinor v dom
      | none => padMinor v dom
    vals := vals ++ [minor]
  pure (mkApps (.const aRec.name (v :: us)) (vals ++ rest))

/-! ## The rules -/

/-- A rule application: the subterms to translate and how to rebuild the term from their
translations. -/
structure Hit where
  /-- The new head (a constant). -/
  head : X
  subs : List X

/-- The result of trying the rules at a node: a hit, or no hit with the clone keys that would
have fired had the clone table had them. -/
inductive RuleResult where
  | hit (h : Hit)
  | miss (missing : List CloneKey)

section Rules

variable (S : Spec)

/-- Nested occurrence: `J.{us'} Ds[As] is ↦ Aux.{us} As is`. -/
def ruleType (b : BlockInfo) (m : Name) (ls : List XLevel) (args : List X) : Option Hit :=
  b.out.rho.aux.findSome? fun (K, a) => do
    let (J, usK, DsK) ← BlockInfo.keyParts K
    let ((As, us), rest) ← matchHead b.np b.lps J usK DsK m ls args
    pure { head := .const a us, subs := As ++ rest }

/-- Container constructor: `@J.c.{us'} Ds[As] as ↦ @Aux.c.{us} As as`. -/
def ruleCtor (b : BlockInfo) (m : Name) (ls : List XLevel) (args : List X) : Option Hit :=
  b.out.rho.aux.findSome? fun (K, a) => do
    let (J, usK, DsK) ← BlockInfo.keyParts K
    let Jv ← b.env.findInd J
    let c ← Jv.ctors.find? (· = m)
    let ((As, us), rest) ← matchHead b.np b.lps c usK DsK m ls args
    pure { head := .const (c.replacePrefix J a) us, subs := As ++ rest }

/-- The name of the padded recursor of the auxiliary type `a` (declared in `Iota.lean`). -/
def recPadName (a : Name) : Name := Name.str a "recPad"

/-- Container recursor at a key: `@J.rec.{v, us'} Ds[As] rest ↦ @Aux.recPad.{v, us} As rest`,
where `Aux.recPad` is the generated definition `fun As Ms ms => Aux.rec As Ms' ms'` with the
padded motives and minors (`padRec`). -/
def ruleRec (b : BlockInfo) (m : Name) (ls : List XLevel) (args : List X) : Option Hit :=
  match ls with
  | [] => none
  | v :: ls' => b.out.rho.aux.findSome? fun (K, a) => do
    let (J, usK, DsK) ← BlockInfo.keyParts K
    if m ≠ Name.str J "rec" then none
    let ((As, us), rest) ← matchHead b.np b.lps (Name.str J "rec") usK DsK m ls' args
    let _ ← b.recOf a
    pure { head := .const (recPadName a) (v :: us), subs := As ++ rest }

/-- Restored auxiliary recursor name: `T.rec_i ↦ Aux_i.rec`. -/
def ruleRecName (b : BlockInfo) (m : Name) (ls : List XLevel) (args : List X) : Option Hit :=
  (b.out.rho.recMap.find? fun p => decide (p.2 = m)).map fun p =>
    { head := .const p.1 ls, subs := args }

/-- The test used by the clone rule: some node of `e` is a nested occurrence, a
container constructor or a container recursor at a key of `b`. Fuelled by the size. -/
def hasKeyHit (b : BlockInfo) : Nat → X → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let hd := getAppFn e
    let args := getAppArgs e
    let here := match hd with
      | .const m ls => (ruleType b m ls args).isSome || (ruleCtor b m ls args).isSome ||
              (ruleRec b m ls args).isSome
      | _ => false
    here || match e with
      | .app f a => hasKeyHit b fuel f || hasKeyHit b fuel a
      | .lam t x | .forallE t x => hasKeyHit b fuel t || hasKeyHit b fuel x
      | .letE t v x => hasKeyHit b fuel t || hasKeyHit b fuel v || hasKeyHit b fuel x
      | .proj _ _ x => hasKeyHit b fuel x
      | _ => false

/-! ### Abstraction of type arguments for clones -/

/-- The first application `T.{us} As …` of a block type (`np` parameters) in `e`, its parameters
free of the local indices. -/
def findInst (Ts : List Name) (np : Nat) : Nat → Nat → X → Option (List XLevel × List X)
  | 0, _, _ => none
  | fuel + 1, d, e =>
    let here : Option (List XLevel × List X) := match getAppFn e with
      | .const T us =>
        let args := getAppArgs e
        if Ts.contains T ∧ np ≤ args.length ∧ (args.take np).all (freeRange 0 d) then
          some (us, (args.take np).map (lowerB 0 d))
        else none
      | _ => none
    match here with
    | some r => some r
    | none => match e with
      | .app f a => (findInst Ts np fuel d f).or (findInst Ts np fuel d a)
      | .lam t x | .forallE t x => (findInst Ts np fuel d t).or (findInst Ts np fuel (d + 1) x)
      | .letE t v x =>
        ((findInst Ts np fuel d t).or (findInst Ts np fuel d v)).or (findInst Ts np fuel (d + 1) x)
      | .proj _ _ x => findInst Ts np fuel d x
      | _ => none

/-- Abstract a level over the block's levels `us` (replaced by `lps`); a parameter not among them
fails. -/
def absL (lps : List Name) (us : List XLevel) (l : XLevel) : Option XLevel :=
  match us.idxOf? l with
  | some i => (lps[i]?).map .param
  | none => match l with
    | .zero => some .zero
    | .succ l => (absL lps us l).map .succ
    | .max a c => return .max (← absL lps us a) (← absL lps us c)
    | .imax a c => return .imax (← absL lps us a) (← absL lps us c)
    | .param _ => none

/-- The structural case of `absX`: the node is rebuilt from the abstractions `rec d' x` of its
children at their depths. -/
def absXStep (lps : List Name) (us : List XLevel) (rec : Nat → X → Option X) (d : Nat) :
    X → Option X
  | .bvar i => if i < d then some (.bvar i) else none
  | .sort l => return .sort (← absL lps us l)
  | .const n ls => return .const n (← ls.mapM (absL lps us))
  | .app f a => return .app (← rec d f) (← rec d a)
  | .lam t x => return .lam (← rec d t) (← rec (d + 1) x)
  | .forallE t x => return .forallE (← rec d t) (← rec (d + 1) x)
  | .letE t v x => return .letE (← rec d t) (← rec d v) (← rec (d + 1) x)
  | .proj s i x => return .proj s i (← rec d x)
  | e => some e

/-- Abstract a closed type argument: every application `T.{us} As …` of a block type becomes
`T.{lps} params …`; a loose index or an unrelated level parameter fails. Structural in the fuel
(the kernel reduces it). -/
def absX (Ts : List Name) (np : Nat) (lps : List Name) (us : List XLevel) (As : List X) :
    Nat → Nat → X → Option X
  | 0, _, _ => none
  | fuel + 1, d, e =>
    let hd := getAppFn e
    let args := getAppArgs e
    match hd with
    | .const T ls =>
      if Ts.contains T ∧ np ≤ args.length then
        if ls = us ∧ (args.take np).all (freeRange 0 d) ∧ (args.take np).map (lowerB 0 d) = As then
          return mkApps (.const T (lps.map .param))
            (paramsAt np d ++ (← (args.drop np).mapM (absX Ts np lps us As fuel d)))
        else none
      else absXStep lps us (absX Ts np lps us As fuel) d e
    | _ => absXStep lps us (absX Ts np lps us As fuel) d e

/-- The structural case of `absX` at the fuel `fuel`. -/
def absX.structural (Ts : List Name) (np : Nat) (lps : List Name) (us : List XLevel)
    (As : List X) (fuel d : Nat) (e : X) : Option X :=
  absXStep lps us (absX Ts np lps us As fuel) d e

/-- Abstract the level arguments of a clone: a level that abstracts over the block's levels
(`absL`) is kept abstracted, any other becomes the next extra level parameter
(`extraLevelName ne`) and is returned among the extra level arguments. With `isCases` the first
level (a `casesOn`'s motive level) is always extra. `j` is the position, `ne` the number of
extra levels so far. -/
def absLevels (lps : List Name) (us : List XLevel) (isCases : Bool) :
    Nat → Nat → List XLevel → List XLevel × List XLevel
  | _, _, [] => ([], [])
  | j, ne, w :: ws =>
    match (if isCases && j == 0 then none else absL lps us w) with
    | some l => let r := absLevels lps us isCases (j + 1) ne ws; (l :: r.1, r.2)
    | none =>
      let r := absLevels lps us isCases (j + 1) (ne + 1) ws
      (.param (extraLevelName ne) :: r.1, w :: r.2)

/-- The positions of the binders of a `∀`-telescope whose domain is a type former
(`∀ …, Sort _`). -/
def tfPositions (ty : X) : List Nat := go 0 ty
where
  isArity : X → Bool
    | .forallE _ b => isArity b
    | .sort _ => true
    | _ => false
  go (i : Nat) : X → List Nat
    | .forallE t b => (if isArity t then [i] else []) ++ go (i + 1) b
    | _ => []

/-- One more than the last type-former position: the arguments the clone rule inspects. -/
def tfSpan (ty : X) : Nat := (tfPositions ty).foldl (fun m i => max m (i + 1)) 0

/-- `λ`-headed (a motive or a function), never instantiated in a template. -/
def isLam : X → Bool
  | .lam .. => true
  | _ => false

/-- Instantiate the binders of a `∀`-telescope (`isPi`) or a `λ`-telescope at the positions
`some t` of the template (`t` over the block's parameters; `j` binders kept so far), keeping the
positions `none`. -/
def instPartial (isPi : Bool) : Nat → List (Option X) → X → Option X
  | _, [], e => some e
  | j, some t :: rest, .forallE _ b =>
    if isPi then instPartial isPi j rest (substTop 1 [liftB 0 j t] 0 b) else none
  | j, some t :: rest, .lam _ b =>
    if isPi then none else instPartial isPi j rest (substTop 1 [liftB 0 j t] 0 b)
  | j, none :: rest, .forallE d b =>
    if isPi then (instPartial isPi (j + 1) rest b).map (.forallE d) else none
  | j, none :: rest, .lam d b =>
    if isPi then none else (instPartial isPi (j + 1) rest b).map (.lam d)
  | _, _ :: _, _ => none

/-- The arguments at the kept positions (`none`) of a template. -/
def selectKept : List (Option X) → List X → List X
  | none :: os, a :: as => a :: selectKept os as
  | some _ :: os, _ :: as => selectKept os as
  | _, _ => []

/-- The marker constant standing for the `i`-th template argument. -/
def markerName (i : Nat) : Name := Name.str `_nest_arg (toString i)

/-- The template with its arguments replaced by markers. -/
def markTmpl (tmpl : List (Option X)) : List (Option X) :=
  tmpl.zipIdx.map fun (o, i) => o.map fun _ => .const (markerName i) []

/-- Replace the markers by the template arguments, lifted to depth `d`. -/
def unmark (tmpl : List (Option X)) : Nat → X → X
  | d, .const n ls => match (List.range tmpl.length).find? (fun i => markerName i == n) with
    | some i => match tmpl[i]? with
      | some (some t) => liftB 0 d t
      | _ => .const n ls
    | none => .const n ls
  | d, .app f a => .app (unmark tmpl d f) (unmark tmpl d a)
  | d, .lam t x => .lam (unmark tmpl d t) (unmark tmpl (d + 1) x)
  | d, .forallE t x => .forallE (unmark tmpl d t) (unmark tmpl (d + 1) x)
  | d, .letE t v x => .letE (unmark tmpl d t) (unmark tmpl d v) (unmark tmpl (d + 1) x)
  | _, .proj s i x => .proj s i (unmark tmpl 0 x)
  | _, e => e

/-- A nested occurrence, container constructor or recursor at a key in a term instantiated with
markers, whose head is not inside a template argument: the instance creates it. (An argument
that is itself a nested occurrence, as `List Rose` in `@Eq (List Rose)`, needs no clone: σ of the
argument suffices.) -/
def newHit (b : BlockInfo) (tmpl : List (Option X)) : Nat → Nat → X → Bool
  | 0, _, _ => false
  | fuel + 1, d, e =>
    let here := match getAppFn e with
      | .const m ls =>
        if (List.range tmpl.length).any (fun i => markerName i == m) then false
        else
          let args := (getAppArgs e).map (unmark tmpl d)
          (ruleType b m ls args).isSome || (ruleCtor b m ls args).isSome ||
            (ruleRec b m ls args).isSome
      | _ => false
    here || match e with
      | .app f a => newHit b tmpl fuel d f || newHit b tmpl fuel d a
      | .lam t x | .forallE t x => newHit b tmpl fuel d t || newHit b tmpl fuel (d + 1) x
      | .letE t v x =>
        newHit b tmpl fuel d t || newHit b tmpl fuel d v || newHit b tmpl fuel (d + 1) x
      | .proj _ _ x => newHit b tmpl fuel d x
      | _ => false

/-- The clone key of `c.{ws}` at the template `tmpl` (`k` positions), for the block's parameters
`As` and levels `us`: the key and the extra level arguments, if the instance creates a nested
occurrence. -/
def cloneRest (bi : Nat) (b : BlockInfo) (ci : XConst) (value : X) (ws : List XLevel)
    (tmpl : List (Option X)) (isCases : Bool) (us : List XLevel) :
    Option (CloneKey × List XLevel) := do
  -- level arguments: abstracted where possible, else extra parameters; a `casesOn`'s motive
  -- level is always an extra parameter
  let (wsT, extras) := absLevels b.lps us isCases 0 0 ws
  let ty ← instPartial true 0 (markTmpl tmpl) (instL ci.levelParams wsT ci.type)
  let val ← instPartial false 0 (markTmpl tmpl) (instL ci.levelParams wsT value)
  if !(newHit b tmpl (xsize ty + 1) 0 ty || newHit b tmpl (xsize val + 1) 0 val) then none
  pure ({ c := ci.name, blk := bi, ws := wsT, tmpl, nextra := extras.length }, extras)

/-- The clone of `c.{ws}` for the inspected arguments `pre`: every type-former argument that
mentions a block type, is not a `λ` and abstracts over the block's parameters is instantiated,
the others stay parameters; the template ends at the last instantiated position. The result: the
key, the block's parameters `As` and levels `us` (found in an instantiated argument), the extra
level arguments, the template length `k`. -/
def cloneAt (bi : Nat) (b : BlockInfo) (ci : XConst) (value : X) (ws : List XLevel)
    (pre : List X) (isCases : Bool) :
    Option (CloneKey × List X × List XLevel × List XLevel × Nat) :=
  let Ts := b.typeNames
  let tfp := tfPositions ci.type
  let cand (i : Nat) (a : X) : Bool := tfp.contains i && mentions Ts a && !(isLam a)
  let cands := (pre.zipIdx.filter fun (a, i) => cand i a).map (·.1)
  match cands.findSome? fun a => findInst Ts b.np (xsize a + 1) 0 a with
  | none => none
  | some (us, As) =>
    if us.length ≠ b.lps.length then none else
    let opt : List (Option X) := pre.zipIdx.map fun (a, i) =>
      if cand i a then absX Ts b.np b.lps us As (xsize a + 1) 0 a else none
    let k := (opt.zipIdx.filterMap fun (o, i) => o.map fun _ => i + 1).foldl max 0
    if k = 0 then none
    else (cloneRest bi b ci value ws (opt.take k) isCases us).map
      fun (key, extras) => (key, As, us, extras, k)

/-- Definitions and theorems are cloned. -/
def isDefOrThm : XKind → Bool
  | .defn | .thm => true
  | _ => false

/-- The clone key of `c.{ws}` applied to arguments whose inspected part is `pre`, if the
uninstantiated declaration has no nested occurrence. -/
def cloneKeyOf (bi : Nat) (b : BlockInfo) (ci : XConst) (ws : List XLevel) (pre : List X) :
    Option (CloneKey × List X × List XLevel × List XLevel × Nat) :=
  match isDefOrThm ci.kind, ci.value? with
  | true, some value =>
    if hasKeyHit b (xsize ci.type + 1) ci.type || hasKeyHit b (xsize value + 1) value then none
    else
      let isCases := match ci.name with
        | .str _ "casesOn" => true
        | _ => false
      cloneAt bi b ci value ws pre isCases
  | _, _ => none

/-- The auxiliary type `a` if the key is the `casesOn` of a container at a key of `b` with the
motive level as the only extra level: the clone is then `a.casesOn`, with Lean's level order
(motive level first). -/
def auxCasesOf (b : BlockInfo) (key : CloneKey) : Option Name := do
  let .str J "casesOn" := key.c | none
  let w0 :: ws := key.ws | none
  if w0 ≠ .param (extraLevelName 0) ∨ key.nextra ≠ 1 then none
  if !(key.tmpl.all Option.isSome) then none
  b.auxOf J ws (key.tmpl.filterMap id)

/-- The block whose type names a type-former argument mentions. -/
def cloneBlock (pre : List X) : Option (Nat × BlockInfo) :=
  S.blocks.zipIdx.findSome? fun (b, i) =>
    if (b.typeNames.any fun T => pre.any (mentions [T])) then some (i, b) else none

/-- Clone: `c.{ws} args ↦ c'.{us ++ extras} As rest`. Only the type-former prefix of the
arguments is inspected. -/
def ruleClone (m : Name) (ws : List XLevel) (args : List X) : Option (Except CloneKey Hit) :=
  match S.consts.find? (·.name = m) with
  | none => none
  | some ci =>
    let pre := args.take (tfSpan ci.type)
    match cloneBlock S pre with
    | none => none
    | some (bi, b) =>
      match cloneKeyOf bi b ci ws pre with
      | none => none
      | some (key, As, us, extras, k) =>
        match S.clones.find? (·.1 = key) with
        | some (_, n) =>
          let lv := if (auxCasesOf b key).isSome then extras ++ us else us ++ extras
          some (.ok { head := .const n lv, subs := As ++ selectKept key.tmpl args ++ args.drop k })
        | none => some (.error key)

/-! ### Clones of inductive families -/

/-- The inductive family (alone in its block, not nested) of the closure whose type, constructor
or recursor is `m`, with the number of leading levels of `m` that are not the family's (the
recursor's motive level). -/
def indOfHead (m : Name) : Option (XInd × Nat) :=
  S.consts.findSome? fun ci => match ci.kind with
    | .induct v =>
      if v.all = [v.name] ∧ v.numNested = 0 then
        if m = v.name ∨ v.ctors.contains m then some (v, 0)
        else if m = Name.str v.name "rec" then
          (S.consts.find? (·.name = m)).map fun r => (v, r.levelParams.length - v.levelParams.length)
        else none
      else none
    | _ => none

/-- The constructor types of a family in the closure. -/
def ctorTypes (v : XInd) : List X :=
  v.ctors.filterMap fun c => (S.consts.find? (·.name = c)).map (·.type)

/-- The clone key of the family `v` at the levels `ws` and the parameter arguments `pre`: as
`cloneAt`, the instance (of the family's type and constructor types) creating a nested occurrence
that the uninstantiated family does not have. -/
def indCloneAt (bi : Nat) (b : BlockInfo) (v : XInd) (cts : List X) (ws : List XLevel)
    (pre : List X) : Option (CloneKey × List X × List XLevel × List XLevel × Nat) :=
  let Ts := b.typeNames
  let tfp := tfPositions v.type
  let cand (i : Nat) (a : X) : Bool := tfp.contains i && mentions Ts a && !(isLam a)
  let cands := (pre.zipIdx.filter fun (a, i) => cand i a).map (·.1)
  match cands.findSome? fun a => findInst Ts b.np (xsize a + 1) 0 a with
  | none => none
  | some (us, As) =>
    if us.length ≠ b.lps.length then none else
    let opt : List (Option X) := pre.zipIdx.map fun (a, i) =>
      if cand i a then absX Ts b.np b.lps us As (xsize a + 1) 0 a else none
    let k := (opt.zipIdx.filterMap fun (o, i) => o.map fun _ => i + 1).foldl max 0
    if k = 0 then none
    else
      let tmpl := opt.take k
      let (wsT, extras) := absLevels b.lps us false 0 0 ws
      let inst (e : X) := instPartial true 0 (markTmpl tmpl) (instL v.levelParams wsT e)
      let hit (e : X) := (inst e).any fun e' => newHit b tmpl (xsize e' + 1) 0 e'
      if hit v.type || cts.any hit then
        some ({ c := v.name, blk := bi, ws := wsT, tmpl, nextra := extras.length },
          As, us, extras, k)
      else none

/-- Inductive clone: the family `I`, a constructor `I.c` or the recursor `I.rec` applied at type
arguments that create a nested occurrence ↦ the cloned family `I'`, `I'.c`, `I'.rec`. -/
def ruleIndClone (m : Name) (ls : List XLevel) (args : List X) :
    Option (Except CloneKey Hit) :=
  match indOfHead S m with
  | none => none
  | some (v, d) =>
    let pre := args.take (min v.numParams (tfSpan v.type))
    match cloneBlock S pre with
    | none => none
    | some (bi, b) =>
      let cts := ctorTypes S v
      if b.typeNames.contains v.name ||
          (b.out.rho.aux.any fun p => (BlockInfo.keyParts p.1).any (·.1 = v.name)) ||
          hasKeyHit b (xsize v.type + 1) v.type || cts.any (fun t => hasKeyHit b (xsize t + 1) t) ||
          decide (ls.length < d)
      then none
      else
      match indCloneAt bi b v cts (ls.drop d) pre with
      | none => none
      | some (key, As, us, extras, k) =>
        match S.clones.find? (·.1 = key) with
        | some (_, n) =>
          let name := if m = v.name then n
            else if v.ctors.contains m then m.replacePrefix v.name n
            else Name.str n "rec"
          some (.ok { head := .const name (ls.take d ++ us ++ extras),
                      subs := As ++ selectKept key.tmpl args ++ args.drop k })
        | none => some (.error key)

/-- The `casesOn` of a type of a nested block: `T.casesOn.{us} args ↦ (σ body)[us] args`, the
δ-unfolding at the levels `us` of the table entry (`Spec.cases`). The head is σ of the body,
computed once with the table; the rule asks that it be closed, and inspects no argument. -/
def ruleCases (m : Name) (ls : List XLevel) (args : List X) : Option Hit :=
  if S.blocks.isEmpty then none else
  match S.cases.find? (·.1 = m) with
  | some (_, lps, body) =>
    if ls.length = lps.length ∧ looseBelow 0 body = true then
      some { head := instL lps ls body, subs := args }
    else none
  | none => none

/-- The rules at a node with head `hd` and arguments `args`, in order: `casesOn` of a nested
type, recursor name, nested occurrence, constructor, recursor, clone. -/
def rules (hd : X) (args : List X) : RuleResult :=
  match hd with
  | .const m ls =>
    match ruleCases S m ls args with
    | some h => .hit h
    | none =>
    let blockHit := S.blocks.findSome? fun b =>
      (ruleRecName b m ls args).or <| (ruleType b m ls args).or <| (ruleCtor b m ls args).or
        (ruleRec b m ls args)
    match blockHit with
    | some h => .hit h
    | none => match ruleClone S m ls args with
      | some (.ok h) => .hit h
      | some (.error k) => .miss [k]
      | none => match ruleIndClone S m ls args with
        | some (.ok h) => .hit h
        | some (.error k) => .miss [k]
        | none => .miss []
  | _ => .miss []

/-- σ on terms with fuel; the second component lists the clone keys the table lacked. -/
def tsigF : Nat → X → X × List CloneKey
  | 0, e => (e, [])
  | fuel + 1, e =>
    let hd := getAppFn e
    let args := getAppArgs e
    match rules S hd args with
    | .hit h =>
      let rs := h.subs.map (tsigF fuel)
      (mkApps h.head (rs.map (·.1)), rs.flatMap (·.2))
    | .miss ks =>
      if args.isEmpty then
        match e with
        | .lam t b =>
          let (t', k1) := tsigF fuel t
          let (b', k2) := tsigF fuel b
          (.lam t' b', ks ++ k1 ++ k2)
        | .forallE t b =>
          let (t', k1) := tsigF fuel t
          let (b', k2) := tsigF fuel b
          (.forallE t' b', ks ++ k1 ++ k2)
        | .letE t v b =>
          let (t', k1) := tsigF fuel t
          let (v', k2) := tsigF fuel v
          let (b', k3) := tsigF fuel b
          (.letE t' v' b', ks ++ k1 ++ k2 ++ k3)
        | .proj s i x =>
          let (x', k1) := tsigF fuel x
          (.proj s i x', ks ++ k1)
        | e => (e, ks)
      else
        let (hd', k0) := tsigF fuel hd
        let rs := args.map (tsigF fuel)
        (mkApps hd' (rs.map (·.1)), ks ++ k0 ++ rs.flatMap (·.2))

/-- σ on terms. -/
def tsig (e : X) : X := (tsigF S (xsize e) e).1

/-- The clone keys σ of `e` asks for and the table lacks. -/
def tsigMissing (e : X) : List CloneKey := (tsigF S (xsize e) e).2

end Rules

/-! ## σ on declarations -/

def Spec.sigmaInd (S : Spec) (v : XInd) : XInd := { v with type := tsig S v.type }
def Spec.sigmaCtor (S : Spec) (v : XCtor) : XCtor := { v with type := tsig S v.type }
def Spec.sigmaRec (S : Spec) (v : XRec) : XRec :=
  { v with type := tsig S v.type, rules := v.rules.map fun r => { r with rhs := tsig S r.rhs } }

/-- σ on a declaration of the closure: type and value; the inductive data likewise. -/
def Spec.sigmaConst (S : Spec) (ci : XConst) : XConst :=
  { ci with
    type := tsig S ci.type
    value? := (tsig S) <$> ci.value?
    kind := match ci.kind with
      | .induct v => .induct (S.sigmaInd v)
      | .ctor v => .ctor (S.sigmaCtor v)
      | .recursor v => .recursor (S.sigmaRec v)
      | k => k }

end LeanToLambdaBox.Nested
