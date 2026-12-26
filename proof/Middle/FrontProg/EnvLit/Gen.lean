import Middle.FrontProg.EnvLit.Basic

/-!
# A meta-level printer of the typed Metalean environment

`#env_lit L := t` evaluates `t : Option Lit` with the interpreter (`Meta.evalExpr`) and, when it
is `some v`, adds the definition `L : Lit` whose value is the term of `v`, built constructor by
constructor:

* every implicit argument (the signature `ζ`, the universe count `ℓ`, the scope `n`, the
  inductive signature `ι`) is taken from the expected type of the argument, so the term is
  type-correct by construction and the kernel checks it when the definition is added;
* a function on `Fin n` is the chain `Fin.cases x₀ (Fin.cases x₁ …)` of its values (with the
  dependent motive of the expected type), so it is equal to the computed function pointwise,
  not definitionally: a kernel comparison with the computed data uses `DecidableEq`;
* a level `⟦r⟧` is printed from its representative `r` (`levelRaw`, implemented by
  `Quot.unquot`; the kernel's comparison of levels is again `DecidableEq`);
* the signature is a term `Z` given to the command (`sigsOf P.length P`), definitionally equal to
  the computed one, and a head is `Head.here`/`Head.there` over its prefixes `dropSigs Z k`.

The interpreter only proposes the value: the kernel type-checks the definition, and a proof that
uses `L` as the data of a program has to compare the two in the kernel. Counterpart: none.
-/

open Lean Elab Command Meta

namespace Middle.FrontProg.EnvLit.Gen

open Metalean (Sigs Sig IndSig CtorSig ConstKind Head Env Entry Inductive Ctor Field RecField
  RawLevel)
open EraseProof (MBinding)

unsafe def levelRawImpl {ℓ : Nat} (l : Metalean.Level ℓ) : RawLevel ℓ := Quot.unquot l

/-- The representative of a level (the runtime value of the quotient). -/
@[implemented_by levelRawImpl]
opaque levelRaw {ℓ : Nat} (l : Metalean.Level ℓ) : RawLevel ℓ := .zero

/-- The prefixes `ζ₀ = nil, ζ₁, …` of the signature, its entries and their inductive signatures,
as terms (oldest first). -/
structure SigCache where
  pre : Array Lean.Expr := #[]
  sig : Array Lean.Expr := #[]
  ind : Array (Option Lean.Expr) := #[]
  heads : Std.HashMap (Nat × Nat) Lean.Expr := {}

abbrev M := StateRefT SigCache MetaM

/-- Universe lists. -/
def lnil : List Lean.Level := []
def l0 : List Lean.Level := [Lean.Level.zero]
def l1 : List Lean.Level := [Lean.Level.one]
def l00 : List Lean.Level := [Lean.Level.zero, Lean.Level.zero]

/-- A value built from its expected type. -/
abbrev B := Lean.Expr → M Lean.Expr

def lit (e : Lean.Expr) : B := fun _ => pure e

def natB (n : Nat) : B := lit (mkRawNatLit n)

/-- `⟨i, _⟩ : Fin b` with the bound proved by `decide` (checked by the kernel). -/
def mkFin (b : Lean.Expr) (i : Nat) : Lean.Expr :=
  let iE := mkRawNatLit i
  let prop := mkApp4 (mkConst ``LT.lt l0) (mkConst ``Nat) (mkConst ``instLTNat) iE b
  let inst := mkApp2 (mkConst ``Nat.decLt) iE b
  let pf := mkApp3 (mkConst ``of_decide_eq_true) prop inst
    (mkApp2 (mkConst ``Eq.refl l1) (mkConst ``Bool) (mkConst ``Bool.true))
  mkApp3 (mkConst ``Fin.mk) b iE pf

/-- The bound `b` of an expected type `Fin b` (through `Var`, `Param`). -/
def finBound (ty : Lean.Expr) : M Lean.Expr := do
  let ty ← whnfR ty
  match ty.getAppFnArgs with
  | (``Fin, #[b]) => pure b
  | _ => throwError "env_lit: expected a `Fin` type, got{indentExpr ty}"

def finB (i : Nat) : B := fun ty => do pure (mkFin (← finBound ty) i)

/-- The arguments of an expected type `C a₁ … aₙ`. -/
def tyArgs (ty : Lean.Expr) : M (Array Lean.Expr) := do
  pure (← whnfR ty).getAppArgs

/-- `c` applied to arguments, each built from its expected type. -/
def mkCtor (c : Name) (us : List Lean.Level) (args : List B) : M Lean.Expr := do
  let info ← getConstInfo c
  let mut ty := info.type.instantiateLevelParams info.levelParams us
  let mut vals : Array Lean.Expr := #[]
  for a in args do
    match ty with
    | .forallE _ dom body _ =>
      let v ← try a dom catch ex =>
        throwError "env_lit: in an argument of {c} at{indentExpr dom}\n{ex.toMessageData}"
      vals := vals.push v
      ty := body.instantiate1 v
    | _ => throwError "env_lit: {c} applied to too many arguments"
  pure (mkAppN (mkConst c us) vals)

/-- A function on `Fin n` from its values, at the expected type `(i : Fin b) → C i`: the chain
`Fin.cases x₀ (Fin.cases x₁ …)` ending in `Fin.elim0`. -/
def mkFinFun (n : Nat) (elem : Nat → B) : B := fun ty => do
  let ty ← whnfR ty
  let .forallE nm dom body bi := ty
    | throwError "env_lit: expected a function type, got{indentExpr ty}"
  let b ← finBound dom
  let motive := Lean.Expr.lam nm dom body bi
  let rec go (motive : Lean.Expr) (m off : Nat) : M Lean.Expr := do
    match m with
    | 0 =>
      pure (.lam `i (Lean.mkApp (mkConst ``Fin) (mkRawNatLit 0))
        (mkApp2 (mkConst ``Fin.elim0 l1) (Lean.mkApp motive (.bvar 0)) (.bvar 0)) .default)
    | m + 1 =>
      let x ← elem off (body.instantiate1 (mkFin b off))
      let nE := mkRawNatLit m
      let tail := Lean.Expr.lam `i (Lean.mkApp (mkConst ``Fin) nE)
        (Lean.mkApp motive (mkApp2 (mkConst ``Fin.succ) nE (.bvar 0))) .default
      let rest ← go tail m (off + 1)
      pure (mkApp4 (mkConst ``Fin.cases l1) nE motive x rest)
  go motive n 0

/-- The values of a function on `Fin n`, by index (`d` out of range). -/
def at? {n : Nat} {α : Fin n → Sort _} (f : (i : Fin n) → α i) (i : Nat) (k : (j : Fin n) → α j → M Lean.Expr) :
    M Lean.Expr :=
  if h : i < n then k ⟨i, h⟩ (f ⟨i, h⟩) else throwError "env_lit: index {i} out of range {n}"

/-! ## Signatures -/

def constKindE : ConstKind → Lean.Expr
  | .axiom => mkConst ``Metalean.ConstKind.axiom
  | .opaque => mkConst ``Metalean.ConstKind.opaque
  | .def => mkConst ``Metalean.ConstKind.def

def sigsList : Sigs → List Sig
  | .nil => []
  | .snoc ζ σ => sigsList ζ ++ [σ]

/-- Fill the cache with the prefixes of the signature, given as the term `Z` (definitionally
equal to the computed signature): the prefix of length `p` is `dropSigs Z (N - p)`, its newest
entry `lastSig`, an inductive entry's signature `indOfSig`. The runtime value `ζ` only gives the
length `N` and the positions of the inductive entries. -/
def initSigs (ζ : Sigs) (Z : Lean.Expr) : M Unit := do
  let sl := sigsList ζ
  let N := sl.length
  let pre : Array Lean.Expr := (List.range (N + 1)).toArray.map fun p =>
    mkApp2 (mkConst ``Middle.FrontProg.EnvLit.dropSigs) Z (mkRawNatLit (N - p))
  let sig : Array Lean.Expr := (List.range N).toArray.map fun p =>
    Lean.mkApp (mkConst ``Middle.FrontProg.EnvLit.lastSig) pre[p + 1]!
  let ind : Array (Option Lean.Expr) := (List.range N).toArray.map fun p =>
    match sl[p]? with
    | some (.inductive _) => some (Lean.mkApp (mkConst ``Middle.FrontProg.EnvLit.indOfSig) sig[p]!)
    | _ => none
  set ({ pre, sig, ind } : SigCache)

/-- The head of position `p` (oldest first) in the prefix of length `L`. -/
partial def headE (p L : Nat) : M Lean.Expr := do
  if let some e := (← get).heads[(p, L)]? then return e
  let c ← get
  let e ←
    if p + 1 = L then
      pure (mkApp2 (mkConst ``Metalean.Head.here) c.pre[L - 1]! c.sig[L - 1]!)
    else if p + 1 < L then
      pure (mkApp4 (mkConst ``Metalean.Head.there) c.pre[L - 1]! c.sig[p]! c.sig[L - 1]! (← headE p (L - 1)))
    else throwError "env_lit: head {p} outside a prefix of length {L}"
  modify fun c => { c with heads := c.heads.insert (p, L) e }
  pure e

def indOf (p : Nat) : M Lean.Expr := do
  match (← get).ind[p]? with
  | some (some ιE) => pure ιE
  | _ => throwError "env_lit: position {p} is not an inductive block"

/-! ## Levels and terms -/

def rawE (ℓ : Nat) : RawLevel ℓ → Lean.Expr
  | .zero => Lean.mkApp (mkConst ``Metalean.RawLevel.zero) (mkRawNatLit ℓ)
  | .succ l => mkApp2 (mkConst ``Metalean.RawLevel.succ) (mkRawNatLit ℓ) (rawE ℓ l)
  | .max a b => mkApp3 (mkConst ``Metalean.RawLevel.max) (mkRawNatLit ℓ) (rawE ℓ a) (rawE ℓ b)
  | .imax a b => mkApp3 (mkConst ``Metalean.RawLevel.imax) (mkRawNatLit ℓ) (rawE ℓ a) (rawE ℓ b)
  | .param p => mkApp2 (mkConst ``Metalean.RawLevel.param) (mkRawNatLit ℓ) (mkFin (mkRawNatLit ℓ) p.val)

def levelE {ℓ : Nat} (l : Metalean.Level ℓ) : B := fun _ =>
  pure (mkApp3 (mkConst ``Quotient.mk l1) (Lean.mkApp (mkConst ``Metalean.RawLevel) (mkRawNatLit ℓ))
    (Lean.mkApp (mkConst ``Metalean.RawLevel.setoid) (mkRawNatLit ℓ)) (rawE ℓ (levelRaw l)))

def levelsE {m ℓ : Nat} (ls : Fin m → Metalean.Level ℓ) : B :=
  mkFinFun m fun i => fun ty => at? ls i fun _ v => levelE v ty

/-- A term of `Lean.Expr ζ ℓ n`, `ζ` the prefix of length `L`. -/
partial def exprE {ζ : Sigs} {ℓ n : Nat} (L : Nat) (e : Metalean.Expr ζ ℓ n) : B := fun ty => do
  let #[ζE, ℓE, nE] ← tyArgs ty | throwError "env_lit: expected `Metalean.Expr ζ ℓ n`, got head {(← whnfR ty).getAppFn} with {(← whnfR ty).getAppNumArgs} arguments, type{indentExpr ty}"
  let base := [lit ζE, lit ℓE, lit nE]
  let fn {m : Nat} (f : Fin m → Metalean.Expr ζ ℓ n) : B :=
    mkFinFun m fun i => fun ty => at? f i fun _ v => exprE L v ty
  match e with
  | .var x => mkCtor ``Metalean.Expr.var lnil (base ++ [finB x.val])
  | .sort l => mkCtor ``Metalean.Expr.sort lnil (base ++ [levelE l])
  | @Metalean.Expr.const _ _ _ kind nl η ls =>
    mkCtor ``Metalean.Expr.const lnil (base ++ [lit (constKindE kind), natB nl,
      lit (← headE η.position L), levelsE ls])
  | @Metalean.Expr.ind _ _ _ _ η s ls ps is =>
    mkCtor ``Metalean.Expr.ind lnil (base ++ [lit (← indOf η.position), lit (← headE η.position L),
      finB s.val, levelsE ls, fn ps, fn is])
  | @Metalean.Expr.ctor _ _ _ _ η s c ls ps fds recFds =>
    mkCtor ``Metalean.Expr.ctor lnil (base ++ [lit (← indOf η.position), lit (← headE η.position L),
      finB s.val, finB c.val, levelsE ls, fn ps, fn fds, fn recFds])
  | @Metalean.Expr.recr _ _ _ ι η s ls l ps ms mins is maj =>
    mkCtor ``Metalean.Expr.recr lnil (base ++ [lit (← indOf η.position), lit (← headE η.position L),
      finB s.val, levelsE ls, levelE l, fn ps, fn ms,
      mkFinFun ι.nsorts fun i => fun ty => at? mins i fun t g =>
        mkFinFun (ι.nctors t) (fun j => fun ty => at? g j fun _ v => exprE L v ty) ty,
      fn is, exprE L maj])
  | .quot η l a r =>
    mkCtor ``Metalean.Expr.quot lnil (base ++ [lit (← headE η.position L), levelE l, exprE L a,
      exprE L r])
  | .quotMk η l a r x =>
    mkCtor ``Metalean.Expr.quotMk lnil (base ++ [lit (← headE η.position L), levelE l, exprE L a,
      exprE L r, exprE L x])
  | .quotLift η l₁ l₂ a r β f h x =>
    mkCtor ``Metalean.Expr.quotLift lnil (base ++ [lit (← headE η.position L), levelE l₁, levelE l₂,
      exprE L a, exprE L r, exprE L β, exprE L f, exprE L h, exprE L x])
  | .quotInd η l a r β f x =>
    mkCtor ``Metalean.Expr.quotInd lnil (base ++ [lit (← headE η.position L), levelE l, exprE L a,
      exprE L r, exprE L β, exprE L f, exprE L x])
  | .app a b => mkCtor ``Metalean.Expr.app lnil (base ++ [exprE L a, exprE L b])
  | .lam a b => mkCtor ``Metalean.Expr.lam lnil (base ++ [exprE L a, exprE L b])
  | .forallE a b => mkCtor ``Metalean.Expr.forallE lnil (base ++ [exprE L a, exprE L b])
  | .letE a b c => mkCtor ``Metalean.Expr.letE lnil (base ++ [exprE L a, exprE L b, exprE L c])

/-- A telescope `Tele (Lean.Expr ζ ℓ) a b`. -/
partial def teleE {ζ : Sigs} {ℓ a b : Nat} (L : Nat) (t : Tele (Metalean.Expr ζ ℓ) a b) : B :=
  fun ty => do
  let #[T, aE, _] ← tyArgs ty | throwError "env_lit: expected a telescope, got{indentExpr ty}"
  match b, t with
  | _, .nil => mkCtor ``Tele.nil l0 ([lit T, lit aE])
  | _, @Tele.snoc _ _ b' t x =>
    mkCtor ``Tele.snoc l0 ([lit T, lit aE, natB b', teleE L t, exprE L x])

/-! ## Blocks, entries, environments -/

def fieldE {ζ : Sigs} {ι : IndSig} {nf : Nat} (L : Nat) (f : Field ζ ι nf) : B := fun ty => do
  let as ← tyArgs ty
  mkCtor ``Metalean.Field.mk lnil (as.toList.map lit ++ [exprE L f.type, levelE f.level])

def recFieldE {ζ : Sigs} {ι : IndSig} {nf ar : Nat} {tg : Fin ι.nsorts} (L : Nat)
    (r : RecField ζ ι nf ar tg) : B := fun ty => do
  let as ← tyArgs ty
  mkCtor ``Metalean.RecField.mk lnil (as.toList.map lit ++ [teleE L r.tele,
    mkFinFun (ι.nindices tg) fun i => fun ty => at? r.indices i fun _ v => exprE L v ty])

def ctorE {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {cs : CtorSig ι.nsorts} (L : Nat)
    (c : Ctor ζ ι s cs) : B := fun ty => do
  let as ← tyArgs ty
  mkCtor ``Metalean.Ctor.mk lnil (as.toList.map lit ++ [
    mkFinFun cs.nfields fun i => fun ty => at? c.ordinary i fun _ v => fieldE L v ty,
    mkFinFun cs.nrecFields fun i => fun ty => at? c.recursive i fun _ v => recFieldE L v ty,
    mkFinFun (ι.nindices s) fun i => fun ty => at? c.targetIndices i fun _ v => exprE L v ty])

def inductiveE {ζ : Sigs} {ι : IndSig} (L : Nat) (I : Inductive ζ ι) : B := fun ty => do
  let as ← tyArgs ty
  mkCtor ``Metalean.Inductive.mk lnil (as.toList.map lit ++ [teleE L I.params,
    mkFinFun ι.nsorts fun i => fun ty => at? I.indices i fun _ v => teleE L v ty,
    levelE I.level,
    mkFinFun ι.nsorts fun i => fun ty => at? I.ctors i fun s cs =>
      mkFinFun (ι.nctors s) (fun j => fun ty => at? cs j fun _ v => ctorE L v ty) ty])

def entryE {ζ : Sigs} {σ : Sig} (L : Nat) (en : Entry ζ σ) : B := fun ty => do
  let #[ζE, _] ← tyArgs ty | throwError "env_lit: expected `Entry ζ σ`, got{indentExpr ty}"
  match σ, en with
  | _, @Entry.axiom _ ℓ t => mkCtor ``Metalean.Entry.axiom lnil ([lit ζE, natB ℓ, exprE L t])
  | _, @Entry.opaque _ ℓ t => mkCtor ``Metalean.Entry.opaque lnil ([lit ζE, natB ℓ, exprE L t])
  | _, @Entry.def _ ℓ t e => mkCtor ``Metalean.Entry.def lnil ([lit ζE, natB ℓ, exprE L t, exprE L e])
  | _, @Entry.inductive _ ι I => do
    mkCtor ``Metalean.Entry.inductive lnil ([lit ζE, lit (← indOf L), inductiveE L I])
  | _, .quot η => mkCtor ``Metalean.Entry.quot lnil ([lit ζE, lit (← headE η.position L)])

/-- An environment over the prefix of length `L`. -/
partial def envE {ζ : Sigs} (L : Nat) (E : Env ζ) : M Lean.Expr :=
  match L, ζ, E with
  | _, .nil, .nil => pure (mkConst ``Metalean.Env.nil)
  | L' + 1, .snoc _ _, @Env.snoc ζ' σ E' en => do
    let c ← get
    let eE ← envE L' E'
    let enE ← entryE L' en (mkApp2 (mkConst ``Metalean.Entry) c.pre[L']! c.sig[L']!)
    pure (mkApp4 (mkConst ``Metalean.Env.snoc) c.pre[L']! c.sig[L']! eE enE)
  | 0, .snoc _ _, .snoc _ _ => throwError "env_lit: environment longer than its signature"

/-! ## The name table and the literal -/

def quotKindE : Metalean.Export.QuotKind → Lean.Expr
  | .type => mkConst ``Metalean.Export.QuotKind.type
  | .ctor => mkConst ``Metalean.Export.QuotKind.ctor
  | .lift => mkConst ``Metalean.Export.QuotKind.lift
  | .ind => mkConst ``Metalean.Export.QuotKind.ind

def mbindingE {ζ : Sigs} (L : Nat) (b : MBinding ζ) : M Lean.Expr := do
  let ζE := (← get).pre[L]!
  match b with
  | @MBinding.const _ kind nl η =>
    pure (mkApp4 (mkConst ``EraseProof.MBinding.const) ζE (constKindE kind) (mkRawNatLit nl)
      (← headE η.position L))
  | @MBinding.ind _ _ η s => do
    let ιE ← indOf η.position
    pure (mkApp4 (mkConst ``EraseProof.MBinding.ind) ζE ιE (← headE η.position L)
      (mkFin (Lean.mkApp (mkConst ``Metalean.IndSig.nsorts) ιE) s.val))
  | @MBinding.ctor _ _ η s c o => do
    let ιE ← indOf η.position
    let sE := mkFin (Lean.mkApp (mkConst ``Metalean.IndSig.nsorts) ιE) s.val
    pure (mkAppN (mkConst ``EraseProof.MBinding.ctor) #[ζE, ιE, ← headE η.position L, sE,
      mkFin (mkApp2 (mkConst ``Metalean.IndSig.nctors) ιE sE) c.val, toExpr o])
  | @MBinding.recr _ _ η s os => do
    let ιE ← indOf η.position
    pure (mkAppN (mkConst ``EraseProof.MBinding.recr) #[ζE, ιE, ← headE η.position L,
      mkFin (Lean.mkApp (mkConst ``Metalean.IndSig.nsorts) ιE) s.val, toExpr os])
  | .quot η k =>
    pure (mkApp3 (mkConst ``EraseProof.MBinding.quot) ζE (← headE η.position L) (quotKindE k))

def sigsLength : Sigs → Nat
  | .nil => 0
  | .snoc ζ _ => sigsLength ζ + 1

/-- The term of a literal. -/
def litE (v : Lit) (Z : Lean.Expr) : M Lean.Expr := do
  initSigs v.ζ Z
  let L := sigsLength v.ζ
  let c ← get
  let ζE := c.pre[L]!
  let eE ← envE L v.E
  let mbT := Lean.mkApp (mkConst ``EraseProof.MBinding) ζE
  let optT := Lean.mkApp (mkConst ``Option l0) mbT
  let pairT := mkApp2 (mkConst ``Prod l00) (mkConst ``Name) optT
  let mut tab := Lean.mkApp (mkConst ``List.nil l0) pairT
  for (n, b) in v.tab.reverse do
    let bE ← match b with
      | some b => do pure (mkApp2 (mkConst ``Option.some l0) mbT (← mbindingE L b))
      | none => pure (Lean.mkApp (mkConst ``Option.none l0) mbT)
    tab := mkApp3 (mkConst ``List.cons l0) pairT
      (mkApp4 (mkConst ``Prod.mk l00) (mkConst ``Name) optT (toExpr n) bE) tab
  pure (mkApp3 (mkConst ``Middle.FrontProg.EnvLit.Lit.mk) ζE eE tab)

unsafe def evalLitImpl (e : Lean.Expr) : MetaM (Option Lit) :=
  Meta.evalExpr (Option Lit) (Lean.mkApp (mkConst ``Option l0) (mkConst ``Middle.FrontProg.EnvLit.Lit)) e

/-- The interpreter's value of a term of `Option Lit`. -/
@[implemented_by evalLitImpl]
opaque evalLit (e : Lean.Expr) : MetaM (Option Lit) := pure none

/-- `#env_lit L := t over Z`: the definition `L : Lit` with the value of `t : Option Lit`, as a
term whose signature is `Z` (a term of `Sigs` with the value of the signature of `t`'s value,
e.g. `sigsOf s.P.length s.P`). -/
syntax (name := envLitCmd) "#env_lit " ident " := " term " over " term : command

@[command_elab envLitCmd]
def elabEnvLit : CommandElab := fun stx => do
  let id := stx[1]
  let t := stx[3]
  let z := stx[5]
  let declName := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let e ← Term.elabTermEnsuringType t (Lean.mkApp (mkConst ``Option l0) (mkConst ``Middle.FrontProg.EnvLit.Lit))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let Z ← Term.elabTermEnsuringType z (mkConst ``Metalean.Sigs)
    Term.synthesizeSyntheticMVarsNoPostponing
    let Z ← instantiateMVars Z
    match ← evalLit e with
    | none => throwError "env_lit: the term evaluates to `none`"
    | some v =>
      let val ← (litE v Z).run' {}
      let noLps : List Name := List.nil
      addDecl (Declaration.defnDecl (mkDefinitionValEx declName noLps (mkConst ``Middle.FrontProg.EnvLit.Lit) val
        ReducibilityHints.abbrev DefinitionSafety.safe (List.cons declName List.nil)))

end Middle.FrontProg.EnvLit.Gen
