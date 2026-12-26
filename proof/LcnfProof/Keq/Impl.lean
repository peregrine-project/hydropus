import LcnfProof.Keq.Target

/-!
# Kernel terms and `init`-stage LCNF

`Impl σ ers δ e c` relates a kernel term `e` (in the form the source evaluation takes: a closed term whose
binders are opened with the LCNF variables that stand for them) to `init`-stage LCNF code `c`
(`Erasure.FromLCNF.initDecl?`). The relation is declarative; `checkImpl` decides a sub-relation of
it; `checkOpen_sound` is the soundness of the check of a declaration.

LCNF is in A-normal form: a variable stands for the term that computes it. The *denotation*
`Den` of a variable records that term in LCNF's vocabulary (a constructor or constant applied to
denotations, a projection, a literal, an application of a denotation, an erased value, or a local
function or join point as a closure over its code). `δ` maps the variables bound so far to their
denotations; a parameter of a declaration, a local function or an alternative stands for itself
(`Den.var`). `KConv` compares a denotation with a kernel term.

The constructs:

* ANF: `let x := v; k` binds `x` to the denotation of `v` (`letDen`); `return x` and `jmp j args`
  compare the denotation of `x` (of `j` applied to `args`) with the kernel term.
* Local functions and join points (`fun`, `jp`) bind closures; a closure matches a kernel λ whose
  body, opened with the closure's parameters, the closure's code implements (`OpenImpl`), or any
  other term by η (the η rule of `OpenImpl`).
* `cases`: the kernel term is a saturated `T.casesOn` (`EvalEnv.casesOn?`); the discriminant
  matches the major premise, and each alternative of a constructor implements its minor premise
  opened with the alternative's fields; a default alternative implements the minor premise of
  every constructor without an alternative, opened with some variables.
* Matchers, `ite`/`dite` and other definitions that `toLCNF` inlines, `let` in kernel terms,
  β-redexes and metadata: kernel head steps (`headStep`: δ with β on the arguments, ζ, β, `mdata`,
  and the K-like ι of eliminators of field-less `Prop` inductives such as `Eq.rec`, which `toLCNF`
  compiles as the minor premise), allowed before any comparison. Each is a reduction of Lean's
  kernel.
* Erasure: an erased argument or value matches a kernel term that `irrB` recognizes as a type
  former or a proof (a sort, a Π, a constant spine whose head is a type former, a theorem or a
  proof of an evident proposition, a λ over such a term), or a variable of `ers` (the parameters
  whose LCNF type is erased).
* Constructors, constants and projections: argument by argument, up to universe levels; a
  projection `.proj S i x` matches the kernel's `.proj S i e` and the application of `S`'s `i`-th
  projection function (`projFnOf`) to its parameters and `e` (δ of the projection function).
* Numbers: an LCNF literal matches the kernel's raw literal.
* Recursion through the pre-definitions: the code of `f` is compared with `f`'s compiled
  pre-definition (the `_unsafe_rec` value, `Erasure.preDef?`), in which a call of `f` is a call of
  `f` or of `f._unsafe_rec`.

`@[implemented_by]` declarations are outside the relation: a constant matches only a constant of
the same name. `@[csimp]` replacements and `noConfusion` are not covered.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof

namespace LcnfProof.Keq

/-- What a variable of LCNF code stands for. -/
inductive Den where
  | erased
  | var (x : FVarId)
  | lit (v : LitValue)
  | const (c : Name) (args : List Den)
  | proj (S : Name) (i : Nat) (d : Den)
  | app (f : Den) (args : List Den)
  | clo (ps : List FVarId) (body : Code .pure) (δ : List (FVarId × Den))
  /-- Either denotation: the discriminant of a `cases` inside an alternative, which is also the
  alternative's constructor applied to its fields. -/
  | either (d d' : Den)
  deriving Inhabited

abbrev DEnv := List (FVarId × Den)

/-- The denotation of a variable: its binding, or the variable itself (a parameter). -/
def look (δ : DEnv) (x : FVarId) : Den :=
  match δ.find? (·.1 == x) with
  | some (_, d) => d
  | none => .var x

def argDen (δ : DEnv) : Arg .pure → Den
  | .fvar x => look δ x
  | _ => .erased

/-- An application of a denotation; no arguments is the denotation itself. -/
def mkAppD (f : Den) : List Den → Den
  | [] => f
  | args => .app f args

def letDen (δ : DEnv) : LetValue .pure → Den
  | .lit v => .lit v
  | .erased => .erased
  | .proj S i x _ => .proj S i (look δ x)
  | .const c _ args _ => .const c (args.toList.map (argDen δ))
  | .fvar f args => mkAppD (look δ f) (args.toList.map (argDen δ))
  | _ => .erased

/-- `body` applied to `args`, with the leading λs instantiated (β on a whole spine). -/
def betaN : Expr → List Expr → Expr
  | .lam _ _ b _, a :: as => betaN (b.instantiate1' a) as
  | e, as => mkAppN e as.toArray

/-- One kernel head step: `mdata`, ζ, β of a λ-headed spine, and δ of a constant (`EvalEnv.unfold?`)
with β on its arguments. -/
def headStep0 (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e with
  | .mdata _ b => some b
  | .letE _ _ v b _ => some (b.instantiate1' v)
  | _ =>
    match e.getAppFn with
    | .lam .. => if e.getAppNumArgs = 0 then none else some (betaN e.getAppFn e.getAppArgs.toList)
    | .const c us =>
      match σ.unfold? c with
      | some (ci, body) => some (betaN (Pure.instLevels ci.levelParams us body) e.getAppArgs.toList)
      | none => none
    | _ => none

/-- The projection function `p` of field `i` of the structure `S` with `np` parameters: its value is
`fun ps s => s.i` (as the structure command defines it). -/
def projFnOf (σ : EvalEnv) (p : Name) : Option (Name × Nat × Nat) :=
  match findDecl σ.decls p with
  | some (.defnInfo v) => go 0 v.value
  | _ => none
where
  go (k : Nat) : Expr → Option (Name × Nat × Nat)
    | .lam _ _ b _ => go (k + 1) b
    | .proj S i (.bvar 0) => if k = 0 then none else some (S, i, k - 1)
    | _ => none

/-- The `i`-th field of the structure `S` is a proof or a type: the domain of its binder in the
constructor's type is an evident proposition or an arity. -/
def projIrr (σ : EvalEnv) (S : Name) (i : Nat) : Bool :=
  match σ.indOf? S with
  | some iv => match iv.ctors with
    | [c] => match σ.ctorOf? c with
      | some cv => match peelForalls (cv.numParams + i) cv.type with
        | some (.forallE _ d _ _) => EvidentProp σ.decls d || (arityShape d).isSome
        | _ => false
      | none => false
    | _ => false
  | none => false

/-- A definition whose value is, up to η, another constant (`instDecidableEqNat := Nat.decEq`):
`fun x₁ … xₖ => c' x₁ … xₖ`. -/
def aliasOf (σ : EvalEnv) (c : Name) : Option Name :=
  match findDecl σ.decls c with
  | some (.defnInfo v) => go 0 v.value
  | _ => none
where
  go (k : Nat) : Expr → Option Name
    | .lam _ _ b _ => go (k + 1) b
    | e => match e.getAppFn with
      | .const c' _ =>
        if e.getAppNumArgs = k ∧ ((e.getAppArgs.toList.zip (List.range k).reverse).all fun p =>
            match p.1 with | .bvar j => j == p.2 | _ => false) then some c' else none
      | _ => none

/-- A constructor of an inductive whose sort, at the constructor's levels `us`, is evidently zero
(`PUnit.unit.{0}`, a structure in `Sort u` at `u := 0`): its applications are proofs. -/
def ctorProofB (σ : EvalEnv) (ci : ConstantInfo) (us : List Level) : Bool :=
  match ci with
  | .ctorInfo cv =>
    match σ.indOf? cv.induct with
    | some iv => match arityShape iv.type with
      | some (_, u) => EvidentZero (Pure.instLevel iv.levelParams us u)
      | none => false
    | none => false
  | _ => false

/-- A type former or a proof, syntactically. -/
def irrB (σ : EvalEnv) : Expr → Bool
  | .sort _ | .forallE .. => true
  | .proj S i _ => projIrr σ S i
  | .lam _ _ b _ => irrB σ b
  | .mdata _ b => irrB σ b
  | e =>
    match e.getAppFn with
    | .const c us =>
      match findDecl σ.decls c with
      | some ci => (arityShape ci.type).isSome || EvidentProp σ.decls ci.type || IsThm ci ||
          ctorProofB σ ci us
      | none => false
    | _ => false

/-- What the relation reads besides `σ`: the variables whose LCNF type is erased, and the
`@[csimp]` replacements `(c, c')` (the code generator calls `c'` where the term has `c`; each is a
kernel-proved equation `@c = @c'`, `CsimpOK`). -/
structure Aux where
  ers : List FVarId
  csimp : List (Name × Name)

/-- The `@[csimp]` table is justified by theorems of `σ`: for each `(c, c')` a theorem whose
statement is `@c = @c'`. -/
def CsimpOK (σ : EvalEnv) (X : Aux) : Prop :=
  ∀ p ∈ X.csimp, ∃ thm tv lvl T us, findDecl σ.decls thm = some (.thmInfo tv) ∧
    tv.type = mkApp3 (.const ``Eq [lvl]) T (.const p.1 us) (.const p.2 us)

/-- The constant of a call: `c` itself, its `_unsafe_rec` pre-definition, or a constant that a
`@[csimp]` theorem replaces by `c`. -/
def SameConst (X : Aux) (c c' : Name) : Prop :=
  c' = c ∨ c' = Compiler.mkUnsafeRecName c ∨ (c', c) ∈ X.csimp

instance (X : Aux) (c c' : Name) : Decidable (SameConst X c c') :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The fields' variables of an alternative. -/
def altVars (ps : Array (Param .pure)) : List FVarId := ps.toList.map (·.fvarId)

/-- The constructors that have an alternative. -/
def altCtors (alts : List (Alt .pure)) : List Name :=
  alts.filterMap fun | .alt c .. => some c | _ => none

/-- An eliminator spine `c as`: a recognized `casesOn` (`EvalEnv.casesOn?`) or the recursor of a
single inductive (with one motive), applied to at least its arity. The result: the inductive, the major
premise, the minor premises in constructor order, and the arguments after the arity. -/
def elimView (σ : EvalEnv) (c : Name) (as : List Expr) :
    Option (InductiveVal × Expr × List Expr × List Expr) :=
  match σ.casesOn? c with
  | some iv =>
    if casesArity iv ≤ as.length then
      match as[casesMajor iv]? with
      | some m => some (iv, m, (as.drop (casesMajor iv + 1)).take iv.ctors.length,
          as.drop (casesArity iv))
      | none => none
    else none
  | none =>
    match findDecl σ.decls c with
    | some (.recInfo rv) =>
      match rv.all with
      | [T] =>
        match σ.indOf? T with
        | some iv =>
          let ar := rv.numParams + 1 + iv.ctors.length + rv.numIndices + 1
          if c = mkRecName T ∧ rv.numMotives = 1 ∧ ar ≤ as.length then
            match as[ar - 1]? with
            | some m => some (iv, m, (as.drop (rv.numParams + 1)).take iv.ctors.length, as.drop ar)
            | none => none
          else none
        | none => none
      | _ => none
    | _ => none

/-- The K-like ι of an eliminator of an inductive declared in `Prop` with one constructor without
fields (`Eq.rec`, `Eq.casesOn`, `HEq.rec`, …): the minor premise, applied to the arguments after
the eliminator's arity. Lean's kernel reduces such an eliminator so (K-like reduction) when the
indices of the major's type agree; the source evaluation has the corresponding rule for `casesOn`
on a proof. -/
def kStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const c _ =>
    match elimView σ c e.getAppArgs.toList with
    | some (iv, _, [minor], rest) =>
      match iv.ctors with
      | [cn] =>
        match σ.ctorOf? cn with
        | some cv =>
          if σ.propInd iv.name = true ∧ cv.numFields = 0 then some (mkAppN minor rest.toArray)
          else none
        | none => none
      | _ => none
    | _ => none
  | _ => none

/-- A kernel head step (`headStep0`), else the K-like ι (`kStep`). -/
def headStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  (headStep0 σ e).orElse fun _ => kStep σ e

/-- The term in a context: `F e` for a context `F` (a λ), or `e`. -/
def wrapF : Option Expr → Expr → Expr
  | none, e => e
  | some F, e => .app F e

mutual
/-- `c`, under the denotations `δ`, computes the kernel term `e`. -/
inductive Impl (σ : EvalEnv) (X : Aux) : DEnv → Expr → Code .pure → Prop
  /-- A kernel head step (δ, β, ζ, `mdata`). -/
  | step {δ e e' c} : headStep σ e = some e' → Impl σ X δ e' c → Impl σ X δ e c
  /-- A head step of the argument of a context. -/
  | stepArg {δ F m m' c} : headStep σ m = some m' → Impl σ X δ (.app F m') c →
      Impl σ X δ (.app F m) c
  /-- β-expansion: `b[m]` is computed as `(fun y => b) m` (a non-tail match, compiled to a join
  point whose parameter receives the value of `m`). -/
  | expand {δ e n A b bi m c} : e = b.instantiate1' m → Impl σ X δ (.app (.lam n A b bi) m) c →
      Impl σ X δ e c
  | ret {δ e x} : KConv σ X (look δ x) e → Impl σ X δ e (.return x)
  | jmp {δ e j args} : KConv σ X (mkAppD (look δ j) (args.toList.map (argDen δ))) e →
      Impl σ X δ e (.jmp j args)
  | let_ {δ e d k} : Impl σ X ((d.fvarId, letDen δ d.value) :: δ) e k → Impl σ X δ e (.let d k)
  | fun_ {δ e d k h} : Impl σ X ((d.fvarId, .clo (altVars d.params) d.value δ) :: δ) e k →
      Impl σ X δ e (.fun d k h)
  | jp {δ e d k} : Impl σ X ((d.fvarId, .clo (altVars d.params) d.value δ) :: δ) e k →
      Impl σ X δ e (.jp d k)
  /-- `cases` on an eliminator spine, possibly in a context `F`: each alternative computes `F`
  of the minor premise of its constructor applied to the fields and the remaining arguments. -/
  | cases {δ F c us iv m minors rest} {as : List Expr} {cs : Cases .pure} :
      elimView σ c as = some (iv, m, minors, rest) →
      KConv σ X (look δ cs.discr) m →
      (∀ alt ∈ cs.alts.toList,
        AltImpl σ X δ F cs.discr iv minors rest (altCtors cs.alts.toList) alt) →
      Impl σ X δ (wrapF F (mkAppN (.const c us) as.toArray)) (.cases cs)
/-- An alternative computes the minor premise of its constructor, applied to its fields and to
erased variables for the induction hypotheses of a recursor (`ihs`; the code of a `cases` has
none, so the minor premise may use them only where LCNF erases); inside it the discriminant `x`
also stands for the constructor applied to the fields (`Den.either`). A default alternative
computes the minor premises of the constructors without an alternative, applied to some variables.
-/
inductive AltImpl (σ : EvalEnv) (X : Aux) : DEnv → Option Expr → FVarId → InductiveVal →
    List Expr → List Expr → List Name → Alt .pure → Prop
  | alt {δ F x iv minors rest cov ctor ps code h k minor} (ihs : List FVarId) :
      iv.ctors.idxOf? ctor = some k → minors[k]? = some minor →
      (∀ y ∈ ihs, X.ers.contains y = true) →
      Impl σ X ((x, .either (look δ x) (.const ctor (List.replicate iv.numParams .erased ++
          (altVars ps).map Den.var))) :: δ)
        (wrapF F (mkAppN minor ((altVars ps).map Expr.fvar ++ ihs.map Expr.fvar ++ rest).toArray))
        code →
      AltImpl σ X δ F x iv minors rest cov (.alt ctor ps code h)
  | dflt {δ F x iv minors rest cov code} (xs : Nat → List FVarId) :
      (∀ k ctor minor, iv.ctors[k]? = some ctor → ctor ∉ cov → minors[k]? = some minor →
        Impl σ X δ (wrapF F (mkAppN minor ((xs k).map Expr.fvar ++ rest).toArray)) code) →
      AltImpl σ X δ F x iv minors rest cov (.default code)
/-- The term `e`, opened with the variables `ps` (its λs instantiated, or η-expanded), is
implemented by `c`. -/
inductive OpenImpl (σ : EvalEnv) (X : Aux) : DEnv → List FVarId → Expr → Code .pure → Prop
  | nil {δ e c} : Impl σ X δ e c → OpenImpl σ X δ [] e c
  | lam {δ p ps n A b bi c} : OpenImpl σ X δ ps (b.instantiate1' (.fvar p)) c →
      OpenImpl σ X δ (p :: ps) (.lam n A b bi) c
  | eta {δ p ps e c} : OpenImpl σ X δ ps (.app e (.fvar p)) c → OpenImpl σ X δ (p :: ps) e c
/-- A denotation matches a kernel term. -/
inductive KConv (σ : EvalEnv) (X : Aux) : Den → Expr → Prop
  | step {d e e'} : headStep σ e = some e' → KConv σ X d e' → KConv σ X d e
  | irr {e} : irrB σ e = true → KConv σ X .erased e
  | ersVar {p} : X.ers.contains p = true → KConv σ X .erased (.fvar p)
  | var {x} : KConv σ X (.var x) (.fvar x)
  | natLit {n} : KConv σ X (.lit (.nat n)) (.lit (.natVal n))
  | strLit {s} : KConv σ X (.lit (.str s)) (.lit (.strVal s))
  | const {c c' us ds} {es : List Expr} : SameConst X c c' → KConvL σ X ds es →
      KConv σ X (.const c ds) (mkAppN (.const c' us) es.toArray)
  | proj {S i d e} : KConv σ X d e → KConv σ X (.proj S i d) (.proj S i e)
  | projFn {S i d p us np s} {ps : List Expr} : projFnOf σ p = some (S, i, np) →
      ps.length = np → KConv σ X d s →
      KConv σ X (.proj S i d) (mkAppN (.const p us) (ps ++ [s]).toArray)
  | projFnApp {S i d p us np s ds} {ps rest : List Expr} : projFnOf σ p = some (S, i, np) →
      ps.length = np → KConv σ X d s → KConvL σ X ds rest →
      KConv σ X (.app (.proj S i d) ds) (mkAppN (.const p us) (ps ++ s :: rest).toArray)
  | app {f g ds} {es : List Expr} : es ≠ [] → KConv σ X f g → KConvL σ X ds es →
      KConv σ X (.app f ds) (mkAppN g es.toArray)
  /-- A closure applied to exactly its parameters: its code with the parameters bound. -/
  | beta {ps ds body δ e} : ps.length = ds.length → Impl σ X (ps.zip ds ++ δ) e body →
      KConv σ X (.app (.clo ps body δ) ds) e
  | clo {ps body δ e} : OpenImpl σ X δ ps e body → KConv σ X (.clo ps body δ) e
  /-- δ of an alias (`aliasOf`) on the side of the code. -/
  | alias {c c' ds e} : aliasOf σ c = some c' → KConv σ X (.const c' ds) e →
      KConv σ X (.const c ds) e
  | eitherL {d d' e} : KConv σ X d e → KConv σ X (.either d d') e
  | eitherR {d d' e} : KConv σ X d' e → KConv σ X (.either d d') e
/-- Argument by argument. -/
inductive KConvL (σ : EvalEnv) (X : Aux) : List Den → List Expr → Prop
  | nil : KConvL σ X [] []
  | cons {d e ds es} : KConv σ X d e → KConvL σ X ds es → KConvL σ X (d :: ds) (e :: es)
end

/-- A declaration's code implements a kernel term (its value or pre-definition), opened with the
declaration's parameters. -/
def ImplDecl (σ : EvalEnv) (X : Aux) (e : Expr) (d : Decl .pure) : Prop :=
  ∃ body, d.value = .code body ∧ OpenImpl σ X [] (d.params.toList.map (·.fvarId)) e body

/-! ## The checker -/

/-- The head and the arguments of a term. -/
def spine : Expr → Expr × List Expr
  | .app f a => ((spine f).1, (spine f).2 ++ [a])
  | e => (e, [])

theorem spine_foldl : ∀ e : Expr, (spine e).2.foldl .app (spine e).1 = e
  | .app f a => by
    simp only [spine, List.foldl_append, List.foldl_cons, List.foldl_nil, spine_foldl f]
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .lam .. | .forallE .. | .letE ..
  | .lit _ | .mdata .. | .proj .. => rfl

/-- The constant spine `c.{us} es` of a term, if it is one. -/
def constSpine? (e : Expr) : Option (Name × List Level × List Expr) :=
  match spine e with
  | (.const c us, as) => some (c, us, as)
  | _ => none

/-- Replace the occurrences of the closed term `m` in `e` by the bound variable of the binder
just outside `e`. -/
def abstractOcc (m : Expr) : Expr → Nat → Expr
  | e, d =>
    if e == m then .bvar d else
    match e with
    | .app f a => .app (abstractOcc m f d) (abstractOcc m a d)
    | .lam n A b bi => .lam n (abstractOcc m A d) (abstractOcc m b (d + 1)) bi
    | .forallE n A b bi => .forallE n (abstractOcc m A d) (abstractOcc m b (d + 1)) bi
    | .letE n T v b nd => .letE n (abstractOcc m T d) (abstractOcc m v d) (abstractOcc m b (d + 1)) nd
    | .mdata k b => .mdata k (abstractOcc m b d)
    | .proj S i b => .proj S i (abstractOcc m b d)
    | e => e.liftLooseBVars' d 1

/-- The candidates for the scrutinee of a non-tail match: constant spines in the application
spines of `e` (not under binders), left to right, other than `e` itself. -/
partial def scrutCands (e : Expr) : List Expr :=
  let rec go (top : Bool) (e : Expr) : List Expr :=
    match e with
    | .app .. =>
      let args := e.getAppArgs.toList
      let inner := args.flatMap (go false)
      if !top && (e.getAppFn.isConst || e.getAppFn.isLambda) then inner ++ [e] else inner
    | .proj _ _ b => go false b
    | .mdata _ b => go top b
    | _ => []
  go true e

/-- Structural equality of levels (`false` on metavariables). -/
def levelEqB : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEqB a b
  | .max a b, .max c d => levelEqB a c && levelEqB b d
  | .imax a b, .imax c d => levelEqB a c && levelEqB b d
  | .param a, .param b => decide (a = b)
  | _, _ => false

def levelsEqB : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEqB a b && levelsEqB as bs
  | _, _ => false

def biEqB : BinderInfo → BinderInfo → Bool
  | .default, .default | .implicit, .implicit | .strictImplicit, .strictImplicit
  | .instImplicit, .instImplicit => true
  | _, _ => false

theorem biEqB_eq : ∀ {a b : BinderInfo}, biEqB a b = true → a = b := by
  intro a b h; cases a <;> cases b <;> first | rfl | simp [biEqB] at h

/-- Structural equality of terms (`false` on metavariables and metadata), with a proof of
soundness (`exprEqB_eq`); `==` on `Expr` is opaque to proofs. -/
def exprEqB : Expr → Expr → Bool
  | .bvar i, .bvar j => decide (i = j)
  | .fvar x, .fvar y => decide (x.name = y.name)
  | .sort u, .sort v => levelEqB u v
  | .const c us, .const d vs => decide (c = d) && levelsEqB us vs
  | .app f a, .app g b => exprEqB f g && exprEqB a b
  | .lam n A b bi, .lam n' A' b' bi' =>
    decide (n = n') && exprEqB A A' && exprEqB b b' && biEqB bi bi'
  | .forallE n A b bi, .forallE n' A' b' bi' =>
    decide (n = n') && exprEqB A A' && exprEqB b b' && biEqB bi bi'
  | .letE n T v b nd, .letE n' T' v' b' nd' =>
    decide (n = n') && exprEqB T T' && exprEqB v v' && exprEqB b b' && decide (nd = nd')
  | .lit (.natVal a), .lit (.natVal b) => decide (a = b)
  | .lit (.strVal a), .lit (.strVal b) => decide (a = b)
  | .proj S i e, .proj S' i' e' => decide (S = S') && decide (i = i') && exprEqB e e'
  | _, _ => false

theorem levelEqB_eq : ∀ {a b : Level}, levelEqB a b = true → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => by rw [levelEqB_eq (a := a) (b := b) h]
  | .max a b, .max c d, h => by
    simp only [levelEqB, Bool.and_eq_true] at h
    rw [levelEqB_eq h.1, levelEqB_eq h.2]
  | .imax a b, .imax c d, h => by
    simp only [levelEqB, Bool.and_eq_true] at h
    rw [levelEqB_eq h.1, levelEqB_eq h.2]
  | .param a, .param b, h => by simp only [levelEqB, decide_eq_true_eq] at h; rw [h]
  | .zero, .succ _, h | .zero, .max .., h | .zero, .imax .., h | .zero, .param _, h
  | .zero, .mvar _, h | .succ _, .zero, h | .succ _, .max .., h | .succ _, .imax .., h
  | .succ _, .param _, h | .succ _, .mvar _, h | .max .., .zero, h | .max .., .succ _, h
  | .max .., .imax .., h | .max .., .param _, h | .max .., .mvar _, h | .imax .., .zero, h
  | .imax .., .succ _, h | .imax .., .max .., h | .imax .., .param _, h | .imax .., .mvar _, h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max .., h | .param _, .imax .., h
  | .param _, .mvar _, h | .mvar _, _, h => by simp [levelEqB] at h

theorem levelsEqB_eq : ∀ {as bs : List Level}, levelsEqB as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [levelsEqB, Bool.and_eq_true] at h
    rw [levelEqB_eq h.1, levelsEqB_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [levelsEqB] at h

theorem exprEqB_eq : ∀ {a b : Expr}, exprEqB a b = true → a = b := by
  intro a
  induction a with
  | bvar i => intro b h; cases b <;> simp_all [exprEqB]
  | fvar x =>
    intro b h; cases b <;> simp only [exprEqB, decide_eq_true_eq, reduceCtorEq] at h
    rename_i y; cases x; cases y; simp only at h; rw [h]
  | mvar _ => intro b h; cases b <;> simp_all [exprEqB]
  | sort u => intro b h; cases b <;> simp_all [exprEqB]; exact levelEqB_eq h
  | const c us => intro b h; cases b <;> simp_all [exprEqB]; exact levelsEqB_eq h.2
  | app f a ihf iha =>
    intro b h; cases b <;> simp only [exprEqB, Bool.and_eq_true, reduceCtorEq] at h
    rw [ihf h.1, iha h.2]
  | lam n A b bi ihA ihb =>
    intro e h; cases e <;> simp only [exprEqB, Bool.and_eq_true, decide_eq_true_eq,
      reduceCtorEq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [h1, ihA h2, ihb h3, biEqB_eq h4]
  | forallE n A b bi ihA ihb =>
    intro e h; cases e <;> simp only [exprEqB, Bool.and_eq_true, decide_eq_true_eq,
      reduceCtorEq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [h1, ihA h2, ihb h3, biEqB_eq h4]
  | letE n T v b nd ihT ihv ihb =>
    intro e h; cases e <;> simp only [exprEqB, Bool.and_eq_true, decide_eq_true_eq,
      reduceCtorEq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    rw [h1, ihT h2, ihv h3, ihb h4, h5]
  | lit l =>
    intro b h
    cases b
    case lit l' =>
      cases l <;> cases l' <;> simp only [exprEqB, decide_eq_true_eq, reduceCtorEq] at h <;>
        rw [h]
    all_goals (cases l <;> simp [exprEqB] at h)
  | mdata _ _ _ => intro b h; cases b <;> simp_all [exprEqB]
  | proj S i e ih =>
    intro b h; cases b <;> simp only [exprEqB, Bool.and_eq_true, decide_eq_true_eq,
      reduceCtorEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, h2, ih h3]

/-- The β-expansion of `e` at `m`: `(F, m)` with `F m` β-equal to `e`, checked. -/
def expandAt (e m : Expr) : Option (Expr × Expr) :=
  let b := abstractOcc m e 0
  if exprEqB (b.instantiate1' m) e then some (.lam `y (.sort .zero) b .default, m) else none

/-- The β-expansions of `e` at its candidates. -/
def expansions (e : Expr) : List (Expr × Expr) :=
  (scrutCands e).filterMap (expandAt e)

/-- The term is an eliminator spine. -/
def isElim (σ : EvalEnv) (e : Expr) : Bool :=
  match constSpine? e with
  | some (c, _, as) => (elimView σ c as).isSome
  | none => false

/-- The term steps to an eliminator spine in at most `k` head steps. -/
def reachesElim (σ : EvalEnv) : Nat → Expr → Bool
  | 0, e => isElim σ e
  | k + 1, e => isElim σ e || match headStep σ e with
    | some e' => reachesElim σ k e'
    | none => false

/-- The candidates for the scrutinee of a non-tail match, at most 48: for an eliminator spine,
those inside its major premise first (call by value evaluates the major first). -/
def pickCands (σ : EvalEnv) (e : Expr) : List Expr :=
  let major : List Expr := match constSpine? e with
    | some (c, _, as) => match elimView σ c as with
      | some (_, mj, _, _) => scrutCands mj ++ [mj]
      | none => []
    | none => []
  (major ++ scrutCands e).take 48

/-- A cheap test that a denotation may match a kernel term, on heads only (used to choose the
scrutinee of a non-tail match; the comparison itself is `checkKConv`). -/
def discrHint (σ : EvalEnv) (X : Aux) (d : Den) (e : Expr) : Bool :=
  match d with
  | .var x => match e with | .fvar y => x == y | _ => false
  | .const c _ => match (spine e).1 with
    | .const c' _ => decide (SameConst X c c') || (aliasOf σ c).isSome
    | _ => false
  | .proj S i _ => match e with
    | .proj S' i' _ => S == S' && i == i'
    | _ => match (spine e).1 with
      | .const p _ => match projFnOf σ p with
        | some (S', i', _) => S == S' && i == i'
        | none => false
      | _ => false
  | _ => true

/-- The major premise of the eliminator that `m` steps to in at most `k` head steps. -/
def elimMajor? (σ : EvalEnv) : Nat → Expr → Option Expr
  | k, e =>
    match constSpine? e with
    | some (c, _, as) => match elimView σ c as with
      | some (_, mj, _, _) => some mj
      | none => step k e
    | none => step k e
where
  step : Nat → Expr → Option Expr
    | 0, _ => none
    | k + 1, e => match headStep σ e with
      | some e' => elimMajor? σ k e'
      | none => none

/-- The heads of a denotation and a kernel term agree (the same constant up to `SameConst`):
the checker then compares them without stepping the term. -/
def headMatch (X : Aux) (d : Den) (e : Expr) : Bool :=
  match d, constSpine? e with
  | .const c _, some (c', _, _) => decide (SameConst X c c')
  | _, _ => false

/-- Numbered variables (the checker's stand-ins for fields of a default alternative and for
induction hypotheses). -/
def dummyVars (base : Name) (n : Nat) : List FVarId :=
  (List.range n).map fun j => ⟨.num base j⟩

/-- The number of fields of the `k`-th constructor. -/
def ctorFieldCount (σ : EvalEnv) (iv : InductiveVal) (k : Nat) : Nat :=
  ((iv.ctors[k]?.bind σ.ctorOf?).map (·.numFields)).getD 0

/-- The number of recursive fields of the `k`-th constructor (fields whose type is headed by the
inductive): the induction hypotheses of its minor premise in the recursor. -/
def recFieldCount (σ : EvalEnv) (iv : InductiveVal) (k : Nat) : Nat :=
  match iv.ctors[k]?.bind σ.ctorOf? with
  | some cv => match peelForalls cv.numParams cv.type with
    | some t => go cv.numFields t
    | none => 0
  | none => 0
where
  go : Nat → Expr → Nat
    | 0, _ => 0
    | n + 1, .forallE _ d b _ => (if d.getAppFn.constName? = some iv.name then 1 else 0) + go n b
    | _ + 1, _ => 0

/-- The variables a default alternative opens the `k`-th minor premise with: its fields and, for a
recursor, its induction hypotheses. -/
def dfltVars (σ : EvalEnv) (iv : InductiveVal) (recE : Bool) (k : Nat) : List FVarId :=
  dummyVars `_keq_dflt (ctorFieldCount σ iv k + if recE then recFieldCount σ iv k else 0)

def pairsAll (f : Den → Expr → Bool) (ds : List Den) (es : List Expr) : Bool :=
  ds.length == es.length && (ds.zip es).all fun p => f p.1 p.2

mutual
def checkImpl (σ : EvalEnv) (X : Aux) : Nat → DEnv → Expr → Code .pure → Bool
  | 0, _, _, _ => false
  | n + 1, δ, e, c =>
    match c with
    | .let d k => checkImpl σ X n ((d.fvarId, letDen δ d.value) :: δ) e k
    | .fun d k _ => checkImpl σ X n ((d.fvarId, .clo (altVars d.params) d.value δ) :: δ) e k
    | .jp d k => checkImpl σ X n ((d.fvarId, .clo (altVars d.params) d.value δ) :: δ) e k
    | .return x => checkKConv σ X n (look δ x) e ||
        (match headStep σ e with | some e' => checkImpl σ X n δ e' c | none => false)
    | .jmp j args => checkKConv σ X n (mkAppD (look δ j) (args.toList.map (argDen δ))) e ||
        (match headStep σ e with | some e' => checkImpl σ X n δ e' c | none => false)
    | .cases cs =>
      -- the checker commits: an eliminator spine is compared, else the head is stepped; if
      -- neither applies or the comparison fails, the scrutinee of a non-tail match is the first
      -- candidate (`expansions`) that steps to an eliminator whose major premise matches the
      -- discriminant
      -- thunks: Lean evaluates `let` eagerly
      let viaPick : Unit → Bool := fun _ =>
        match (pickCands σ e).findSome? fun m => match elimMajor? σ 4 m with
          | some mj => if discrHint σ X (look δ cs.discr) mj then expandAt e m else none
          | none => none with
        | some (F, m) => checkCasesCtx σ X n δ F m cs
        | none => false
      let majorOk : Bool := match constSpine? e with
        | some (c, _, as) => match elimView σ c as with
          | some (_, mj, _, _) => discrHint σ X (look δ cs.discr) mj
          | none => false
        | none => false
      if isElim σ e then (if majorOk then checkCases σ X n δ none e cs else viaPick ())
      else match headStep σ e with
        | some e' => checkImpl σ X n δ e' c
        | none => viaPick ()
    | _ => false
/-- `cases` on `F m`, stepping `m` until it is an eliminator spine. -/
def checkCasesCtx (σ : EvalEnv) (X : Aux) : Nat → DEnv → Expr → Expr → Cases .pure → Bool
  | 0, _, _, _, _ => false
  | n + 1, δ, F, m, cs =>
    if isElim σ m then checkCases σ X n δ (some F) m cs
    else match headStep σ m with
      | some m' => checkCasesCtx σ X n δ F m' cs
      | none => false
def checkCases (σ : EvalEnv) (X : Aux) : Nat → DEnv → Option Expr → Expr → Cases .pure → Bool
  | 0, _, _, _, _ => false
  | n + 1, δ, F, e, cs =>
    match constSpine? e with
    | some (c, _, as) =>
      match elimView σ c as with
      | some (iv, m, minors, rest) =>
        checkKConv σ X n (look δ cs.discr) m &&
        cs.alts.toList.all (checkAlt σ X n δ F cs.discr (σ.casesOn? c).isNone iv minors rest
          (altCtors cs.alts.toList))
      | none => false
    | none => false
def checkAlt (σ : EvalEnv) (X : Aux) : Nat → DEnv → Option Expr → FVarId → Bool →
    InductiveVal → List Expr → List Expr → List Name → Alt .pure → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | n + 1, δ, F, x, recE, iv, minors, rest, _, .alt ctor ps code _ =>
    match iv.ctors.idxOf? ctor with
    | some k => match minors[k]? with
      | some minor =>
        let ihs := dummyVars `_keq_ih (if recE then recFieldCount σ iv k else 0)
        ihs.all (X.ers.contains ·) &&
        checkImpl σ X n ((x, .either (look δ x) (.const ctor (List.replicate iv.numParams .erased ++
            (altVars ps).map Den.var))) :: δ)
          (wrapF F (mkAppN minor ((altVars ps).map Expr.fvar ++ ihs.map Expr.fvar ++ rest).toArray))
          code
      | none => false
    | none => false
  | n + 1, δ, F, _, recE, iv, minors, rest, cov, .default code =>
    (List.range iv.ctors.length).all fun k =>
      match iv.ctors[k]? with
      | some ctor => if ctor ∈ cov then true else
        match minors[k]? with
        | some minor => checkImpl σ X n δ (wrapF F (mkAppN minor
            ((dfltVars σ iv recE k).map Expr.fvar ++ rest).toArray)) code
        | none => true
      | none => true
  | _ + 1, _, _, _, _, _, _, _, _, _ => false
def checkOpen (σ : EvalEnv) (X : Aux) : Nat → DEnv → List FVarId → Expr → Code .pure → Bool
  | 0, _, _, _, _ => false
  | n + 1, δ, [], e, c => checkImpl σ X n δ e c
  | n + 1, δ, p :: ps, e, c =>
    match e with
    | .lam _ _ b _ => checkOpen σ X n δ ps (b.instantiate1' (.fvar p)) c
    | _ => checkOpen σ X n δ ps (.app e (.fvar p)) c
def checkKConv (σ : EvalEnv) (X : Aux) : Nat → Den → Expr → Bool
  | 0, _, _ => false
  | n + 1, d, e =>
    let direct : Bool := match d with
      | .erased => irrB σ e || (match e with | .fvar p => X.ers.contains p | _ => false)
      | .var x => exprEqB e (.fvar x)
      | .lit (.nat k) => exprEqB e (.lit (.natVal k))
      | .lit (.str s) => exprEqB e (.lit (.strVal s))
      | .lit _ => false
      | .const c ds =>
        (match constSpine? e with
          | some (c', _, es) => decide (SameConst X c c') &&
              pairsAll (fun d e => checkKConv σ X n d e) ds es
          | none => false) ||
        (match aliasOf σ c with
          | some c' => checkKConv σ X n (.const c' ds) e
          | none => false)
      | .proj S i d =>
        (match e with
          | .proj S' i' e' => S == S' && i == i' && checkKConv σ X n d e'
          | _ => false) ||
        (match constSpine? e with
          | some (p, _, es) => match projFnOf σ p with
            | some (S', i', np) => S == S' && i == i' && es.length == np + 1 &&
                (match es[np]? with | some s => checkKConv σ X n d s | none => false)
            | none => false
          | none => false)
      | .app f ds =>
        (match f, constSpine? e with
          | .proj S i d0, some (p, _, es) => match projFnOf σ p with
            | some (S', i', np) => S == S' && i == i' && es.length == np + 1 + ds.length &&
                (match es[np]? with | some s => checkKConv σ X n d0 s | none => false) &&
                pairsAll (fun d e => checkKConv σ X n d e) ds (es.drop (np + 1))
            | none => false
          | _, _ => false) ||
        (!ds.isEmpty && ds.length ≤ (spine e).2.length &&
          checkKConv σ X n f (((spine e).2.take ((spine e).2.length - ds.length)).foldl .app
            (spine e).1) &&
          pairsAll (fun d e => checkKConv σ X n d e) ds
            ((spine e).2.drop ((spine e).2.length - ds.length))) ||
        (match f with
          | .clo ps body δ' => ps.length == ds.length && checkImpl σ X n (ps.zip ds ++ δ') e body
          | _ => false)
      | .clo ps body δ => checkOpen σ X n δ ps e body
      | .either d d' => checkKConv σ X n d e || checkKConv σ X n d' e
    direct || (!headMatch X d e && match headStep σ e with
      | some e' => checkKConv σ X n d e'
      | none => false)
end

end LcnfProof.Keq
