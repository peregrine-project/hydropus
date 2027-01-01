import Middle.Inline.Hyd.LcnfCast

/-!
# Does the program have a value in the semantics of the theorems?

The theorems of both fronts have the premise that the source has a value: `SrcEvalMA` on the kernel front, `SrcEval` on the front `.compiler`. A program can run and have
none. `hasValue?` follows the rules of the semantics (`SrcEvalX`, `NestFront/EvalX.lean`), and where no rule applies it stops and says at which construct. It decides whether
`validate` says that a theorem applies. It is one check for all sources and both fronts, and has no list of names: what has no value is what no rule covers.

A function with a compiled body is unfolded under a condition, which depends on the theorem (`Calls`):

* `typed`: the call is convertible to the body in the typed environment of the theorem (`SrcConv`). Each call is asked, of a decision with a soundness theorem (`convOracle`). If it does not
  accept, the call is refused if the head reduction of Lean's kernel stops at an axiom, or opaque constant, that is no proof (`kernelHead`), for a kernel value that rests
  on one does not reduce. This is `Classical.choice` for well-founded recursion and `partial_fixpoint`, and the recursor of `Acc` where the theorem has it as an axiom. Else the
  test does not decide, and gives no number; it goes on only to find a call without a value.
* `conv`: the same condition where there is no typed environment yet: `kernelHead` alone looks at the calls. The answer is preliminary.
* `trees`: the arguments fit the case distinctions of the function (`Takes`), for a program with nested types.

A run has a limit, on its steps and its depth. If it is reached, `hasValue?` gives the parts without a value that the program contains (`partsOf`).

**This is a test and not a theorem**: nothing is proved about it, and no theorem uses it. The evaluators `evalMA`, `evalRC` have soundness theorems and give the value for the theorems, but
they do not have all rules, and take exponential time where a rule is missing. The test says whether they have the rules of the run (`plain`). In unary arithmetic an operation on two
literals is computed at once here, while its derivation in `SrcEval` can be as long as the number. Its value there is built from constructors and is no literal. The two differ only
where a rule compares terms, and there the run starts again with these forms (`exact`).
-/

open Lean Erasure EraseProof
open Middle.FrontProg.Closed (FrontSrc)
open Pipeline.Spec (kernelOp?)
open EraseProof.Machine (resExprA litEqB)
open Middle.ComposeK.Iface15 (atomSpineMA ctorStmtB)

namespace Middle.Inline.Hyd.HasValue

/-- The condition for the unfolding of a function with a compiled body. -/
inductive Calls where
  | conv
  | typed (accepts : Name → List Level → List Lean.Expr → Bool)
  | trees (ts : List (Name × Nat × NestFront.LTree))

/-- A function that a run can reach and that has a part without a value. -/
structure Part where
  name : Name
  why : String
  /-- No call of the function has a value. -/
  never : Bool

/-- The answer of `hasValue?`. -/
inductive Answer where
  /-- The value is a number. In unary arithmetic `cost` is the size of the numbers in the operations that were computed at once, else `0`. `plain` says that the evaluators
  with a soundness theorem have the rules that the run used. -/
  | number (n cost : Nat) (plain : Bool)
  /-- There is a value, and it is no number: a function, or a program with operations. Its body has not been run. -/
  | other (parts : List Part)
  /-- No rule applies at a construct that the run comes to. -/
  | no (why : String)
  /-- The run comes to a call that the test does not decide. -/
  | undecided (why : String)
  /-- The run is longer than the limit. -/
  | long (parts : List Part)

/-- What a constant does at the head of a term. -/
inductive Kind where
  | ctor (cv : ConstructorVal)
  | cases (iv : InductiveVal)
  | recr (rv : RecursorVal)
  | quot (qv : QuotVal)
  | fn (ci : ConstantInfo) (pre : Lean.Expr) (arity : Nat)
  | defn (ci : ConstantInfo) (value : Lean.Expr)
  | atom
  | none (why : String)

/-! ## Kernel values that do not reduce -/

/-- The type of a proof: under its binders a proposition, also through definitions. -/
def isProofType (view : EnvView) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | k + 1, t => match t with
    | .forallE _ _ b _ => isProofType view (k + 1) b
    | .mdata _ b => isProofType view (k + 1) b
    | t => match t.getAppFn with
      | .const c _ => match view.find? c with
        | some (.inductInfo iv) => propEnd iv.type
        | some (.axiomInfo a) => propEnd a.type
        | some (.defnInfo d) => propEnd d.type || isProofType view k (d.value.getAppFn.beta t.getAppArgs |> body)
        | _ => false
      | _ => false
termination_by k t => (k, sizeOf t)
where
  propEnd : Lean.Expr → Bool
    | .forallE _ _ b _ => propEnd b
    | .mdata _ b => propEnd b
    | .sort l => l.isZero
    | _ => false
  body : Lean.Expr → Lean.Expr
    | .lam _ _ b _ => body b
    | e => e

/-- The constants that `e` comes to through values of definitions, and not through types of binders or proofs. `stop` are not entered. -/
partial def reach (view : EnvView) (stop : List Name) (e : Lean.Expr) (acc : NameSet) : NameSet :=
  (valueConsts e {}).toList.foldl (init := acc) fun acc c =>
    if acc.contains c || stop.contains c then acc else
      let acc := acc.insert c
      match view.find? c with
      | some (.defnInfo d) => reach view stop d.value acc
      | _ => acc

/-- An axiom, or an opaque constant, that is no proof. -/
def isData (view : EnvView) (c : Name) : Bool := match view.find? c with
  | some (.axiomInfo a) => !isProofType view 8 a.type
  | some (.opaqueInfo o) => !isProofType view 8 o.type
  | _ => false

/-- What the value of a function says about the axioms, or opaque constants, that are no proofs. -/
inductive Rests where
  /-- It comes to none. So the head reduction of a call stops at none, and `kernelHead` need not run. -/
  | none
  /-- It comes to one by another way than the constants of the compiled body, as the value of a function by well-founded recursion does. If a call stops there, it does not
  reduce to the body. -/
  | own
  /-- It comes to them by the constants of the compiled body alone, for instance by a call of another function. Where a call stops there, the body may stop there too. -/
  | shared
deriving BEq

def restsOf (view : EnvView) (ci : ConstantInfo) (pre : Lean.Expr) : Rests :=
  let own := match ci with
    | .defnInfo d => List.cons d.name d.all
    | ci => List.cons ci.name List.nil
  match ci.value? with
  | none => .none
  | some v =>
    let all := (reach view List.nil v {}).toList.filter (isData view)
    if all.isEmpty then .none else
      let direct := (valueConsts pre {}).toList
      let others := (reach view (direct.filter (!own.contains ·)) v {}).toList.filter (isData view)
      if others.isEmpty then .shared else .own

/-- Where the head reduction of Lean's kernel ends. -/
inductive Head where
  /-- A value, or a term that waits for a variable or a proof. -/
  | term (e : Lean.Expr)
  /-- An axiom, or opaque constant, that is no proof. -/
  | stops (c : Name)
  | limit
deriving Inhabited

/-- A constructor with its fields, where the parameters are `n`; a literal is one of `Nat`. -/
def fieldsOf (view : EnvView) (e : Lean.Expr) : Option (Name × Array Lean.Expr) := match e with
  | .lit (.natVal 0) => some (``Nat.zero, #[])
  | .lit (.natVal (n + 1)) => some (``Nat.succ, #[.lit (.natVal n)])
  | e => match e.getAppFn with
    | .const c _ => match view.find? c with
      | some (.ctorInfo cv) => if e.getAppNumArgs == cv.numParams + cv.numFields then some (c, e.getAppArgs.extract cv.numParams e.getAppNumArgs) else none
      | _ => none
    | _ => none

/-- **The head reduction of Lean's kernel** over the declarations of `view`, with a limit on the steps. It is lazy, and a function has its kernel value, not its compiled body. -/
partial def kernelHead (view : EnvView) (e : Lean.Expr) : StateM Nat Head := do
  if (← get) == 0 then return .limit
  modify (· - 1)
  match e with
  | .mdata _ e => kernelHead view e
  | .letE _ _ v b _ => kernelHead view (b.instantiate1 v)
  | .proj S i x => match ← kernelHead view x with
    | .term v => match (fieldsOf view v).bind (·.2[i]?) with
      | some f => kernelHead view f
      | none => return .term (.proj S i v)
    | r => return r
  | .app .. | .const .. =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .lam .. => kernelHead view e.headBeta
    | .const c us => match view.find? c with
      | some (.defnInfo d) => kernelHead view ((d.value.instantiateLevelParams d.levelParams us).beta args)
      | some (.recInfo rv) =>
        let first := rv.numParams + rv.numMotives + rv.numMinors
        let some major := args[first + rv.numIndices]? | return .term e
        let rest := args.extract (first + rv.numIndices + 1) args.size
        let next (r : RecursorRule) (fs : Array Lean.Expr) : Lean.Expr :=
          (r.rhs.instantiateLevelParams rv.levelParams us).beta (args.extract 0 first ++ fs ++ rest)
        if rv.k then if let some r := rv.rules.head? then return ← kernelHead view (next r #[])
        match ← kernelHead view major with
        | .term v => match fieldsOf view v with
          | some (k, fs) => match rv.rules.find? (·.ctor == k) with
            | some r => kernelHead view (next r fs)
            | none => return .term e
          | none => return .term e
        | r => return r
      | some (.quotInfo qv) => match qv.kind, args[3]?, args[5]? with
        | .lift, some f, some q => match ← kernelHead view q with
          | .term v => if v.getAppFn.isConstOf ``Quot.mk && v.getAppNumArgs == 3 then kernelHead view (mkAppN (.app f v.appArg!) (args.extract 6 args.size)) else return .term e
          | r => return r
        | _, _, _ => return .term e
      | _ => return if isData view c then .stops c else .term e
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ | .forallE .. => return .term e
    | f => match ← kernelHead view f with
      | .term (.lam x t b i) => kernelHead view ((Lean.Expr.lam x t b i).beta args)
      | .term g => return .term (mkAppN g args)
      | r => return r
  | e => return .term e

/-- The steps of `kernelHead` for one call. -/
def headSteps : Nat := 20000

/-- Where the head reduction of `e` ends, with a limit on the steps. A number is reduced to its last successor. -/
partial def endOf (view : EnvView) (e : Lean.Expr) : StateM Nat Head := do
  match ← kernelHead view e with
  | .term v => match v with
    | .app (.const c _) a => if c == ``Nat.succ then endOf view a else return .term v
    | _ => return .term v
  | r => return r

/-- **The axiom, or opaque constant, on which the recursion of a function rests**: the head reduction of a call with variables for the arguments stops at it. So Lean's kernel reduces
no call of the function. -/
def restsOn? (view : EnvView) (ci : ConstantInfo) (pre : Lean.Expr) : Option Name :=
  if restsOf view ci pre != .own then none else
    ci.value?.bind fun v => match ((endOf view (v.beta ((Array.range (lamArity pre)).map fun i => .fvar ⟨.num `_hasValue i⟩))).run headSteps).1 with
      | .stops c => some c
      | _ => none

/-! ## The run -/

structure Ctx where
  src : FrontSrc
  /-- The environment of `src`. It is made once: `envOf` goes through all declarations. -/
  σ : EvalEnv
  /-- Unary arithmetic: the front `.compiler`. -/
  unary : Bool
  calls : Calls
  steps : Nat
  /-- In unary arithmetic no operation is computed at once, and a number has the form that it has in the semantics. -/
  exact : Bool := false

/-- The steps of `kernelHead` in a run. -/
def allHeadSteps : Nat := 1000000

structure State where
  steps : Nat := 0
  cost : Nat := 0
  kinds : Std.HashMap Name Kind := {}
  rests : Std.HashMap Name Rests := {}
  recs : Std.HashMap Name (Except String (List Bool)) := {}
  /-- The calls of recursive functions that satisfy the condition. -/
  seen : Std.HashSet Lean.Expr := {}
  /-- The steps that are left for `kernelHead`. -/
  head : Nat := allHeadSteps
  /-- The first call that the test does not decide. -/
  doubt : Option String := none
  /-- In unary arithmetic: a literal stands for a number that has another form in the semantics. -/
  short : Bool := false
  plain : Bool := true

/-- Where a run stops. -/
inductive Stop where
  | limit
  | stuck (why : String)
  | undecided (why : String)
  /-- A rule compares terms, and a literal stands for another form of its number. -/
  | forms

abbrev M := ReaderT Ctx (StateT State (Except Stop))

def stuck {α : Type} (cur : Name) (why : String) : M α :=
  throw (.stuck (if cur.isAnonymous then why else s!"{why}, in `{cur}`"))

/-- The bound on the depth of the run, for the stack. -/
def maxDepth : Nat := 2000

def kindOf (c : Name) : M Kind := do
  if let some k := (← get).kinds[c]? then return k
  let σ := (← read).σ
  let view := (← read).src.view
  let k : Kind := match NestFront.recBody? σ c, σ.unfold? c, σ.casesOn? c, findDecl σ.decls c with
    | some (ci, pre), _, _, _ => .fn ci pre (lamArity pre)
    | none, some (ci, v), _, _ => .defn ci v
    | none, none, some iv, _ => .cases iv
    | none, none, none, some (.ctorInfo cv) => .ctor cv
    | none, none, none, some (.recInfo rv) => .recr rv
    | none, none, none, some (.quotInfo qv) => if σ.isAtom c then .atom else .quot qv
    | none, none, none, some (.axiomInfo a) => if σ.isAtom c then .atom else
      if isProofType view 8 a.type then .none s!"the proof `{c}` is an axiom in the program, as a theorem of an imported `module` is, and an axiom has a value only if its statement is an \
        inductive proposition"
      else .none s!"`{c}` is an axiom, or is computed outside Lean's logic"
    | none, none, none, some (.opaqueInfo _) => if σ.isAtom c then .atom else .none s!"`{c}` is an opaque constant"
    | none, none, none, some _ => if σ.isAtom c then .atom else .none s!"the semantics has no rule for `{c}`"
    | none, none, none, none => .none s!"`{c}` is not declared"
  modify fun s => { s with kinds := s.kinds.insert c k }
  return k

/-- The number of different calls that are checked in the typed environment. -/
def maxCalls : Nat := 2000

/-- What `kernelHead` says about a call. -/
inductive Look where
  | fine
  /-- The call does not reduce to the body. -/
  | stops (c : Name)
  | open (why : String)

/-- **Where Lean's kernel stops in a call `e` of the function `ci`.** Each call is looked at: a function that computes by unfolding (`Unfold.lean`) reaches the axiom only where the
recursion is deeper than the number of unfoldings. -/
def lookAt (ci : ConstantInfo) (pre e : Lean.Expr) : M Look := do
  let view := (← read).src.view
  let r ← match (← get).rests[ci.name]? with
    | some r => pure r
    | none =>
      let r := restsOf view ci pre
      modify fun s => { s with rests := s.rests.insert ci.name r }
      pure r
  if r == .none then return .fine
  let all := (← get).head
  -- with a typed environment the run ends here, so the reason can cost more
  let start := if (← read).calls matches .typed _ then all else min all headSteps
  let (h, left) := (endOf view e).run start
  modify fun s => { s with head := all - (start - left) }
  match h with
  | .term _ => return .fine
  | .limit => return .open "the reduction by Lean's kernel is too long for the test"
  | .stops c => return if r == .own then .stops c else .open s!"Lean's kernel stops at `{c}`, an axiom in the program of the theorem, in the call or in the body"

/-- **The condition `SrcConv` for a call** `e` of the function `ci`, at `typed` or `conv`. A call that is not decided is noted (`State.doubt`), and the run goes on: it can come to a call
that has no value. -/
def checkCall (cur : Name) (ci : ConstantInfo) (pre e : Lean.Expr) (accepts? : Option Bool) : M Unit := do
  if (← get).seen.contains e then return
  let c := ci.name
  unless accepts? == some true do
    match ← lookAt ci pre e with
    | .stops a =>
      stuck cur s!"a call of `{c}`: Lean's kernel does not reduce it to the body of the function, for its recursion rests on `{a}`, an axiom in the program of the theorem"
    | .open why =>
      modify fun s => { s with doubt := s.doubt <|> some s!"The test does not decide whether a call of `{c}` is its body by definition: {why}" }
    | .fine =>
      if accepts?.isSome then
        let why := s!"The test does not decide whether a call of `{c}` is its body by definition: the check in the typed environment does not accept it, or is too long"
        modify fun s => { s with doubt := s.doubt <|> some why }
  modify fun s => { s with seen := s.seen.insert e }

/-- For a recursor without indices: which minor premises have their induction hypotheses about the last fields. An error says why no rule covers the recursor (`recIota`,
`recIotaMut`, `recIotaNested`). -/
def recKind (σ : EvalEnv) (rv : RecursorVal) : Except String (List Bool) := do
  let single := rv.all.length == 1 && (rv.all.head?.bind σ.indOf?).any (·.numNested == 0)
  let some rvs := σ.blockRecs? rv | throw "a recursor of a block whose other recursors are not declared"
  let fields := (rvs.flatMap (·.rules)).map (·.nfields)
  let some shape := recShape rv.numParams rv.numMotives rv.type fields | throw "a recursor whose type the semantics does not read"
  let last := shape.2.map fun mi => decide (mi.ihs.map (fun h => (h.field, h.binders)) =
    (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, List.nil))
  if shape.2.any (·.ihs.any fun h => !h.binders.isEmpty) then throw "a recursion on a field that is a function"
  unless single do
    unless last.all id do throw "a recursor of a block with an induction hypothesis that is not about the last fields"
    unless rvs.all fun r => r.numIndices == 0 && decide (recShape r.numParams r.numMotives r.type fields = some shape) do
      throw "a recursor of a block whose recursors have different types"
  return last

/-- A constructor value: the constructor and the fields. A literal is one of `Nat`. -/
def ctorOf (v : Lean.Expr) : M (Option (ConstructorVal × Array Lean.Expr)) := do
  let σ := (← read).σ
  let nat (c : Name) (fs : Array Lean.Expr) : M (Option (ConstructorVal × Array Lean.Expr)) := return match findDecl σ.decls c with
    | some (.ctorInfo cv) => some (cv, fs)
    | _ => none
  match v with
  | .lit (.natVal 0) => nat ``Nat.zero #[]
  | .lit (.natVal (n + 1)) => nat ``Nat.succ #[.lit (.natVal n)]
  | v => match v.getAppFn with
    | .const c _ => match ← kindOf c with
      | .ctor cv => if v.getAppNumArgs == cv.numParams + cv.numFields then return some (cv, v.getAppArgs.extract cv.numParams v.getAppNumArgs) else return none
      | _ => return none
    | _ => return none

/-- A neutral proof that projections build (`PropProj`). -/
def propProj (σ : EvalEnv) : Lean.Expr → Bool
  | .proj S _ e => σ.propInd S && (atomSpineMA σ e || propProj σ e)
  | .app f _ => propProj σ f
  | _ => false

/-- Whether `e` is, with its first arguments, an operation of the kernel's table that lacks some. -/
def partialOp? (f : Lean.Expr) : Option AsmNat.NatOp := match f.getAppFn with
  | .const c _ => (kernelOp? c).filter fun op => f.getAppNumArgs < op.ar
  | _ => none

def litNat? : Lean.Expr → Option Nat
  | .lit (.natVal n) => some n
  | _ => none

/-- The bound on the bits of a number that an operation makes, for the memory. -/
def maxBits : Nat := 2 ^ 24

/-- The result of an operation of the table at numbers. A power, or a shift to the left, is the only operation whose result can have more bits than its arguments together. -/
def compute (op : AsmNat.NatOp) (xs : List Nat) : M AsmNat.NatRes := do
  if (xs.map Nat.log2).sum > maxBits then throw .limit
  if let List.cons a (List.cons k List.nil) := xs then
    if (op.name == ``Nat.pow && (Nat.log2 a + 1) * k > maxBits) || (op.name == ``Nat.shiftLeft && k > maxBits) then throw .limit
  return op.f xs

mutual

/-- The value of a closed term, by the rules of the semantics. `cur` is the function whose body is run, for the message. -/
partial def eval (cur : Name) (depth : Nat) (e : Lean.Expr) : M Lean.Expr := do
  let s ← get
  if depth ≥ maxDepth || s.steps ≥ (← read).steps then throw .limit
  set { s with steps := s.steps + 1 }
  let d := depth + 1
  match e with
  | .lam .. | .sort _ | .forallE .. | .lit (.natVal _) => return e
  | .lit (.strVal _) => stuck cur "a string literal"
  | .mdata _ x => eval cur d x
  | .letE _ _ v b _ => eval cur d (b.instantiate1 (← eval cur d v))
  | .proj S i x =>
    let m ← eval cur d x
    if let some (cv, fs) ← ctorOf m then
      if cv.induct == S then
        if let some f := fs[i]? then return f
    let σ := (← read).σ
    if σ.propInd S && (atomSpineMA σ m || propProj σ m) then
      modify fun s => { s with plain := false }
      return .proj S i m
    stuck cur s!"a projection of `{S}` from a term that is no constructor"
  | .const .. | .app .. => match e.getAppFn with
    | .const c us => evalConst cur d c us e.getAppArgs
    | .mdata _ f => eval cur d (mkAppN f e.getAppArgs)
    | f => applyAll cur d (← eval cur d f) e.getAppArgs 0
  | _ => stuck cur "a term that is not closed"

/-- The value `f` applied to the arguments from the index `i` on. -/
partial def applyAll (cur : Name) (depth : Nat) (f : Lean.Expr) (args : Array Lean.Expr) (i : Nat) : M Lean.Expr := do
  let some a := args[i]? | return f
  let a ← eval cur (depth + 1) a
  match f with
  | .lam _ _ b _ => applyAll cur depth (← eval cur (depth + 1) (b.instantiate1 a)) args (i + 1)
  | _ =>
    let x ← read
    let σ := x.σ
    match partialOp? f with
    | some op =>
      let f := .app f a
      if f.getAppNumArgs < op.ar then applyAll cur depth f args (i + 1) else
        if x.unary then applyAll cur depth (← evalConst cur (depth + 1) op.name f.getAppFn.constLevels! f.getAppArgs) args (i + 1) else applyAll cur depth (← evalOp cur op f.getAppFn.constLevels! f.getAppArgs) args (i + 1)
    | none =>
      if atomSpineMA σ f || propProj σ f then applyAll cur depth (.app f a) args (i + 1) else
        stuck cur "the application of a value that is no function"

/-- An operation of the table at its values. -/
partial def evalOp (cur : Name) (op : AsmNat.NatOp) (us : List Level) (vs : Array Lean.Expr) : M Lean.Expr := do
  let some xs := vs.toList.mapM litNat? | stuck cur s!"`{op.name}` at an argument that is no literal"
  match resExprA (← read).σ op.name us xs (← compute op xs) with
  | some v => return v
  | none => stuck cur s!"the result of `{op.name}`, whose type the program does not declare as Lean does"

/-- The value of the constant `c` at the arguments. -/
partial def evalConst (cur : Name) (depth : Nat) (c : Name) (us : List Level) (args : Array Lean.Expr) : M Lean.Expr := do
  let x ← read
  let σ := x.σ
  let mut args := args
  -- a literal for a number that has another form in the semantics
  let short : M Unit := if x.unary then modify fun s => { s with short := true } else pure ()
  if c == ``Nat.zero && args.isEmpty && !x.exact then
    short
    return .lit (.natVal 0)
  if let some op := if x.exact then none else kernelOp? c then
    if args.size ≥ op.ar then
      let vs ← (args.extract 0 op.ar).mapM (eval cur depth)
      -- in unary arithmetic the operation is a function of the program, and this is a shorter way to its value
      if let some xs := vs.toList.mapM litNat? then
        let r ← compute op xs
        if let some v := resExprA σ c us xs r then
          let size := match r with
            | .nat n => n
            | .bool _ | .dec _ => 0
          if x.unary then modify fun s => { s with cost := s.cost + xs.sum + size, short := true }
          return ← applyAll cur depth v args op.ar
      unless x.unary do return ← evalOp cur op us vs
      args := vs ++ args.extract op.ar args.size
    else if !x.unary || (← kindOf c) matches .defn .. then
      -- in unary arithmetic the value is a λ, and this stands for it
      return ← applyAll cur depth (.const c us) args 0
  let whole (n : Nat) (act : Array Lean.Expr → M Lean.Expr) : M Lean.Expr := do
    if args.size < n then match σ.etaSpine? c us args.toList with
      | some e => return e
      | none => stuck cur s!"`{c}` without all its arguments"
    let v ← act (args.extract 0 n)
    if args.size == n then return v else applyAll cur depth v args n
  match ← kindOf c with
  | .none why => stuck cur why
  | .atom => applyAll cur depth (.const c us) args 0
  | .defn ci v =>
    let v := v.instantiateLevelParams ci.levelParams us
    if args.isEmpty then eval c depth v else applyAll c depth (← eval c depth v) args 0
  | .fn ci pre n =>
    if args.size < n then stuck cur s!"the recursive function `{c}` without all its arguments"
    let vs ← (args.extract 0 n).mapM (eval cur depth)
    match x.calls with
    | .conv => checkCall cur ci pre (mkAppN (.const c us) vs) none
    | .typed accepts =>
      let e := mkAppN (.const c us) vs
      unless (← get).seen.contains e do
        if (← get).seen.size ≥ maxCalls then throw (.undecided s!"The run has more than {maxCalls} different calls of recursive functions, too many to check each")
        -- after a call that is not decided no number is given, so the other calls need no check in the typed environment
        checkCall cur ci pre e (if (← get).doubt.isSome then none else some (accepts c us vs.toList))
    | .trees ts =>
      unless NestFront.takesB σ.decls (NestFront.treesFn ts) c us vs.toList do
        stuck cur s!"a call of `{c}` at arguments that its case distinctions do not cover"
    applyAll c depth (← eval c depth ((pre.instantiateLevelParams ci.levelParams us).beta vs)) args n
  | .ctor cv => whole (cv.numParams + cv.numFields) fun as => do
    let vs : Array Lean.Expr ← as.mapM (eval cur depth)
    if c == ``Nat.succ && !x.exact then
      if let some n := litNat? vs[0]! then
        short
        return .lit (.natVal (n + 1))
    return mkAppN (.const c us) vs
  | .cases iv => whole (casesArity iv) fun as => do
    let major := casesMajor iv
    let some m := as[major]? | stuck cur s!"`{c}` without all its arguments"
    let mv ← eval cur depth m
    if let some (cv, fs) ← ctorOf mv then
      if cv.induct == iv.name then
        if let some alt := as[major + 1 + cv.cidx]? then return ← eval cur depth (mkAppN alt fs)
    let zero := (casesSortLevel iv us).any EvidentZero
    if zero && atomSpineMA σ mv then
      match iv.ctors with
      | List.nil => stuck cur s!"a match on a proof of `{iv.name}`"
      | List.cons cn List.nil =>
        if let some (.ctorInfo cv) := findDecl σ.decls cn then
          if cv.numFields != 0 then stuck cur s!"a match on a proof of `{iv.name}`, whose constructor has fields"
          if let some st := σ.spineType? mv then
            if ctorStmtB cv st then
              if (← get).short && (st.find? (· matches .lit (.natVal _))).isSome then throw .forms
              modify fun s => { s with plain := false }
              if let some alt := as[major + 1]? then return ← eval cur depth alt
        stuck cur s!"a cast along a proof of `{iv.name}`"
      | _ => pure ()
    if σ.propInd iv.name then stuck cur s!"a match on a proof of `{iv.name}` that is no constructor"
    stuck cur s!"a match on a term of `{iv.name}` that is no constructor"
  | .quot qv =>
    unless x.unary do modify fun s => { s with plain := false }
    match qv.kind with
    | .ctor => whole 3 fun as => do return mkAppN (.const c us) (as.set! 2 (← eval cur depth as[2]!))
    | .lift => whole 6 fun as => do
      let f ← eval cur depth as[3]!
      let q ← eval cur depth as[5]!
      let .lam _ _ b _ := f | stuck cur "`Quot.lift` of a term that is no function"
      unless q.getAppFn.isConstOf ``Quot.mk && q.getAppNumArgs == 3 do stuck cur "`Quot.lift` at a term that is no `Quot.mk`"
      eval cur depth (b.instantiate1 q.appArg!)
    | _ => stuck cur s!"the semantics has no rule for `{c}`"
  | .recr rv => whole (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) fun as => do
    let first := rv.numParams + rv.numMotives
    let maj := as.back!
    if rv.numIndices != 0 then
      let of := rv.all.headD .anonymous
      let no {α : Type} : M α := stuck cur (if of == ``Eq then "a cast along an equation (`Eq.rec`)" else s!"the recursor of `{of}`, a type with indices")
      if x.unary || !rv.k || rv.numMinors != 1 then no
      for a in as.extract (first + 1) (first + 1 + rv.numIndices) do discard <| eval cur depth a
      let mj ← eval cur depth maj
      let some st := σ.spineType? mj | no
      let some (.ctorInfo cv) := (rv.rules.head?.bind fun r => findDecl σ.decls r.ctor) | no
      unless atomSpineMA σ mj && litEqB st && cv.numFields == 0 && ctorStmtB cv st do no
      return ← eval cur depth as[first]!
    let kind ← match (← get).recs[c]? with
      | some k => pure k
      | none =>
        let k := recKind σ rv
        modify fun s => { s with recs := s.recs.insert c k }
        pure k
    let last ← match kind with
      | .ok l => pure l
      | .error why => stuck cur s!"`{c}`, {why}"
    let mins := as.extract first (first + rv.numMinors)
    unless last.all id do
      modify fun s => { s with plain := false }
      for (l, m) in last.zip mins.toList do
        unless l || m matches .lam .. | .sort _ | .forallE .. do
          stuck cur s!"`{c}`, whose induction hypotheses are not about the last fields, with a case that is no λ"
    let mvs ← mins.mapM (eval cur depth)
    let mj ← eval cur depth maj
    let some (cv, fs) ← ctorOf mj | stuck cur s!"`{c}` at a term that is no constructor"
    let some rule := rv.rules.find? (·.ctor == cv.name) | stuck cur s!"`{c}` at a term that is no constructor"
    eval cur depth ((rule.rhs.instantiateLevelParams rv.levelParams us).beta (as.extract 0 first ++ mvs ++ fs))

end

/-! ## The parts of a program without a value, for a run that is too long -/

/-- The proposition, if the application `e` itself is a match on a proof whose constructor has fields. -/
def proofMatchAt? (σ : EvalEnv) (e : Lean.Expr) : Option Name := match e.getAppFn with
  | .const c _ => match σ.casesOn? c with
    | some iv => match iv.ctors with
      | List.cons cn List.nil => match findDecl σ.decls cn with
        | some (.ctorInfo cv) => if cv.numFields != 0 && σ.propInd iv.name then some iv.name else none
        | _ => none
      | _ => none
    | none => none
  | _ => none

/-- Such a match at a part of `e` that the evaluation can read. -/
def proofMatch? (σ : EvalEnv) (e : Lean.Expr) : Option Name := ((findPart? (proofMatchAt? σ) e).run' {}).run

/-- **The functions that a run can reach and that have a part without a value**, with that part. The list can be longer than what a run meets. -/
def partsOf (s : FrontSrc) (calls : Calls) : List Part :=
  let σ := NestFront.envOf s
  let under := underOf s
  (reachedFrom σ s.e {}).toList.filterMap fun n =>
    let rests := match calls, NestFront.recBody? σ n with
      | .conv, some (ci, pre) | .typed _, some (ci, pre) => (restsOn? s.view ci pre).map fun a => s!"its recursion rests on the axiom `{a}`"
      | _, _ => none
    let inBody := match NestFront.recBody? σ n, σ.unfold? n with
      | some (_, v), _ | none, some (_, v) =>
        if hasCast σ v then some "a cast along an equation" else
        match proofMatch? σ v with
        | some T => some s!"a match on a proof of `{T}`, whose constructor has fields"
        | none => (under.find? fun f => Middle.FrontProg.EqDef.usedUnder f
            (((s.view.find? (Compiler.mkUnsafeRecName f)).bind (·.value?)).elim 0 lamArity) 0 (renameUnsafeRec v)).map
              fun f => s!"the recursive function `{f}` without all its arguments"
      | none, none => none
    match rests with
    | some why => some ⟨n, why, true⟩
    | none => inBody.map (⟨n, ·, false⟩)

/-- The limit on the steps of a run. -/
def maxSteps : Nat := 200000

end HasValue

open HasValue in
/-- **Does the main term of `s` have a value in the semantics of the theorems?** `unary` is for the front `.compiler`. With `exact` no operation is computed at once, so the steps are
those of the evaluators. -/
def hasValue? (s : FrontSrc) (unary : Bool) (calls : Calls) (steps : Nat := maxSteps) (exact : Bool := false) : Answer :=
  let σ := NestFront.envOf s
  let run (exact : Bool) := ((eval .anonymous 0 s.e).run ⟨s, σ, unary, calls, steps, exact⟩).run {}
  let r := match run exact with
    | .error .forms => run true
    | r => r
  match r with
  | .ok (v, st) => match st.doubt, NestFront.natOf? v with
    | some why, _ => .undecided why
    | none, some n => .number n st.cost st.plain
    | none, none => .other (partsOf s calls)
  | .error (.stuck why) => .no why
  | .error (.undecided why) => .undecided why
  | .error .forms => .undecided "The test does not decide a match on a proof about numbers."
  | .error .limit => .long (partsOf s calls)

end Middle.Inline.Hyd
