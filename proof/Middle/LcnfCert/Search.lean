import Middle.LcnfCert.Types

/-!
# The search for a certificate (not trusted)

An ordinary program: `partial`, with a bound on its steps. It walks over the LCNF code and keeps the λ□ term `t`.

* `nf` reduces `t` at strict positions and records the steps. It stops at a *kept* call: a call of a function that the rest of
  the LCNF code calls too (by the name of the constant, or the name `X` in a specialisation `X._at_.Y`), of a builtin, or
  of a variable.
* An LCNF `let x := g ys` looks for the term of an entry of `g` in `t` (`matchT`, modulo the known equations). If `g`
  has no entry that fits, a call in `t` is generalised over `ys` and the new entry is proved first (`newEntry`): so the
  fixed arguments of a specialisation are those that are not among `ys`.
* If the term is not there, `t` makes progress: a call in the way gets a name (`ghost`), or is unfolded.
* `cases x` leaves `t` as it is; the equation of `x` lets `nf` go on in the alternatives.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure
open LcnfProof LcnfProof.KlSim LcnfProof.Sim

set_option autoImplicit false

namespace LcnfGen.Search

local notation "[]" => List.nil

/-! ## Certificates of steps -/

def seqK : KC → KC → KC
  | .refl, k => k
  | k, .refl => k
  | a, b => .trans a b

def atK (d : Dir) : KC → KC
  | .refl => .refl
  | .strict p k => .strict (d :: p) k
  | k => .strict (List.cons d []) k

def atP (p : List Dir) : KC → KC
  | .refl => .refl
  | k => if p.isEmpty then k else .strict p k

/-! ## Reduction -/

/-- A function whose calls stay: its body, its name and its number of arguments. -/
structure Keep where
  body : LBTerm
  name : String
  arity : Nat
  builtin : Option Name := none
  /-- a builtin that the code does not call: on numerals it is run at once -/
  eager : Bool := false
  deriving Inhabited

structure NEnv where
  E : CEnv
  Γ : Ctx
  keep : Array Keep
  /-- steps from a call to the right side of an equation, modulo the known equations (`matchT`) -/
  look : LBTerm → LBTerm → Option KC := fun _ _ => none

/-- Steps left. -/
abbrev N := StateM Nat

def tick : N Bool := modifyGet fun n => (n > 0, n - 1)

partial def isV : LBTerm → Bool
  | .fvar _ | .box | .lambda .. | .fix .. => true
  | .construct _ _ [] => true
  | .app u v => isCtorApp u && isV v
  | _ => false
where
  isCtorApp : LBTerm → Bool
    | .construct _ _ [] => true
    | .app u v => isCtorApp u && isV v
    | _ => false

/-- A value that is a function. -/
def isFn (t : LBTerm) : Bool :=
  match t with
  | .lambda .. | .fix .. => true
  | _ => false

def isClosed (t : LBTerm) : Bool := closedn 0 t && noFV t

partial def isNum : LBTerm → Bool
  | .construct i 0 [] => iidEq i Middle.AllProg.natIndP'
  | .app (.construct i 1 []) a => iidEq i Middle.AllProg.natIndP' && isNum a
  | _ => false

/-- The value of a closed term as `evalN` finds it, with a number of steps for the whole evaluation; the fuel of `evalN` bounds only the depth. -/
partial def evalB (lenv : GlobalDeclarations) (t : LBTerm) : StateT Nat Option LBTerm := do
  let n ← get
  if n == 0 then failure
  set (n - 1)
  if numValueB lenv t then return t
  -- `r ev` evaluates at most one term, at its end
  let tail (r : (LBTerm → Option LBTerm) → Option LBTerm) : StateT Nat Option LBTerm := do
    match r fun _ => none with
    | some v => return v
    | none => evalB lenv (← r some)
  match t with
  | .const kn => evalB lenv (← (lookupConst lenv kn).bind (·.cst_body))
  | .letIn _ a b => do
    let v ← evalB lenv a
    evalB lenv (csubst v 0 b)
  | .app f a => do
    let f' ← evalB lenv f
    let a' ← evalB lenv a
    tail fun ev => NaturalModel.LBEvalFuel.appStep ev lenv f' a'
  | .case (ind, pars) d brs => do
    let v ← evalB lenv d
    tail fun ev => NaturalModel.LBEvalFuel.caseStep ev lenv ind pars brs v
  | .proj p d => do
    let v ← evalB lenv d
    tail fun ev => NaturalModel.LBEvalFuel.projStep ev lenv p v
  | t => NaturalModel.LBEvalFuel.step (fun _ => none) lenv t

/-- `evalC`, but not for a number too large for a numeral, which is not computed in unary, and not for a long evaluation: the certificate must
not make the checker run the program. -/
def runC (E : CEnv) (u : LBTerm) : Option LBTerm :=
  if (litVal E litDepth u).any (· > 100000) then none else
  -- without fuel: from the table
  (evalC E 0 u).orElse fun _ => if ((evalB E.T.lenv u).run 20000).isSome then evalC E 4000 u else none

/-- The constants of `L` whose bodies are `binT`, with their numbers. -/
def litConsts (i : InductiveId) (L : GlobalDeclarations) : List (Nat × Kername) := L.filterMap fun
  | (kn, .constantDecl ⟨some b⟩) => match b with
    | .app .. => (binVal i b).map (·, kn)
    | _ => none
  | _ => none

def lamCount : LBTerm → Nat
  | .lambda _ b => lamCount b + 1
  | _ => 0

def headArity : LBTerm → Nat
  | .fix defs i => match defs[i]? with
    | some d => lamCount d.body
    | none => 0
  | .app f _ => headArity f - 1
  | t => lamCount t

/-- Match the body `p` of `j` binders, below `d` more, with a term where values are put for the `j` variables. -/
partial def matchInst (j d : Nat) (p h : LBTerm) (σ : Array (Option LBTerm)) : Option (Array (Option LBTerm)) :=
  match p, h with
  | .bvar n, _ =>
    if n < d then (if teq p h then some σ else none)
    else
      let i := j - 1 - (n - d)
      if !closedn 0 h then none else
      match σ.getD i none with
      | none => some (σ.set! i (some h))
      | some a => if teq a h then some σ else none
  | .lambda _ b, .lambda _ c => matchInst j (d + 1) b c σ
  | .letIn _ a b, .letIn _ a' b' => (matchInst j d a a' σ).bind (matchInst j (d + 1) b b')
  | .app u v, .app u' v' => (matchInst j d u u' σ).bind (matchInst j d v v')
  | .proj q a, .proj q' a' => if projEq q q' then matchInst j d a a' σ else none
  | .case ip a brs, .case iq a' brs' =>
    if iidEq ip.1 iq.1 && ip.2 == iq.2 && brs.length == brs'.length then
      (brs.zip brs').foldl (init := matchInst j d a a' σ) fun s (b, b') =>
        if b.1.length == b'.1.length then s.bind (matchInst j (d + b.1.length) b.2 b'.2) else none
    else none
  | .fix ds i, .fix ds' i' =>
    if i == i' && ds.length == ds'.length then
      (ds.zip ds').foldl (init := some σ) fun s (b, b') => s.bind (matchInst j (d + ds.length) b.body b'.body)
    else none
  | _, _ => if teq p h then some σ else none

/-- `h` is `body` after β with some first arguments (one at least): these arguments. -/
def instOf (body h : LBTerm) : Option (List LBTerm) :=
  let rec go : Nat → Nat → LBTerm → Option (List LBTerm)
    | 0, _, _ => none
    | f + 1, j, .lambda na b =>
      let here := if j == 0 then none else
        (matchInst j 0 (.lambda na b) h (Array.replicate j none)).map fun σ => σ.toList.map (·.getD .box)
      here.orElse fun _ => go f (j + 1) b
    | _, _, _ => none
  match h with
  | .lambda .. => go 12 0 body
  | _ => none

/-- `body` after β with the arguments `as`. -/
def betaInst : LBTerm → List LBTerm → LBTerm
  | .lambda _ b, a :: as => betaInst (csubst a 0 b) as
  | t, as => mkApps t as

/-- The kept function that a call `h as` calls. The body may be a fixpoint on first arguments (`Nat.bitwise Bool.or`): these
are counted in the arity here, and their number is the second result. -/
def findKeep (S : NEnv) (h : LBTerm) (as : List LBTerm) : Option (Keep × Nat) :=
  match h with
  | .lambda .. | .fix .. =>
    let here := S.keep.findSome? fun k =>
      let (h0, pre) := spine k.body []
      if teq h0 h && pre.length ≤ as.length && ((pre.zip as).all fun (a, b) => teq a b) then
        some ({ k with arity := k.arity + pre.length }, pre.length) else none
    here.orElse fun _ => (·, 0) <$> S.keep.findSome? fun k =>
      if k.builtin.isSome || k.arity < 2 then none else
      match instOf k.body h with
      | some as => if as.length < k.arity then some { k with body := h, arity := k.arity - as.length } else none
      | none => none
  | _ => none

/-- The equation that gives `x` a constructor (through other variables): the steps and the term. -/
partial def ctorEq (Γ : Ctx) (x : FVarId) : Option (KC × LBTerm) :=
  let n := Γ.K.length
  let es := Γ.K.zipIdx.filter fun ((y, _), _) => y == x
  match es.find? fun ((_, s), _) => match spine s [] with | (.construct .., _) => true | _ => false with
  | some ((_, s), i) => some (.eqL (n - 1 - i), s)
  | none => es.findSome? fun ((_, s), i) => match s with
    | .fvar y => (ctorEq Γ y).map fun (k, s) => (seqK (.eqL (n - 1 - i)) k, s)
    | .box => some (.eqL (n - 1 - i), s)
    | _ => none

/-- The term `h a₁ … aₙ` with new parts and the steps to it. -/
def rebuild (h : LBTerm) (kh : KC) (as : List (LBTerm × KC)) : LBTerm × KC :=
  as.foldl (init := (h, kh)) fun (f, kf) (a, ka) => (.app f a, seqK (atK .appL kf) (atK .appR ka))

mutual
/-- Reduce at strict positions. -/
partial def nf (S : NEnv) (t : LBTerm) : N (LBTerm × KC) := do
  match t with
  | .const kn =>
    if S.keep.any fun k => k.arity == 0 && teq k.body t then return known S t .refl
    if S.keep.any fun k => teq k.body t then return (t, .refl)
    match (lookupConst S.E.T.lenv kn).bind (·.cst_body) with
    | some b => then' .delta b
    | none => return (t, .refl)
  | .letIn na a b =>
    let (a', k) ← nf S a
    let k := atK .letB k
    if isV a' then
      let (r, k') ← then' .zeta (csubst a' 0 b)
      return (r, seqK k k')
    return (.letIn na a' b, k)
  | .case ip d brs =>
    let (d', k) ← nf S d
    let k := atK .scrut k
    match spine d' [] with
    | (.construct _ c [], args) =>
      if isV d' then
        match brs[c]? with
        | some br =>
          let (r, k') ← then' .iota (iotaRed ip.2 args br)
          return (r, seqK k k')
        | none => return (.case ip d' brs, k)
      return (.case ip d' brs, k)
    | (.box, []) => match brs with
      | List.cons (ns, b) [] =>
        let (r, k') ← then' .iotaBox (substl (List.replicate ns.length .box) b)
        return (r, seqK k k')
      | _ => return (.case ip d' brs, k)
    | (.fvar x, []) => match ctorEq S.Γ x with
      | some (kx, s) =>
        let k := seqK k (atK .scrut kx)
        if ← tick then
          let (r, k') ← nf S (.case ip s brs)
          return (r, seqK k k')
        return (.case ip s brs, k)
      | none => return known S (.case ip d' brs) k
    | _ => return (.case ip d' brs, k)
  | .proj p d =>
    let (d', k) ← nf S d
    let k := atK .proj k
    match spine d' [] with
    | (.construct _ 0 [], args) =>
      if isV d' then
        match args[p.paramCount + p.fieldIdx]? with
        | some a =>
          let (r, k') ← then' .proj a
          return (r, seqK k k')
        | none => return (.proj p d', k)
      return (.proj p d', k)
    | (.box, []) => return (.box, seqK k .projBox)
    | (.fvar x, []) => match ctorEq S.Γ x with
      | some (kx, s) =>
        let k := seqK k (atK .proj kx)
        let (r, k') ← nf S (.proj p s)
        return (r, seqK k k')
      | none => return known S (.proj p d') k
    | _ => return (.proj p d', k)
  | .app .. =>
    let (h, as) := spine t []
    let (h', kh) ← nf S h
    let mut bs : Array (LBTerm × KC) := #[]
    for a in as do bs := bs.push (← nf S a)
    let (t', k) := rebuild h' kh bs.toList
    let (r, k') ← appNF S t'
    return (r, seqK k k')
  | _ => return (t, .refl)
where
  then' (s : KC) (t : LBTerm) : N (LBTerm × KC) := do
    if ← tick then
      let (r, k) ← nf S t
      return (r, seqK s k)
    return (t, s)

/-- A call that is the right side of a known equation becomes the variable. -/
partial def known (S : NEnv) (t : LBTerm) (k : KC) : LBTerm × KC :=
  let n := S.Γ.K.length
  match S.Γ.K.zipIdx.find? fun ((_, s), _) => teq s t with
  | some ((x, _), i) => (.fvar x, seqK k (.eqR (n - 1 - i)))
  | none =>
    let r := S.Γ.K.zipIdx.findSome? fun ((x, s), i) => match s with
      | .app .. => if isV s then none else (S.look t s).map fun k' => (x, seqK k' (.eqR (n - 1 - i)))
      | _ => none
    match r with
    | some (x, k') => (.fvar x, seqK k k')
    | none => (t, k)

/-- The longest part `h a₁ … aₘ` of a call, `m ≥ n`, that is the right side of a known equation: a function that returns functions can have more
arguments in LCNF than λs in the λ□ term. -/
partial def knownCall (S : NEnv) (h : LBTerm) (as : List LBTerm) (n : Nat) : Option (Nat × LBTerm × KC) :=
  ((List.range (as.length + 1)).drop n).reverse.findSome? fun m =>
    if !(as.take m).all isV then none else
    match known S (mkApps h (as.take m)) .refl with
    | (_, .refl) => none
    | (u, k) => some (m, u, k)

/-- An application whose parts are reduced. -/
partial def appNF (S : NEnv) (t : LBTerm) : N (LBTerm × KC) := do
  let (h, as) := spine t []
  let n := as.length
  let under (m : Nat) (k : KC) : KC := atP (List.replicate (n - m) .appL) k
  let goOn (m : Nat) (s : KC) (u : LBTerm) : N (LBTerm × KC) := do
    let t' := mkApps u (as.drop m)
    if ← tick then
      let (r, k) ← nf S t'
      return (r, seqK (under m s) k)
    return (t', under m s)
  match h with
  | .box => return (.box, (List.range n).foldl (init := KC.refl) fun k i => seqK k (under (i + 1) .appBox))
  | .lambda _ b =>
    let some a := as.head? | return (t, .refl)
    if !isV a then
      -- waits for a kept function (`f.run s`): the whole call may be the value of a variable
      if let .const _ := a then
        for m in (List.range n).reverse do
          let (u', k) := known S (mkApps h (as.take (m + 1))) .refl
          match k with
          | .refl => continue
          | _ => return ← goOn (m + 1) k u'
      return (t, .refl)
    match findKeep S h as with
    | some (kp, pl) =>
      if n ≥ kp.arity then
        if !(as.take kp.arity).all isV then return (t, .refl)
        let u := mkApps h (as.take kp.arity)
        if kp.eager && ((as.take kp.arity).drop pl).all isNum then
          if let some v := runC S.E u then return ← goOn kp.arity (.run 4000) v
        match knownCall S h as kp.arity with
        | some (m, u', k) => goOn m k u'
        | none => return (t, .refl)
      else goOn 1 .beta (csubst a 0 b)
    | none => goOn 1 .beta (csubst a 0 b)
  | .fix defs i =>
    match cunfoldFix defs i with
    | some (narg, fn) =>
      if n < narg + 1 then return (t, .refl)
      let m := narg + 1
      match findKeep S h as with
      | some (kp, pl) =>
        if n ≥ kp.arity then
          if !(as.take (max m kp.arity)).all isV then return (t, .refl)
          let u := mkApps h (as.take kp.arity)
          if kp.eager && ((as.take kp.arity).drop pl).all isNum then
            if let some v := runC S.E u then return ← goOn kp.arity (.run 4000) v
          match knownCall S h as kp.arity with
          | some (m, u', k) => goOn m k u'
          | none => return (t, .refl)
        else return known S t .refl  -- a partial application of a kept function stays
      | none => if (as.take m).all isV then goOn m .fix (mkApps fn (as.take m)) else return (t, .refl)
    | none => return (t, .refl)
  | .fvar f =>
    if !as.all isV then return (t, .refl)
    let (r, k) := known S t .refl
    match k with
    | .refl =>
      -- a function with a known value
      match S.Γ.K.zipIdx.find? fun ((y, s), _) => y == f && (match s with | .lambda .. | .fix .. => true | _ => false) with
      | some ((_, s), i) => match S.Γ.typeOf f with
        | some .top => goOn 0 (.eqL (S.Γ.K.length - 1 - i)) s
        | _ => return (t, .refl)
      | none =>
        -- a name for a call that waits for more arguments, when they are here
        match S.Γ.K.zipIdx.find? fun ((y, s), _) => y == f && (match spine s [] with
            | (.fix .., bs) | (.lambda .., bs) => !bs.isEmpty && bs.length < headArity (spine s []).1 &&
                headArity (spine s []).1 ≤ bs.length + n
            | (.const c, bs) => S.keep.any fun k => teq k.body (.const c) && bs.length < k.arity && k.arity ≤ bs.length + n
            | _ => false) with
        | some ((_, s), i) => match S.Γ.typeOf f with
          | some .top => goOn 0 (.eqL (S.Γ.K.length - 1 - i)) s
          | _ => return (t, .refl)
        | none => return (t, .refl)
    | _ => return (r, k)
  | .const _ =>
    -- a kept constant
    let some kp := S.keep.find? fun k => teq k.body h | return (t, .refl)
    if n < kp.arity || !(as.take kp.arity).all isV then return (t, .refl)
    let (u', k) := known S (mkApps h (as.take kp.arity)) .refl
    match k with
    | .refl => return (t, .refl)
    | _ => goOn kp.arity k u'
  | .letIn na a b => -- only below an argument: not reduced further
    return (mkApps (.letIn na a b) as, .refl)
  | _ => return (t, .refl)
end

/-! ## Matching modulo the known equations -/

abbrev Metas := List (FVarId × Option LBTerm)

abbrev MT := StateT Metas Option

partial def fvars (t : LBTerm) (acc : List FVarId := []) : List FVarId :=
  match t with
  | .fvar x => if acc.contains x then acc else x :: acc
  | .lambda _ b => fvars b acc
  | .letIn _ a b => fvars b (fvars a acc)
  | .app u v => fvars v (fvars u acc)
  | .case _ d brs => brs.foldl (fun acc br => fvars br.2 acc) (fvars d acc)
  | .proj _ d => fvars d acc
  | .fix defs _ => defs.foldl (fun acc d => fvars d.body acc) acc
  | .construct _ _ as => as.foldl (fun acc a => fvars a acc) acc
  | _ => acc

partial def tsize : LBTerm → Nat
  | .lambda _ b => tsize b + 1
  | .letIn _ a b => tsize a + tsize b + 1
  | .app u v => tsize u + tsize v + 1
  | .case _ d brs => brs.foldl (fun n br => n + tsize br.2) (tsize d + 1)
  | .proj _ d => tsize d + 1
  | .fix defs _ => defs.foldl (fun n d => n + tsize d.body) 1
  | _ => 1

/-- A variable that stands for the value of a pair of the precondition. -/
def isPreVar (x : FVarId) : Bool := match x.name with
  | .num (.str .anonymous s) _ => s == "_pre"
  | _ => false

/-- `s` is a call of `concatT`: the same with the terms of its variables, if it is closed then. -/
def concatCall (Γ : Ctx) (s : LBTerm) : Option LBTerm := Id.run do
  let (.fix (List.cons ⟨.named "_concat", _, _⟩ []) 0, List.cons _ (List.cons _ (List.cons _ []))) := spine s [] | return none
  let mut c := s
  for _ in List.range 12 do
    let fs := fvars c
    if fs.isEmpty then return some c
    let θ := fs.filterMap fun x => ((Γ.K.find? fun (y, sx) => y == x && isV sx).orElse fun _ =>
      Γ.K.find? fun (y, _) => y == x).map fun (_, sx) => (x, sx)
    if θ.isEmpty then return none
    c := fsub θ c
  return if (fvars c).isEmpty then some c else none

/-- The value of a closed term of constructors, projections and `concatT`. -/
partial def listVal (t : LBTerm) : Option LBTerm :=
  match spine t [] with
  | (.construct ind i [], as) => do return mkApps (.construct ind i []) (← as.mapM listVal)
  | (.box, []) => some .box
  | (.proj p d, []) => do (spine (← listVal d) []).2[p.paramCount + p.fieldIdx]?
  | (.fix (List.cons ⟨.named "_concat", _, _⟩ []) 0, List.cons _ (List.cons l (List.cons v []))) => do
    app (← listVal l) (← listVal v)
  | _ => if isV t then some t else none
where
  app (l v : LBTerm) : Option LBTerm :=
    match spine l [] with
    | (.construct ind 0 [], _) => some (mkApps (.construct ind 1 []) (List.cons .box (List.cons v (List.cons l []))))
    | (.construct ind 1 [], List.cons p (List.cons h (List.cons t []))) => do
      return mkApps (.construct ind 1 []) (List.cons p (List.cons h (List.cons (← app t v) [])))
    | _ => none

/-- Steps from `u` to `s` at a strict position. A variable of `s` in the state is a hole for a value. -/
partial def matchT (Γ : Ctx) (depth : Nat) (u s : LBTerm) : MT KC := do
  if depth == 0 then failure
  let n := Γ.K.length
  if let .fvar m := s then
    if let some (_, a) := (← get).find? (·.1 == m) then
      match a with
      | some a => return ← matchT Γ (depth - 1) u a
      | none =>
        guard (isV u)
        modify fun ms => ms.map fun (x, b) => if x == m then (x, some u) else (x, b)
        return .refl
  if teq u s then return .refl
  -- a list literal against calls of `concatT`
  if let some c := concatCall Γ s then
    if let some v := listVal c then
      if teq u v then return seqK (.back 4000 c) (← matchT Γ (depth - 1) c s)
  let viaR (x : FVarId) : MT KC :=
    Γ.K.zipIdx.foldr (init := failure) fun ((y, sx), i) r =>
      if y == x then (do return seqK (← matchT Γ (depth - 1) u sx) (.eqR (n - 1 - i))) <|> r else r
  let viaL (x : FVarId) : MT KC :=
    Γ.K.zipIdx.foldr (init := failure) fun ((y, sx), i) r =>
      if y == x then (do return seqK (.eqL (n - 1 - i)) (← matchT Γ (depth - 1) sx s)) <|> r else r
  match u, s with
  | .fvar y, .fvar x => viaR x <|> viaL y
  | _, .fvar x => viaR x
  | .fvar y, _ => viaL y
  | .app f a, .app g b =>
    let k1 ← matchT Γ depth f g
    let k2 ← matchT Γ depth a b
    return seqK (atK .appL k1) (atK .appR k2)
  | .proj p a, .proj q b => do guard (projEq p q); return atK .proj (← matchT Γ depth a b)
  | .letIn _ a c, .letIn _ b c' => do guard (teq c c'); return atK .letB (← matchT Γ depth a b)
  | .case ip a brs, .case iq b brs' => do
    guard (iidEq ip.1 iq.1 && ip.2 == iq.2 && teqB brs brs')
    return atK .scrut (← matchT Γ depth a b)
  | .lambda .., .lambda .. | .fix .., .fix .. => anyPos u s
  | _, _ =>
    -- a pair of the precondition, from its value to its left side
    Γ.K.zipIdx.foldr (init := failure) fun ((z, a), i) r =>
      if isPreVar z && teq a u then
        Γ.K.zipIdx.foldr (init := r) fun ((z', b), j) r =>
          if z' == z && j != i then
            (do return seqK (.eqR (n - 1 - i)) (seqK (.eqL (n - 1 - j)) (← matchT Γ (depth - 1) b s))) <|> r else r
      else r
where
  /-- under binders: replace values by their variables and variables by their values -/
  anyPos (u s : LBTerm) : MT KC := do
    let n := Γ.K.length
    let fs := fvars s
    let fu := fvars u
    let val (x : FVarId) : Option (Nat × LBTerm) :=
      Γ.K.zipIdx.findSome? fun ((y, sx), i) => if y == x && isV sx then some (n - 1 - i, sx) else none
    let mut u := u
    let mut k : KC := .refl
    for x in fu do
      if !fs.contains x then
        let some (i, sx) := val x | failure
        u := fsub (List.cons (x, sx) []) u
        k := seqK k (.eqValL i)
    let mut vs : Array (Nat × FVarId × LBTerm) := #[]
    for x in fs do
      if !fu.contains x then
        let some (i, sx) := val x | failure
        vs := vs.push (i, x, sx)
    for (i, x, sx) in vs.qsort (fun a b => tsize a.2.2 > tsize b.2.2) do
      u := replT sx x u
      k := seqK k (.eqValR i)
    guard (teq u s)
    return k

def runMatch (Γ : Ctx) (ms : List FVarId) (u s : LBTerm) : Option (KC × Metas) :=
  (matchT Γ 40 u s).run (ms.map (·, none))

/-! ## Calls in a term -/

/-- The applications and projections at strict positions that do not reduce, with their paths (inner ones first). -/
partial def stuckCalls (t : LBTerm) : List (List Dir × LBTerm) :=
  go [] t []
where
  go (p : List Dir) (t : LBTerm) (acc : List (List Dir × LBTerm)) : List (List Dir × LBTerm) :=
    match t with
    | .app u v =>
      if isV t then acc else
      let acc := goF (p ++ List.cons .appL []) u acc
      let acc := go (p ++ List.cons .appR []) v acc
      acc ++ List.cons (p, t) []
    | .letIn _ a _ => go (p ++ List.cons .letB []) a acc
    | .case _ d _ => go (p ++ List.cons .scrut []) d acc
    | .proj _ d => go (p ++ List.cons .proj []) d acc ++ List.cons (p, t) []
    | .const _ => acc ++ List.cons (p, t) []
    | _ => acc
  goF (p : List Dir) (t : LBTerm) (acc : List (List Dir × LBTerm)) : List (List Dir × LBTerm) :=
    match t with
    | .app .. => go p t acc
    | _ => go p t acc

/-- The `case`s on a variable at strict positions, with their paths. -/
partial def caseNodes (t : LBTerm) : List (List Dir × LBTerm) :=
  let under (d : Dir) (l : List (List Dir × LBTerm)) : List (List Dir × LBTerm) := l.map fun (p, s) => (d :: p, s)
  match t with
  | .app u v => under .appL (caseNodes u) ++ under .appR (caseNodes v)
  | .letIn _ a _ => under .letB (caseNodes a)
  | .case _ (.fvar _) _ => List.cons ([], t) []
  | .case _ d _ => under .scrut (caseNodes d)
  | .proj _ d => under .proj (caseNodes d)
  | _ => []

/-- The function values among the arguments in `t` (also in constructors and known equations of call arguments). -/
partial def funVals (t : LBTerm) (acc : Array LBTerm := #[]) : Array LBTerm :=
  match t with
  | .app u v =>
    let acc := top v acc
    match u with
    | .app .. => funVals u acc
    | _ => acc
  | .letIn _ a _ => top a acc
  | .case _ d _ => top d acc
  | .proj _ d => top d acc
  | _ => acc
where
  top (a : LBTerm) (acc : Array LBTerm) : Array LBTerm :=
    let acc := if isFn a && !acc.any (teq a) then acc.push a else acc
    match a with
    | .app .. => funVals a acc
    | .letIn .. | .case .. | .proj .. => funVals a acc
    | _ => acc

/-- The closed function values in `t` below the λs that wait for an argument: `(λ a. foldl f 0 a) A` has the function `f`. -/
partial def innerFuns (t : LBTerm) (acc : Array LBTerm := #[]) : Array LBTerm :=
  let here (a : LBTerm) (acc : Array LBTerm) : Array LBTerm :=
    if isFn a && isClosed a && !acc.any (teq a) then acc.push a else acc
  let (h, as) := spine t []
  let acc := as.foldl (fun acc a => innerFuns a (here a acc)) acc
  match h with
  | .lambda _ b => if as.isEmpty then acc else body b acc
  | .letIn _ a b => body b (innerFuns a (here a acc))
  | .case _ d _ => innerFuns d acc
  | .proj _ d => innerFuns d acc
  | _ => acc
where
  body (b : LBTerm) (acc : Array LBTerm) : Array LBTerm :=
    match b with
    | .lambda _ b => body b acc
    | b => innerFuns b acc

/-! ## The state of the search -/

/-- The block of recursive declarations whose bodies are related now. -/
structure Blk where
  defs : List (@FixDef LBTerm)
  rs : List FVarId
  es : Array RecEnt := #[]
  deriving Inhabited

/-- The same function, term and precondition. -/
def sameEnt (e e' : Ent) : Bool :=
  e.g == e'.g && teq e.t e'.t && e.pre.length == e'.pre.length &&
    (e.pre.zip e'.pre).all fun (p, q) => teq p.1 q.1 && teq p.2 q.2

structure SState where
  done : Array Ent
  ents : Array EntC := #[]
  blk : Option Blk := none
  next : Nat := 0
  /-- the steps that are left; each try has a part of them (`attempt`), and `SEnv.limit` bounds the whole work -/
  steps : Nat := 200000
  /-- entries that could not be proved -/
  bad : Array (Name × LBTerm) := #[]
  /-- the same for entries with a precondition -/
  badPre : Array Ent := #[]
  /-- entries in progress -/
  busy : List Name := []
  fails : Array String := #[]
  /-- for the statistics: unfolded kept calls, ghosts -/
  tried : Nat := 0

structure SEnv where
  E : CEnv
  P : Prog
  decls : Std.HashMap Name (Decl .pure)
  /-- the declarations that a declaration reaches by calls -/
  reach : Std.HashMap Name (List Name)
  /-- the bodies of the λ□ constants by name -/
  fnBody : Std.HashMap String LBTerm
  maxDepth : Nat := 40
  /-- the number of heartbeats (small allocations) at which the search ends -/
  limit : Nat
  /-- the steps that each try has besides a quarter of those that are left (`attempt`) -/
  part : Nat := 2000
  trace : Bool := false
  /-- the λ□ constant of an LCNF declaration; for a copy with the targets of `@[csimp]` (`CsimpGen.lean`) that of the copy -/
  kn : Name → Kername := toKername
  /-- The part of the λ□ term that is reduced now. Before the jumps to a join point the context of its argument stays as
  it is: `let ite … in body` must become `let y in body`, the term of the join point. -/
  focus : List Dir := []
  /-- the focus for the jumps to a join point -/
  jfocus : List (FVarId × List Dir) := []
  /-- the calls that stay up to the jumps, for a join point whose argument stands at several places of its term -/
  jkeep : Array Keep := #[]
  /-- the variables that the body of the join point mentions for which `probe` collects terms -/
  jbody : List FVarId := []
  /-- The λ□ constants that are literals (their bodies are `binT`). They stay by their names: unfolded they are as large as the number. -/
  lits : List (Nat × Kername) := []

abbrev M:= ReaderT SEnv (StateRefT SState CoreM)

/-! ### Printing, for the trace and the failures -/

def ppKn (k : Kername) : String :=
  let rec mp : ModPath → String
    | .MPfile _ => ""
    | .MPdot m s => mp m ++ s ++ "."
  mp k.mp ++ k.id

partial def numOf (t : LBTerm) : Option Nat :=
  if isNum t then some (go t) else none
where
  go : LBTerm → Nat
    | .app _ a => go a + 1
    | _ => 0

/-- A term with functions cut to their names, `d` levels deep. -/
partial def ppT (d : Nat) (t : LBTerm) : String :=
  if let some n := numOf t then toString n else
  if d == 0 then "…" else
  match t with
  | .box => "□"
  | .bvar n => s!"#{n}"
  | .fvar x => toString x.name
  | .lambda _ b => s!"(λ. {ppT (d - 1) b})"
  | .letIn _ a b => s!"(let {ppT (d - 1) a} in {ppT (d - 1) b})"
  | .app .. => let (h, as) := spine t []; "(" ++ " ".intercalate ((ppT (d - 1) h) :: as.map (ppT (d - 1))) ++ ")"
  | .const k => ppKn k
  | .construct i n _ => s!"{ppKn i.mutualBlockName}|{n}"
  | .case _ s brs => s!"case {ppT (d - 1) s} of " ++ "{" ++ " | ".intercalate (brs.map fun b => ppT (d - 2) b.2) ++ "}"
  | .proj p s => s!"{ppT (d - 1) s}.{p.fieldIdx}"
  | .fix defs i => match defs[i]? with
    | some ⟨.named n, _, _⟩ => s!"fix[{n}]"
    | _ => "fix"
  | .prim _ => "prim"

def say (msg : Unit → String) : M Unit := do if (← read).trace then IO.eprintln (msg ())

def freshVar (s : String) : M FVarId := do
  let n := (← get).next
  modify fun σ => { σ with next := n + 1 }
  return ⟨.num (.str .anonymous s) n⟩

def giveUp {α : Type} (msg : String) : M α := do
  say fun _ => s!"FAIL {msg}"
  modify fun σ => { σ with fails := σ.fails.push msg }
  throwError msg

def cents : M CEnts := do
  let σ ← get
  let loc := match σ.blk with
    | some b => b.es.map fun q => { q.e with t := mkApps (.fvar (b.rs.getD q.i default)) q.tm }
    | none => #[]
  return ⟨σ.done, loc⟩

/-- `X` for a specialisation `X._at_.Y.spec_n`, else the name. -/
partial def baseName : Name → Name
  | n => (go n).getD n
where
  go : Name → Option Name
    | .str p s => if s == "_at_" then some ((go p).getD p) else go p
    | .num p _ => go p
    | .anonymous => none

partial def callsOf : Code .pure → List Name
  | .let d k => (match d.value with
      | .const g .. => List.cons g []
      | .fvar .. | .lit .. | .erased | .proj .. => []) ++ callsOf k
  | .fun d k _ => callsOf d.value ++ callsOf k
  | .jp d k => callsOf d.value ++ callsOf k
  | .cases c => c.alts.toList.flatMap fun a => callsOf (LcnfProof.KlSim.altCode a)
  | _ => []

/-- The variables that the code mentions. -/
partial def codeVars : Code .pure → List FVarId
  | .let d k => (match d.value with
      | .const _ _ as => argVars as
      | .fvar f as => List.cons f (argVars as)
      | .proj _ _ x => List.cons x []
      | .lit .. | .erased => []) ++ codeVars k
  | .fun d k _ => codeVars d.value ++ codeVars k
  | .jp d k => codeVars d.value ++ codeVars k
  | .cases c => List.cons c.discr (c.alts.toList.flatMap fun a => codeVars (LcnfProof.KlSim.altCode a))
  | .jmp _ as => argVars as
  | .return x => List.cons x []
  | _ => []
where
  argVars (as : Array (Arg .pure)) : List FVarId := as.toList.filterMap fun | .fvar x => some x | _ => none

def knStr (g : Name) : String := toString (repr (toKername g))

/-- `List.concat` as a λ□ term, for an array literal: the kernel front's program has the finished array there, and Lean's compiler
one `Array.push` for each element. -/
def concatT (nil cons : InductiveId × Nat) : LBTerm :=
  let l3 (b : LBTerm) : LBTerm := .lambda .anon (.lambda .anon (.lambda .anon b))
  let c3 (a b : LBTerm) : LBTerm := .app (.app (.app (.construct cons.1 cons.2 []) .box) a) b
  .fix (List.cons ⟨.named "_concat", l3 (.case (nil.1, 1) (.bvar 1) (List.cons ([], c3 (.bvar 0) (.app (.construct nil.1 nil.2 []) .box))
    (List.cons (List.cons .anon (List.cons .anon []), c3 (.bvar 1) (.app (.app (.app (.bvar 5) .box) (.bvar 0)) (.bvar 2))) []))), 1⟩ []) 0

/-- The functions whose calls stay for this code. -/
def keepFor (c : Code .pure) : M (Array Keep) := do
  let env ← read
  let mut a : Array Keep := (env.lits.map fun (_, kn) => ⟨.const kn, "literal", 0, none, false⟩).toArray
  let gs := (callsOf c).eraseDups
  for g in gs do
    let isB := (env.P.prim? g).isSome && (env.P.decl? g).isNone && g != ``Nat.succ
    if isB then
      if let some b := builtinTerm env.E.T.lenv g then
        unless a.any (teq b ·.body) do a := a.push ⟨b, toString g, builtinArity g, some g, false⟩
    else
      if g.toString.startsWith "List.concat._at_.Array.push" then
        if let (some n, some c) := (env.E.ctorOf ``List.nil, env.E.ctorOf ``List.cons) then
          a := a.push ⟨concatT n c, toString g, 3, none, false⟩
      if let some d := env.decls[g]? then
        if d.params.isEmpty && (lookupConst env.E.T.lenv (env.kn g)).isSome then
          a := a.push ⟨.const (env.kn g), toString g, 0, none, false⟩
      for g' in (List.cons g (List.cons (baseName g) [])).eraseDups do
        if let some b := env.fnBody[knStr g']? then
          let d := env.decls[g]?
          let ar := headArity b
          let ar := if g' == g then match d with
            | some d => if d.params.size > 0 then min ar d.params.size else ar
            | none => ar else ar
          if ar > 0 then unless a.any (teq b ·.body) do a := a.push ⟨b, toString g', ar, none, false⟩
          -- the λ□ body is no function yet (`StateM` in the type): the constant itself stays
          if headArity b == 0 && g' == g then
            if let some d := d then if d.params.size > 0 then
              a := a.push ⟨.const (env.kn g), toString g, d.params.size, none, false⟩
  -- the other builtins stay too: they are run on numbers, and lemmas start from them
  for g in builtinNames do
    if (env.P.decl? g).isNone then
      if let some b := bodyVia env.E.T.lenv 8 (toKername g) then
        unless a.any (teq b ·.body) do a := a.push ⟨b, toString g, builtinArity g, some g, true⟩
  return a

/-- `keepFor` for an alternative of `cases`, with the calls that stay up to the jumps. These come first: a builtin that `keepFor` adds
is run on numbers. A call whose value has a name that the alternative uses stays too (`keep`: the calls that stay for the code around);
before a jump any call whose value has a name: the name is the argument of the jump. -/
def keepAlt (keep : Array Keep) (Γ : Ctx) (c : Code .pure) : M (Array Keep) := do
  let add (a : Array Keep) (k : Keep) : Array Keep := if a.any (teq k.body ·.body) then a else a.push k
  let a := (← keepFor c).foldl (init := (← read).jkeep) add
  let used := c.collectUsed {}
  let K := if Γ.J.isEmpty then Γ.K.filter (used.contains ·.1) else Γ.K
  return (keep.filter fun k => K.any fun (_, s) => !isV s && teq (spine s []).1 k.body).foldl (init := a) add

def nenv (Γ : Ctx) (keep : Array Keep) : M NEnv :=
  return ⟨(← read).E, Γ, keep, fun u s => (runMatch Γ [] u s).map (·.1)⟩

/-- `f` on the part of the term in the focus. -/
def onFocus {α : Type} (f : LBTerm → List (List Dir × α)) (t : LBTerm) : M (List (List Dir × α)) := do
  let q := (← read).focus
  match (if q.isEmpty then none else subAt q t) with
  | some u => return (f u).map fun (p, a) => (q ++ p, a)
  | none => return f t

/-- A try with a part of the steps, so that a bad candidate does not use up all of them. -/
def attempt {α : Type} (x : M α) : M (Option α) := do
  let σ ← get
  let own := min σ.steps (σ.steps / 4 + (← read).part)
  modify fun σ => { σ with steps := own }
  let r ← try some <$> x catch _ => modify (fun σ' => { σ' with blk := σ.blk }); pure none
  modify fun σ' => { σ' with steps := σ.steps - (own - σ'.steps) }
  return r

def inFocus {α : Type} (q : List Dir) (x : M α) : M α := withReader (fun e => { e with focus := q }) x

/-- For another term: no focus. -/
def noFocus {α : Type} (x : M α) : M α := withReader (fun e => { e with focus := [], jfocus := [], jkeep := #[] }) x

/-- The largest parts at strict positions that are not values. -/
partial def outerParts (t : LBTerm) : List (List Dir × LBTerm) :=
  match t with
  | .app u v =>
    if isV t then [] else
    let l := match u with
      | .app .. | .case .. | .letIn .. | .proj .. => (outerParts u).map fun (p, s) => (.appL :: p, s)
      | _ => []
    l ++ (if isV v then [] else List.cons (List.cons .appR [], v) [])
  | .letIn _ a _ => if isV a then [] else List.cons (List.cons .letB [], a) []
  | .case _ d _ => if isV d then [] else List.cons (List.cons .scrut [], d) []
  | .proj _ d => if isV d then [] else List.cons (List.cons .proj [], d) []
  | _ => []

/-- Drop the parts whose values the reduction does not use, also below a binder: the branch of `ite` that is not taken is an
argument, `(λ a b. case d of …) A B`. All parts get names; if the rest reduces to a term without one of them, or to one
of them, that is the result. -/
partial def simp (S : NEnv) (t : LBTerm) (d : Nat) : N (LBTerm × KC) := do
  if d > 12 || !(← tick) then return (t, .refl)
  let parts := outerParts t
  if parts.isEmpty then return (t, .refl)
  for (p, s) in parts do
    let (s', k) ← simp S s d
    match k with
    | .refl => continue
    | _ =>
      let some t1 := atPath p (fun _ => some s') t | continue
      let (t2, k2) ← nf S t1
      let (t3, k3) ← simp S t2 d
      return (t3, seqK (atP p k) (seqK k2 k3))
  -- the names
  let ys := parts.zipIdx.map fun (_, i) => (⟨.num (.str .anonymous "_part") (d + i)⟩ : FVarId)
  let mut u := t
  for ((p, _), y) in parts.zip ys do
    match atPath p (fun _ => some (.fvar y)) u with
    | some u' => u := u'
    | none => return (t, .refl)
  let S' : NEnv := { S with Γ := { S.Γ with V := ys.reverse.map (·, .top) ++ S.Γ.V } }
  let (r, k) ← nf S' u
  let (r, k) ← match k with
    | .refl => pure (r, k)
    | _ => do
      let (r', k') ← simp S' r (d + parts.length)
      pure (r', seqK k k')
  let useful := ys.any fun y => !hasFVar y r || (match r with | .fvar z => z == y | _ => false)
  if !useful then return (t, .refl)
  -- the steps, from the last name to the first
  let mut res := r
  let mut kres := k
  for ((p, s), y) in (parts.zip ys).reverse do
    let k1 := seqK (.name p) (match kres with | .refl => .refl | k => .letBody y k)
    if !hasFVar y res then
      kres := seqK k1 .letDrop
    else
      match res with
      | .fvar _ => res := s; kres := seqK k1 .letId
      | _ => res := .letIn .anon s (absV y 0 res); kres := k1
  return (res, kres)

/-- Reduce the part in the focus. -/
def norm (Γ : Ctx) (keep : Array Keep) (t : LBTerm) : M (LBTerm × KC) := do
  let q := (← read).focus
  match (if q.isEmpty then none else subAt q t) with
  | some u =>
    let (u', k) ← go u
    return ((atPath q (fun _ => some u') t).getD t, atP q k)
  | none => go t
where go (t : LBTerm) : M (LBTerm × KC) := do
  let S ← nenv Γ keep
  let n := (← get).steps
  if n == 0 then giveUp "no steps left"
  if (← IO.getNumHeartbeats) > (← read).limit then giveUp "the search takes too long"
  say fun _ => s!"norm {ppT 5 t}"
  let (r, n') := (nf S t).run (min n 4000)
  -- the parts that are not used; without a result in 4000 steps the term stays
  let own := if n' == 0 then 0 else min n 4000
  let ((ts, ks), m) := (simp S r.1 0).run own
  let r := if m == 0 then r else (ts, seqK r.2 ks)
  say fun _ => s!"  = {ppT 5 r.1}   ({min n 4000 - n'} steps)"
  if (← read).trace then
    match kstep S.E Γ r.2 t with
    | some t' => unless teq t' r.1 do say fun _ => s!"BAD STEP: the checker gets {ppT 6 t'}"
    | none => say fun _ => "BAD STEP: the checker refuses the steps of this reduction"
  modify fun σ => { σ with steps := n - (min n 4000 - n') - (own - m) }
  if n' == 0 then giveUp "reduction does not stop"
  return r

/-- Is there a `case □` that has no value? -/
partial def absurdPath (t : LBTerm) : Option (List Dir) :=
  match t with
  | .case _ .box brs => if brs.length != 1 then some [] else none
  | .case _ d _ => (absurdPath d).map (.scrut :: ·)
  | .app u v => ((absurdPath u).map (.appL :: ·)).orElse fun _ => (absurdPath v).map (.appR :: ·)
  | .letIn _ a _ => (absurdPath a).map (.letB :: ·)
  | .proj _ d => (absurdPath d).map (.proj :: ·)
  | _ => none

/-! ## Progress -/

/-- What `progress` did: the new context, the new term, and the rule around the rest of the certificate. -/
structure Prog' where
  Γ : Ctx
  t : LBTerm
  wrap : CC → CC

def conv (k : KC) (c : CC) : CC := match k with
  | .refl => c
  | k => .conv k c

/-- The variable that a `case` or projection at a strict position waits for. -/
partial def waitsFor (t : LBTerm) : Option (List Dir × FVarId) :=
  match t with
  | .case _ (.fvar x) _ => some (List.cons .scrut [], x)
  | .proj _ (.fvar x) => some (List.cons .proj [], x)
  | .case _ d _ => (waitsFor d).map fun (p, x) => (.scrut :: p, x)
  | .proj _ d => (waitsFor d).map fun (p, x) => (.proj :: p, x)
  | .letIn _ a _ => (waitsFor a).map fun (p, x) => (.letB :: p, x)
  | .app u v =>
    let r := (waitsFor u).map fun (p, x) => (.appL :: p, x)
    r.orElse fun _ => match (waitsFor v).map fun (p, x) => (.appR :: p, x) with
      | some r => some r
      | none => match u with
        | .fvar x => some (List.cons .appL [], x)
        | _ => none
  | _ => none

/-- Unfold the head of a kept call once: the step and the result. -/
def unfoldCall (u : LBTerm) : Option (LBTerm × KC) :=
  let (h, as) := spine u []
  let n := as.length
  match h with
  | .lambda _ b => match as with
    | a :: rest => if !isV a then none else some (mkApps (csubst a 0 b) rest, atP (List.replicate (n - 1) .appL) .beta)
    | [] => none
  | .fix defs i => match cunfoldFix defs i with
    | some (narg, fn) =>
      if n < narg + 1 || !(as.take (narg + 1)).all isV then none else
      some (mkApps fn as, atP (List.replicate (n - (narg + 1)) .appL) .fix)
    | none => none
  | _ => none

/-- Use a lemma on numbers somewhere in `t` (each with its result). -/
def lemmaSteps (E : CEnv) (Γ : Ctx) (u : LBTerm) : List (LBTerm × KC) :=
  E.L.toList.zipIdx.filterMap fun (l, i) =>
    match runMatch Γ l.ps u l.s with
    | some (k, ms) =>
      match ms.mapM (·.2) with
      | some as => if as.all (numArgB E Γ) then some (fsub (l.ps.zip as) l.s', seqK k (.lem i as)) else none
      | none => none
    | none => none

/-- The arguments and `let` values at strict positions that are not values, with their paths, outer ones first. The λ□ term
computes them before it goes on; LCNF may not compute them at all (the branches of `ite` are arguments). -/
partial def pending (t : LBTerm) : List (List Dir × LBTerm) :=
  match t with
  | .app u v =>
    if isV t then [] else
    let here : List (List Dir × LBTerm) := if isV v then [] else (List.cons .appR [], v) :: []
    (pending u).map (fun (p, s) => (.appL :: p, s)) ++ here ++ (pending v).map fun (p, s) => (.appR :: p, s)
  | .letIn _ a _ =>
    let here : List (List Dir × LBTerm) := if isV a then [] else (List.cons .letB [], a) :: []
    here ++ (pending a).map fun (p, s) => (.letB :: p, s)
  | .case _ d _ => (pending d).map fun (p, s) => (.scrut :: p, s)
  | .proj _ d => (pending d).map fun (p, s) => (.proj :: p, s)
  | _ => []

/-- Does the reduction wait for the value of a ghost? Then the λ□ term needs that value: the ghost was a wrong choice. -/
def waitsForGhost (t : LBTerm) : M Bool := do
  let isG (x : FVarId) : Bool := match x.name with | .num (.str .anonymous s) _ => s == "_ghost" | _ => false
  let t := match (← read).focus with | [] => t | q => (subAt q t).getD t
  return match waitsFor t, t with
  | some (_, x), _ => isG x
  | none, .fvar x => isG x
  | none, _ => false

/-- Name the first pending computation whose value the λ□ term does not ask for: from the outer or from the inner ones. -/
def dropPending (Γ : Ctx) (keep : Array Keep) (t : LBTerm) (inner : Bool := true) : M (Option Prog') := do
  let parts ← onFocus pending t
  for (p, u) in (if inner then parts.reverse else parts) do
    let z ← freshVar "_ghost"
    let some t0 := atPath p (fun _ => some (.fvar z)) t | continue
    let Γ' := Γ.ghost z .top u
    let (t', k) ← norm Γ' keep t0
    if inner then if ← waitsForGhost t' then continue
    return some ⟨Γ', t', fun c => .ghost z (.strict p) (conv (seqK (atP p (.eqR (Γ'.K.length - 1))) k) c)⟩
  return none

/-- The literals at strict positions of `t`, the longest term first: a literal constant, or an operation on literals that the code does not call
(`all`: any operation on literals). With the path, the term, the same term without the names of literals, and the number. -/
def litCalls (Γ : Ctx) (keep : Array Keep) (t : LBTerm) (all : Bool) : M (List (List Dir × LBTerm × LBTerm × Nat)) := do
  let E := (← read).E
  let lits := (← read).lits
  return (← onFocus stuckCalls t).reverse.filterMap fun (p, u) =>
    let isLit := match u with
      | .const kn => lits.any fun (_, k) => k == kn
      | .app .. => keep.any fun k => (k.eager || all && k.builtin.isSome) && teq (spine k.body []).1 (spine u []).1
      | _ => false
    if !isLit then none else
    let θ := (fvars u).filterMap fun x => Γ.K.findSome? fun (y, s) =>
      if y == x && isClosed s && (litVal E litDepth s).isSome then some (x, s) else none
    let u' := fsub θ u
    if isClosed u' then (litVal E litDepth u').map (p, u, u', ·) else none

/-- A name of type `nat` for a literal in the way. -/
def litGhost (Γ : Ctx) (keep : Array Keep) (t : LBTerm) (all : Bool := false) : M (Option Prog') := do
  for (p, u, u', n) in ← litCalls Γ keep t all do
    let some (k0, _) := runMatch Γ [] u u' | continue
    let z ← freshVar "_lit"
    let some t0 := atPath p (fun _ => some (.fvar z)) t | continue
    let Γ' := Γ.ghost z .nat u'
    let (t', k) ← norm Γ' keep t0
    return some ⟨Γ', t', fun c => .ghostLet z (.lit (.nat n)) (.litE u') (conv (seqK (atP p (seqK k0 (.eqR (Γ'.K.length - 1)))) k) c)⟩
  return none

/-- The value of a builtin on literals that the code does not call and whose value is not a number. -/
def litRun (Γ : Ctx) (keep : Array Keep) (t : LBTerm) : M (Option Prog') := do
  let E := (← read).E
  for (p, u) in ← onFocus stuckCalls t do
    let (h, as) := spine u []
    unless !as.isEmpty && keep.any fun k => k.eager && teq (spine k.body []).1 h do continue
    let θ := (fvars u).filterMap fun x => Γ.K.findSome? fun (y, s) =>
      if y == x && isClosed s && (litVal E litDepth s).isSome then some (x, s) else none
    let u' := fsub θ u
    unless isClosed u' && (litVal E litDepth u').isNone do continue
    -- without fuel: from the table only
    let some v := evalC E 0 u' | continue
    let some (k0, _) := runMatch Γ [] u u' | continue
    let some t0 := atPath p (fun _ => some v) t | continue
    let (t', k) ← norm Γ keep t0
    return some ⟨Γ, t', conv (seqK (atP p (seqK k0 (.run 4000))) k)⟩
  return none

/-- One step of progress for a reduced term: name the first call in the way, or unfold it, or open the value of the
variable that a `case` waits for. -/
def progress (Γ : Ctx) (keep : Array Keep) (t : LBTerm) (ghosts : Bool) (drop : Bool := false) : M (Option Prog') := do
  let E := (← read).E
  let calls := (← onFocus stuckCalls t).filter fun (_, u) => match spine u [] with
    | (.lambda .., as) | (.fix .., as) | (.fvar _, as) => as.all isV
    | (.proj _ (.fvar _), []) => true
    | (.const _, as) => as.all isV
    | _ => false
  let builtinCall (u : LBTerm) : Bool :=
    let h := (spine u []).1
    keep.any fun k => k.builtin.isSome && teq (spine k.body []).1 h
  -- a literal that LCNF has not bound (or not yet), or an operation on literals that the code does not call: a name for it, the longest first
  if let some p ← litGhost Γ keep t then return some p
  -- a test on literals that the code does not call (`5 < 1000000000`): its value
  if let some p ← litRun Γ keep t then return some p
  -- a lemma that gives a variable or a number
  for (p, u) in calls do
    for (u', k) in lemmaSteps E Γ u do
      if isV u' && !(match u' with | .app .. => !isNum u' | _ => false) then
        let some t0 := atPath p (fun _ => some u') t | continue
        let (t', k') ← norm Γ keep t0
        return some ⟨Γ, t', conv (seqK (atP p k) k')⟩
  -- a name for a call, if the reduction goes on then
  if ghosts then
    for (p, u) in calls do
      if p.isEmpty then continue
      -- not the first part of a longer call
      if p.getLast? == some .appL && (spine u []).2.length < headArity (spine u []).1 then continue
      -- not a function that stays by its name, unless it is an argument (`counter >>= f`): its calls have the name `z` then
      if p.getLast? != some .appR && keep.any fun k => k.arity > 0 && teq k.body u && (match u with | .const _ => true | _ => false) then continue
      let z ← freshVar "_ghost"
      let some t0 := atPath p (fun _ => some (.fvar z)) t | continue
      let Γ' := Γ.ghost z .top u
      let k0 : KC := atP p (.eqR (Γ'.K.length - 1))
      let (t', k) ← norm Γ' keep t0
      if drop then if ← waitsForGhost t' then continue
      match k with
      | .refl => continue
      | _ => return some ⟨Γ', t', fun c => .ghost z (.strict p) (conv (seqK k0 k) c)⟩
  if drop then
    if let some p ← dropPending Γ keep t then return some p
  -- unfold a call; a closed one is run
  for (p, u) in calls do
    if let (.const kn, as) := spine u [] then
      if let some b := (lookupConst E.T.lenv kn).bind (·.cst_body) then
        let some t0 := atPath p (fun _ => some (mkApps b as)) t | continue
        let (t', k) ← norm Γ (keep.filter fun k => !teq k.body (.const kn)) t0
        return some ⟨Γ, t', conv (seqK (atP (p ++ List.replicate as.length .appL) .delta) k)⟩
    if isClosed u && builtinCall u then
      if let some v := runC E u then
        let some t0 := atPath p (fun _ => some v) t | continue
        let (t', k) ← norm Γ keep t0
        return some ⟨Γ, t', conv (seqK (atP p (.run 4000)) k)⟩
    if let some (u', ku) := unfoldCall u then
      let some t0 := atPath p (fun _ => some u') t | continue
      modify fun σ => { σ with tried := σ.tried + 1 }
      let (t', k) ← norm Γ keep t0
      return some ⟨Γ, t', conv (seqK (atP p ku) k)⟩
  -- the value of a variable
  if let some (p, x) := (← onFocus (fun u => (waitsFor u).toList) t).head? then
    if let some ((_, s), i) := Γ.K.zipIdx.find? fun ((y, _), _) => y == x then
      let some t0 := atPath p (fun _ => some s) t | return none
      let k0 := atP p (.eqL (Γ.K.length - 1 - i))
      let kx : KC × LBTerm := match unfoldCall s with
        | some (s', ks) => (atP p ks, (atPath p (fun _ => some s') t).getD t0)
        | none => (.refl, t0)
      let (t', k) ← norm { Γ with K := Γ.K } keep kx.2
      if teq t' t then return none
      return some ⟨Γ, t', conv (seqK (seqK k0 kx.1) k)⟩
  return none

/-! ## Arguments and entries -/

/-- An argument of an entry with parameter type `A`: the λ□ term that is asked for, a hole for one at `top`. -/
inductive ArgS where
  | var (y : FVarId)
  | erased
  | hole (m : FVarId) (dflt : LBTerm)

def ArgS.term : ArgS → LBTerm
  | .var y => .fvar y
  | .erased => .box
  | .hole m _ => .fvar m

/-- `none`: the type of the argument does not fit. -/
def argS (Γ : Ctx) (a : Arg .pure) (A : RT) : M (Option ArgS) := do
  match A with
  | .top =>
    let d : LBTerm := match a with
      | .fvar y => if typeIn Γ.D y == some .erased then .box else .fvar y
      | _ => .box
    return some (.hole (← freshVar "_hole") d)
  | .erased => match a with
    | .fvar y => return if typeIn Γ.D y == some .erased then some .erased else none
    | _ => return some .erased
  | A => match a with
    | .fvar y => return if typeIn Γ.D y == some A then some (.var y) else none
    | _ => return none

def argsS (Γ : Ctx) (args : List (Arg .pure)) (As : List RT) : M (Option (List ArgS)) := do
  if args.length != As.length then return none
  let mut r : Array ArgS := #[]
  for (a, A) in args.zip As do
    match ← argS Γ a A with
    | some s => r := r.push s
    | none => return none
  return some r.toList

def argC (ms : Metas) : ArgS → AC
  | .var _ => .fvar
  | .erased => .erased
  | .hole m d => .top (((ms.find? (·.1 == m)).bind (·.2)).getD d)

def holes (as : List ArgS) : List FVarId := as.filterMap fun
  | .hole m _ => some m
  | _ => none

/-- The λ□ term of code that has constructors, projections and `List.concat` only. -/
def lineTerm (E : CEnv) (ps : List (FVarId × RT)) (c : Code .pure) : Option LBTerm :=
  go (ps.map fun (x, A) => (x, match A with | .erased => .box | _ => .fvar x)) c
where
  go (θ : List (FVarId × LBTerm)) : Code .pure → Option LBTerm
    | .return x => (θ.find? (·.1 == x)).map (·.2)
    | .let ⟨x, _, _, .const g _ args _⟩ k => do
      let f ← (E.ctorOf g).map (fun (ind, i) => LBTerm.construct ind i []) <|>
        if g.toString.startsWith "List.concat._at_.Array.push" then
          (E.ctorOf ``List.nil).bind fun n => (E.ctorOf ``List.cons).map (concatT n) else none
      let as ← args.toList.mapM fun
        | .fvar y => (θ.find? (·.1 == y)).map (·.2)
        | _ => some .box
      go ((x, mkApps f as) :: θ) k
    | .let ⟨x, _, _, .proj tn i y _⟩ k => do
      let (_, s) ← θ.find? (·.1 == y)
      let List.cons (n, List.cons p []) _ := E.ctors.toList.filter fun (n, _) => n.getPrefix == tn | none
      let (np, _) ← E.T.P.ctor? n
      go ((x, .proj ⟨p.1, np, i⟩ s) :: θ) k
    | _ => none

/-- Where a term with holes is in `t`: the steps on `t` (`conv`), the proof that it has a value, and the holes. -/
def locate (Γ : Ctx) (t s : LBTerm) (as : List ArgS) (tryRun : Bool := true) : M (Option (KC × EC × Metas)) := do
  let E := (← read).E
  let ms := holes as
  for (p, u) in ← onFocus stuckCalls t do
    if let some (k, ms) := runMatch Γ ms u s then return some (atP p k, .strict p, ms)
  let n := Γ.K.length
  for ((_, u), i) in Γ.K.zipIdx do
    if let some (k, ms) := runMatch Γ ms u s then
      return some (.refl, (match k with | .refl => .known (n - 1 - i) | k => .step (.known (n - 1 - i)) k), ms)
  -- a part of a term of the precondition
  for ((z, u), i) in Γ.K.zipIdx do
    if isPreVar z then
      for (p, u) in stuckCalls u do
        if let some (k, ms) := runMatch Γ ms u s then
          let e : EC := .sub (.known (n - 1 - i)) p
          return some (.refl, (match k with | .refl => e | k => .step e k), ms)
  if tryRun then
    -- closed after the values of its variables
    let dflt := as.filterMap fun | .hole m d => some (m, d) | _ => none
    let s' := fsub dflt s
    let mut c := s'
    for _ in List.range 12 do
      if noFV c then break
      let θ := (fvars c).filterMap fun x => ((Γ.K.find? fun (y, sx) => y == x && isV sx).orElse fun _ =>
        Γ.K.find? fun (y, _) => y == x).map fun (_, sx) => (x, sx)
      c := fsub θ c
    if isClosed c then
      if (runC E c).isSome then
        if let some (k, _) := runMatch Γ [] c s' then
          return some (.refl, (match k with | .refl => .run 4000 c | k => .step (.run 4000 c) k), [])
  -- a constructor value: the call does not stand in the term (`Array.mkEmpty 0`, where the term has `Array.mk □ []`)
  let dflt := as.filterMap fun | .hole m d => some (m, d) | _ => none
  let s' := fsub dflt s
  if let .construct .. := (spine s' []).1 then
    if isV s' && vformB E Γ s' then return some (.refl, .vform s', [])
  return none

def splitArr : Nat → RT → List RT × RT
  | 0, A => ([], A)
  | n + 1, .arr a b => let (as, A) := splitArr n b; (a :: as, A)
  | _, A => ([], A)

def tauFor (Γ : Ctx) (e : Ent) (args : List (Arg .pure)) (res : Option RT) : List RT :=
  let τ := (e.As.zip args).foldl (init := []) fun τ (A, a) => match a with
    | .fvar y => match typeIn Γ.D y with
      | some A' => unify τ A A'
      | none => τ
    | _ => τ
  let τ := match res with
    | some B => unify τ (e.B) B
    | none => τ
  tauList τ 12

/-- Show the precondition `(s, s')` of an entry from the known equations: `s` is the right side of an equation of a variable whose
value `s'` is known too. -/
def showPre (Γ : Ctx) (s s' : LBTerm) : Option (EC × KC) :=
  let n := Γ.K.length
  let es := Γ.K.zipIdx
  es.findSome? fun ((y, a), i) =>
    if !teq a s' then none else
    es.findSome? fun ((y', u), j) =>
      if y' != y || i == j then none else
      match runMatch Γ [] u s, runMatch Γ [] s u with
      | some (k, _), some (k', _) =>
        let e : EC := .known (n - 1 - j)
        some (match k with | .refl => e | k => .step e k, seqK k' (seqK (.eqR (n - 1 - j)) (.eqL (n - 1 - i))))
      | _, _ => none

/-- What is known here and may matter to the callee: a variable whose value is a constructor and which is computed by a term
over the arguments `ys` (as parameters `ps`). -/
def preCands (Γ : Ctx) (ys : List (Option FVarId)) (ps : List FVarId) : List (LBTerm × LBTerm) :=
  let θ := ys.zipIdx.filterMap fun (y, j) => y.map fun y => (y, LBTerm.fvar (ps.getD j default))
  let isCtor (s : LBTerm) : Bool := isV s && isClosed s && match (spine s []).1 with | .construct .. => true | _ => false
  let es := Γ.K.filterMap fun (y, a) =>
    if !isCtor a then none else
    (Γ.K.find? fun (y', u) => y' == y && !isV u).bind fun (_, u) => Id.run do
      let mut b := u
      for _ in List.range 12 do
        let ρ := (fvars b).filterMap fun x =>
          if θ.any (·.1 == x) then none else (Γ.K.find? (·.1 == x)).map fun (_, s) => (x, s)
        if ρ.isEmpty then break
        b := fsub ρ b
      b := fsub θ b
      let fs := fvars b
      if tsize b > 5000 || fs.isEmpty || !fs.all ps.contains then return none
      return some (b, a)
  es.foldl (init := []) fun l p => if l.any fun q => teq q.1 p.1 && teq q.2 p.2 then l else l ++ List.cons p []

/-- Use the entry `e` for the call `g args`. -/
def useEntry (Γ : Ctx) (t : LBTerm) (r : Ref) (e : Ent) (args : List (Arg .pure)) (res : Option RT) (tryRun : Bool) :
    M (Option (KC × LC)) := do
  let n := e.ps.length
  if args.length < n then return none
  let τ := tauFor Γ e args res
  let (As', _) := splitArr (args.length - n) (e.B.subst (tauOf τ))
  let some as ← argsS Γ args (e.As.map (·.subst (tauOf τ)) ++ As') | return none
  let ts := as.map ArgS.term
  let s := mkApps (fsub (e.ps.zip (ts.take n)) e.t) (ts.drop n)
  -- the precondition (its variables are arguments with a type, so there is no hole in it)
  let θ := e.ps.zip (ts.take n)
  let some pre := e.pre.mapM fun (s, s') => showPre Γ (fsub θ s) (fsub θ s') | return none
  let some (k, ec, ms) ← locate Γ t s as tryRun | return none
  return some (k, .call r τ (as.map (argC ms)) ec pre)

/-- The parts of a call `u` as arguments `ys` or fixed: the arguments of a new entry over `ps`. -/
def generalise (Γ : Ctx) (as : List LBTerm) (ys : List (Option FVarId)) (ps : List FVarId) (deep : Bool := false) :
    M (Option (List LBTerm)) := do
  let expand (s : LBTerm) : LBTerm := Id.run do
    let mut s := s
    for _ in List.range 12 do
      let ρ := (fvars s).filterMap fun x => (Γ.K.find? fun (y, sx) => y == x && isV sx).map fun (_, sx) => (x, sx)
      if ρ.isEmpty then break
      s := fsub ρ s
    return s
  -- `deep`: the values of the arguments are replaced also inside a fixed argument (`(f l).run s` for `f l s`)
  let vals := if deep then (ys.filterMap id).filterMap fun y =>
      (Γ.K.find? fun (z, s) => z == y && isV s && tsize s > 1).map fun (_, s) => (y, expand s) else []
  let vals := (vals.toArray.qsort fun a b => tsize a.2 > tsize b.2).toList
  let rs := match (← get).blk with | some b => b.rs | none => []
  let mut used : Array Nat := #[]
  let mut tm : Array LBTerm := #[]
  let ysi := ys.zipIdx
  for a in as do
    if let .box := a then tm := tm.push .box; continue
    let fits := ysi.filter fun (y, _) => match y with
      | some y => (runMatch Γ [] a (.fvar y)).isSome
      | none => false
    match (fits.find? fun (_, j) => !used.contains j).orElse (fun _ => fits.head?) with
    | some (_, j) => used := used.push j; tm := tm.push (.fvar (ps.getD j default))
    | none =>
      -- a fixed argument, or one that contains arguments
      let mut b := if vals.isEmpty then a else vals.foldl (fun b (y, s) => replT s y b) (expand a)
      let θ := ysi.filterMap fun (y, j) => y.map fun y => (y, LBTerm.fvar (ps.getD j default))
      for _ in List.range 8 do
        let out := (fvars b).filter fun x => !(θ.any (·.1 == x)) && !rs.contains x
        if out.isEmpty then break
        let ρ := out.filterMap fun x => (Γ.K.find? fun (y, sx) => y == x && isV sx).map fun (_, sx) => (x, sx)
        b := fsub ρ b
      b := fsub θ b
      if (fvars b).all (fun x => ps.contains x) then tm := tm.push b else return none
  return some tm.toList

/-! ## The relation on code -/

def isRecursive (g : Name) : M Bool := do return ((← read).reach.getD g []).contains g

/-- Does the newest equation give its variable another constructor than an older one? -/
def findClash (Γ : Ctx) : Option (Nat × Nat) :=
  let n := Γ.K.length
  (List.range (n - 1)).findSome? fun i => if clashB Γ (n - 1) i then some (n - 1, i) else none

mutual
/-- Relate `t` to the code. -/
partial def rel (tv : TV) (keep : Array Keep) (Γ : Ctx) (B : RT) (t : LBTerm) (code : Code .pure) (depth : Nat) : M CC := do
  if depth > 400 then giveUp "too deep"
  let (t1, k1) ← norm Γ keep t
  if let some p := absurdPath t1 then return conv k1 (.absurd p)
  if let some (i, j) := findClash Γ then return .clash i j
  match code with
  | .fun d k _ =>
    let σ ← get
    try conv k1 <$> rel' tv keep Γ B t1 code depth
    catch e =>
      modify fun σ' => { σ' with blk := σ.blk }
      match ← earlyFun tv keep Γ B t d k depth with
      | some c => return c
      | none => throw e
  | _ => conv k1 <$> rel' tv keep Γ B t1 code depth

/-- A function that the reduction has applied and lost: `(fun f => f (f 5)) g` reduces to `g (g 5)`, and `g 5` further. The first terms of the
reduction still have it as an argument, before the calls of it are unfolded. -/
partial def earlyFun (tv : TV) (keep : Array Keep) (Γ : Ctx) (B : RT) (t : LBTerm) (d : FunDecl .pure) (k : Code .pure) (depth : Nat) :
    M (Option CC) := do
  let (As, A, tv') ← sigRT tv d.params d.type
  let S ← nenv Γ keep
  let scope := Γ.vars
  let mut seen : Array LBTerm := #[]
  for m in List.range 200 do
    let ((t0, k0), left) := (nf S t).run m
    for s in innerFuns t0 (funVals t0 #[]) do
      if headArity s == 0 || seen.any (teq s) || !(fvars s).all scope.contains then continue
      seen := seen.push s
      let r ← attempt do
        let b ← noFocus (rel tv' keep (Ctx.pars { Γ with J := [] } (funParams d) As) A (mkApps s ((funParams d).map .fvar)) d.value (depth + 1))
        let keep' := List.cons ⟨s, "function", headArity s, none, false⟩ keep.toList |>.toArray
        return CC.func (.vform s) As A b (conv k0 (← rel tv keep' (Γ.bind d.fvarId (arrs As A) s) B t0 k (depth + 1)))
      if r.isSome then return r
    if left > 0 then break
  return none

partial def rel' (tv : TV) (keep : Array Keep) (Γ : Ctx) (B : RT) (t : LBTerm) (code : Code .pure) (depth : Nat) : M CC := do
  say fun _ => match code with
    | .let d _ => s!"let {d.fvarId.name} ({d.binderName}) := {match d.value with | .const g .. => toString g | _ => "…"}"
    | .fun d _ _ => s!"fun {d.fvarId.name}" | .jp d _ => s!"jp {d.fvarId.name}" | .jmp j _ => s!"jmp {j.name}"
    | .cases c => s!"cases {c.discr.name}" | .return x => s!"return {x.name}" | _ => "other"
  match code with
  | .return x =>
    if (← read).focus.isEmpty then return ← toVar keep Γ B t x 60
    inFocus [] do
      let (t, k) ← norm Γ keep t
      conv k <$> toVar keep Γ B t x 60
  | .unreach _ =>
    match ← progress Γ keep t true with
    | some p =>
      if let some q := absurdPath p.t then return p.wrap (.absurd q)
      p.wrap <$> rel' tv keep p.Γ B p.t code (depth + 1)
    | none => giveUp "unreach: the λ□ term is not absurd"
  | .let d k =>
    let (wrap, Γ1, t1, l) ← letv tv keep Γ t d
    let some (A, s) := letOut (← read).E (← cents) Γ1.D Γ1 t1 l d.value | giveUp s!"let {d.binderName}: rule fails"
    let c ← rel tv keep (Γ1.bind d.fvarId A s) B t1 k (depth + 1)
    return wrap (.letv l c)
  | .fun d k _ =>
    let (As, A, tv') ← sigRT tv d.params d.type
    let ps := funParams d
    let vals := funVals t (if isFn t then #[t] else #[])
    let vals := Γ.K.foldl (init := vals) fun a (_, s) => funVals s a
    let vals := innerFuns t vals
    -- function values, then what the λ□ term still has to compute
    let parts := (vals.toList.filter fun s => headArity s != 0).map (fun s => (s, EC.vform s)) ++
      (← onFocus pending t).map fun (p, s) => (s, EC.strict p)
    let tryVal (s : LBTerm) (e : EC) : M CC := do
      let b ← noFocus (rel tv' keep (Ctx.pars { Γ with J := [] } ps As) A (mkApps s (ps.map .fvar)) d.value (depth + 1))
      let Γ' := Γ.bind d.fvarId (arrs As A) s
      -- the term that is computed becomes the variable at once
      let (t1, k1) := match e with
        | .strict p => match atPath p (fun _ => some (.fvar d.fvarId)) t with
          | some t1 => (t1, atP p (.eqR (Γ'.K.length - 1)))
          | none => (t, .refl)
        | _ => (t, KC.refl)
      let c ← rel tv keep Γ' B t1 k (depth + 1)
      return .func e As A b (conv k1 c)
    for (s, e) in parts do
      let σ ← get
      try return ← tryVal s e catch _ => modify fun σ' => { σ' with blk := σ.blk }
    -- functions that stand in the term only after the reduction goes on (`Array.all p` calls `anyM` with `!p`)
    let scope := Γ.vars
    let mut seen := vals
    for inner in List.cons true (List.cons false []) do
      let mut Γ1 := Γ
      let mut t1 := t
      for _ in List.range 6 do
        let some p ← dropPending Γ1 keep t1 inner | break
        Γ1 := p.Γ; t1 := p.t
        let new := (innerFuns t1 (funVals t1 #[])).filter fun s =>
          headArity s != 0 && (fvars s).all scope.contains && !seen.any (teq s)
        for s in new do
          seen := seen.push s
          let σ ← get
          if let some c ← attempt (tryVal s (.vform s)) then return c
          modify fun σ' => { σ' with blk := σ.blk }
    giveUp s!"fun {d.binderName}: no function value of the λ□ term fits ({parts.length} candidates)"
  | .jp d k => relJp tv keep Γ B t d k depth
  | .jmp j args =>
    let some (_, J) := Γ.J.find? (·.1 == j) | giveUp "jmp: unknown join point"
    let q := (((← read).jfocus.find? (·.1 == j)).map (·.2)).getD []
    if (← read).focus == q then return ← jump keep Γ t J args.toList 30
    inFocus q do
      let (t, k) ← norm Γ keep t
      conv k <$> jump keep Γ t J args.toList 30
  | .cases c =>
    match typeIn Γ.D c.discr with
    | some .nat =>
      let some (_, kz) := altFor c.alts.toList ``Nat.zero | giveUp "cases on Nat: no zero"
      let some (ps, ks) := altFor c.alts.toList ``Nat.succ | giveUp "cases on Nat: no succ"
      let p ← match ps with
        | p :: _ => pure p
        | [] => freshVar "_field"
      let E := (← read).E
      let cz ← rel tv (← keepAlt keep Γ kz) (Γ.eqn c.discr (.construct E.T.iid 0 [])) B t kz (depth + 1)
      let Γs := (Γ.fields ps (List.cons p []) (List.cons .nat [])).eqn c.discr (.app (.construct E.T.iid 1 []) (.fvar p))
      let cs ← rel tv (← keepAlt keep Γ ks) Γs B t ks (depth + 1)
      return .casesNat p cz cs
    | some (.mu bl j) =>
      let some ctors := bl[j]? | giveUp "cases: block"
      let E := (← read).E
      let mut r : Array (List FVarId × List FVarId × CC) := #[]
      for (n, Fs) in ctors do
        let some (ps, code) := altFor c.alts.toList n | giveUp s!"cases: no alternative {n}"
        let some (np, nfl) := E.T.P.ctor? n | giveUp s!"cases: {n} is not a constructor"
        let some (ind, ci) := E.ctorOf n | giveUp s!"cases: {n} is not in the λ□ environment"
        let vs ← (List.range np).mapM fun _ => freshVar "_par"
        let qs ← if ps.isEmpty then (List.range nfl).mapM fun _ => freshVar "_field" else pure ps
        let Ps := (Fs.take np).map (fldTy bl)
        let Γ' : Ctx := { Γ with V := parVars vs Ps ++ Γ.V }
        let Γ'' := (Γ'.fields ps qs ((Fs.drop np).map (fldTy bl))).eqn c.discr
          (mkApps (.construct ind ci []) (parTerms vs Ps ++ qs.map .fvar))
        r := r.push (vs, qs, ← rel tv (← keepAlt keep Γ code) Γ'' B t code (depth + 1))
      return .cases (r.toList.foldr (init := .nil) fun (vs, qs, c) rest => .cons vs qs c rest)
    | some .erased =>
      let some (ps, code) := onlyAlt c.alts.toList | giveUp "cases on an erased value"
      return .casesErased (← rel tv keep (Γ.pars ps (ps.map fun _ => .erased)) B t code (depth + 1))
    | _ => giveUp s!"cases: the type of the discriminant has no code ({c.typeName})"
  | _ => giveUp "code of another phase"

/-- `t` steps to the variable `x`. -/
partial def toVar (keep : Array Keep) (Γ : Ctx) (B : RT) (t : LBTerm) (x : FVarId) (fuel : Nat)
    (order : Option Bool := none) : M CC := do
  if let some p := absurdPath t then return .absurd p
  if let some (k, _) := runMatch Γ [] t (.fvar x) then
    unless typeIn Γ.D x == some B do giveUp "return: the type of the variable is not the result type"
    return conv k .ret
  -- a lemma on numbers
  for (p, u) in stuckCalls t do
    for (u', k) in lemmaSteps (← read).E Γ u do
      if let some t' := atPath p (fun _ => some u') t then
        if let some (k', _) := runMatch Γ [] t' (.fvar x) then
          return conv (seqK (atP p k) k') .ret
  if fuel == 0 then giveUp "return: the λ□ term does not reach the variable"
  if fuel > 10 then
    if let some (_, y) := waitsFor t then
      if let some (.mu bl j) := typeIn Γ.all y then
        if let some ctors := bl[j]? then
          if let some c ← attempt (splitOn keep Γ B t x y bl ctors) then return c
  -- what is still to compute may be of no use
  let σ ← get
  for inner in (match order with | some b => List.cons b [] | none => List.cons true (List.cons false [])) do
    try
      if let some p ← dropPending Γ keep t inner then
        return p.wrap (← toVar keep p.Γ B p.t x (min 20 (fuel - 1)) (some inner))
    catch _ => modify fun σ' => { σ' with blk := σ.blk }
  match ← progress Γ keep t false with
  | some p => p.wrap <$> toVar keep p.Γ B p.t x (fuel - 1)
  | none => giveUp "return: the λ□ term is stuck and is not the variable"

/-- `toVar` by a case distinction on `y` that LCNF has removed, because every alternative gives the discriminant back. -/
partial def splitOn (keep : Array Keep) (Γ : Ctx) (B : RT) (t : LBTerm) (x y : FVarId) (bl : Block)
    (ctors : List (Name × List RT)) : M CC := do
  let E := (← read).E
  let mut r : Array (List FVarId × List FVarId × CC) := #[]
  for (n, Fs) in ctors do
    let some (np, nfl) := E.T.P.ctor? n | giveUp s!"split: {n} is not a constructor"
    let some (ind, ci) := E.ctorOf n | giveUp s!"split: {n} is not in the λ□ environment"
    let vs ← (List.range np).mapM fun _ => freshVar "_par"
    let qs ← (List.range nfl).mapM fun _ => freshVar "_field"
    let Ps := (Fs.take np).map (fldTy bl)
    let Γ' : Ctx := { Γ with V := parVars vs Ps ++ Γ.V }
    let Γ'' := (Γ'.fields [] qs ((Fs.drop np).map (fldTy bl))).eqn y
      (mkApps (.construct ind ci []) (parTerms vs Ps ++ qs.map .fvar))
    let c ← if let some (i, j) := findClash Γ'' then pure (CC.clash i j) else do
      let (t1, k1) ← norm Γ'' keep t
      conv k1 <$> toVar keep Γ'' B t1 x 8
    r := r.push (vs, qs, c)
  return .split y (r.toList.foldr (init := .nil) fun (vs, qs, c) rest => .cons vs qs c rest)

partial def jump (keep : Array Keep) (Γ : Ctx) (t : LBTerm) (J : JP) (args : List (Arg .pure)) (fuel : Nat)
    (order : Option Bool := none) : M CC := do
  if let some p := absurdPath t then return .absurd p
  let some as ← argsS Γ args J.As | giveUp "jmp: types of the arguments"
  let s := fsub (J.ps.zip (as.map ArgS.term)) J.t
  if let some (k, ms) := runMatch Γ (holes as) t s then return conv k (.jmp (as.map (argC ms)))
  if fuel == 0 then giveUp "jmp: the λ□ term does not reach the term of the join point"
  let σ ← get
  for inner in (match order with | some b => List.cons b [] | none => List.cons true (List.cons false [])) do
    try
      if let some p ← dropPending Γ keep t inner then
        return p.wrap (← jump keep p.Γ p.t J args (min 12 (fuel - 1)) (some inner))
    catch _ => modify fun σ' => { σ' with blk := σ.blk }
  match ← progress Γ keep t false with
  | some p => p.wrap <$> jump keep p.Γ p.t J args (fuel - 1)
  | none => giveUp "jmp: the λ□ term is not that of the join point"

/-- A join point: its λ□ term is the term at a jump, generalised over the arguments. -/
partial def relJp (tv : TV) (keep : Array Keep) (Γ : Ctx) (B : RT) (t : LBTerm) (d : FunDecl .pure) (k : Code .pure)
    (depth : Nat) : M CC := do
  let (As, _, tv') ← sigRT tv d.params d.type
  let ps := funParams d
  let kb ← keepFor d.value
  let f := (← read).focus
  let withJ {α : Type} (q : List Dir) (x : M α) : M α :=
    withReader (fun e => { e with focus := q, jfocus := (d.fvarId, q) :: e.jfocus }) x
  let tryTerm (tj : LBTerm) (q : List Dir) : M (Option CC) := attempt do
    let b ← rel tv' kb (Γ.pars ps As) B tj d.value (depth + 1)
    let c ← withJ q (rel tv keep { Γ with J := (d.fvarId, ⟨ps, As, tj⟩) :: Γ.J } B t k (depth + 1))
    return .jp As tj b c
  let outer := Γ.vars
  -- the terms at the jumps, along the code before them
  let found ← IO.mkRef (#[] : Array (Bool × LBTerm))
  let _ ← attempt (withReader (fun e => { e with jbody := codeVars d.value }) (probe tv keep Γ B t k d.fvarId ps outer found (depth + 1)))
  let cs ← found.get
  let cands := cs.filter (·.1) ++ cs.filter (!·.1)
  -- one parameter: a part of the term that is computed before the jumps is its value, and the context stays
  let real := (ps.zip As).filter fun (_, A) => A != .erased
  if let List.cons (p, _) [] := real then
    for (q, _) in ← onFocus pending t do
      let some tj := atPath q (fun _ => some (.fvar p)) t | continue
      if let some c ← tryTerm tj q then return c
    -- the value stands at more than one place (`I.ctorIdx x` in several comparisons)
    for (q, s) in ← onFocus pending t do
      let some t1 := atPath q (fun _ => some (.fvar p)) t | continue
      let tj := replT s p t
      if teq t1 tj then continue
      say fun _ => s!"jp: at several places {ppT 4 s}"
      if let some c ← withReader (fun e => { e with jkeep := e.jkeep ++ kb }) (tryTerm tj f) then return c
  for (_, tj) in cands do
    if let some c ← tryTerm tj f then return c
  -- the same with the calls of the body kept up to the jumps
  for (_, tj) in cands.toList.take 6 do
    if let some c ← withReader (fun e => { e with jkeep := e.jkeep ++ kb }) (tryTerm tj f) then return c
  giveUp s!"jp: no term fits ({cands.size} candidates)"

/-- Walk to the jumps to `j` and collect candidates for its term. -/
partial def probe (tv : TV) (keep : Array Keep) (Γ : Ctx) (B : RT) (t : LBTerm) (code : Code .pure) (j : FVarId)
    (ps : List FVarId) (outer : List FVarId) (found : IO.Ref (Array (Bool × LBTerm))) (depth : Nat) : M Unit := do
  let (t, _) ← norm Γ keep t
  match code with
  | .let d k =>
    let (_, Γ1, t1, l) ← letv tv keep Γ t d
    let some (A, s) := letOut (← read).E (← cents) Γ1.D Γ1 t1 l d.value | return
    probe tv keep (Γ1.bind d.fvarId A s) B t1 k j ps outer found depth
  | .jp d' k =>
    probe tv keep Γ B t k j ps outer found depth
    -- jumps to `j` in the body of another join point: with the candidates for that one
    let (As', _, tv') ← sigRT tv d'.params d'.type
    let ps' := funParams d'
    let found' ← IO.mkRef (#[] : Array (Bool × LBTerm))
    withReader (fun e => { e with jbody := codeVars d'.value }) (probe tv keep Γ B t k d'.fvarId ps' Γ.vars found' depth)
    let cs ← found'.get
    for (_, c) in ((cs.filter (·.1)) ++ (cs.filter (!·.1))).toList.take 6 do
      try probe tv' keep (Γ.pars ps' As') B c d'.value j ps outer found depth catch _ => pure ()
  | .jmp j' args =>
    if j' != j then return
    -- an argument that is not a variable from outside stands at its place only: such a jump gives the term
    let clear := args.all fun | .fvar y => !outer.contains y | _ => true
    -- the terms without what is still to compute (inner parts, then outer parts), then the term as it is and after steps
    let mut stages : Array (Ctx × LBTerm) := #[]
    for inner in List.cons true (List.cons false []) do
      let mut Γ1 := Γ
      let mut t1 := t
      for _ in List.range 12 do
        match ← dropPending Γ1 keep t1 inner with
        | some p => Γ1 := p.Γ; t1 := p.t; stages := stages.push (Γ1, t1)
        | none => break
    let mut Γ1 := Γ
    let mut t1 := t
    for _ in List.range 6 do
      stages := stages.push (Γ1, t1)
      match ← progress Γ1 keep t1 false with
      | some p => Γ1 := p.Γ; t1 := p.t
      | none => break
    for (Γ, t) in stages do
      -- close `t` over the outer variables and the arguments
      let mut b := t
      let θ := (args.toList.zip ps).filterMap fun (a, p) => match a with
        | .fvar y => some (y, LBTerm.fvar p)
        | _ => none
      -- arguments by their values
      for (y, p) in θ.map fun (y, q) => (y, q) do
        for (z, s) in Γ.K do
          if z == y && !(outer.contains y) then
            match s with
            | .box | .fvar _ => pure ()
            | _ => b := repl s p b
      for _ in List.range 8 do
        let out := (fvars b).filter fun x => !(θ.any (·.1 == x)) && !outer.contains x && !ps.contains x
        if out.isEmpty then break
        b := fsub (out.filterMap fun x => (Γ.K.find? (·.1 == x)).map fun (_, sx) => (x, sx)) b
      -- LCNF has one variable for a constructor without fields that stands at several places. The body of the join point mentions a variable from
      -- outside that has this value only at the jump: the variable at all places of the constructor
      let jbody := (← read).jbody
      let b' := Γ.K.foldl (init := b) fun b (z, s) => match s with
        | .construct .. => if outer.contains z && jbody.contains z then replT s z b else b
        | _ => b
      let bs := if teq b b' then List.cons b [] else List.cons b' (List.cons b [])
      -- an argument that is in scope outside may also occur by itself: first all its occurrences, then none
      for c in bs.flatMap fun b => List.cons (fsub θ b) (List.cons (fsub (θ.filter fun (y, _) => !outer.contains y) b) []) do
        if (fvars c).all fun x => outer.contains x || ps.contains x then
          unless (← found.get).any (teq c ·.2) do found.modify (·.push (clear, c))
  | .cases c =>
    match typeIn Γ.D c.discr with
    | some .nat =>
      let E := (← read).E
      if let some (_, kz) := altFor c.alts.toList ``Nat.zero then
        try probe tv keep (Γ.eqn c.discr (.construct E.T.iid 0 [])) B t kz j ps outer found depth catch _ => pure ()
      if let some (qs, ks) := altFor c.alts.toList ``Nat.succ then
        let p ← match qs with | p :: _ => pure p | [] => freshVar "_field"
        try probe tv keep ((Γ.fields qs (List.cons p []) (List.cons .nat [])).eqn c.discr
          (.app (.construct E.T.iid 1 []) (.fvar p))) B t ks j ps outer found depth catch _ => pure ()
    | some (.mu bl i) =>
      let E := (← read).E
      for (n, Fs) in bl.getD i [] do
        let some (qs0, code) := altFor c.alts.toList n | continue
        let some (np, nfl) := E.T.P.ctor? n | continue
        let some (ind, ci) := E.ctorOf n | continue
        let vs ← (List.range np).mapM fun _ => freshVar "_par"
        let qs ← if qs0.isEmpty then (List.range nfl).mapM fun _ => freshVar "_field" else pure qs0
        let Ps := (Fs.take np).map (fldTy bl)
        let Γ' : Ctx := { Γ with V := parVars vs Ps ++ Γ.V }
        let Γ'' := (Γ'.fields qs0 qs ((Fs.drop np).map (fldTy bl))).eqn c.discr
          (mkApps (.construct ind ci []) (parTerms vs Ps ++ qs.map .fvar))
        try probe tv keep Γ'' B t code j ps outer found depth catch _ => pure ()
    | _ => return
  | _ => return
where
  repl (s q b : LBTerm) : LBTerm := match q with
    | .fvar p => replT s p b
    | _ => b

/-- The value of a `let`: what was done to the context and the term before it, and its certificate. -/
partial def letv (tv : TV) (keep : Array Keep) (Γ : Ctx) (t : LBTerm) (d : LetDecl .pure) :
    M ((CC → CC) × Ctx × LBTerm × LC) := do
  match d.value with
  | .lit (.nat n) =>
    -- an operation that Lean's compiler has computed, else the constant with this value
    let rec folded (Γ : Ctx) (t : LBTerm) (w : CC → CC) : Nat → M (Option ((CC → CC) × Ctx × LBTerm × LC))
      | 0 => return none
      | fuel + 1 => do
        for (_, u, u', m) in ← litCalls Γ keep t true do
          if (u matches .app ..) && m == n then return some (w, Γ, t, .litE u')
        match ← litGhost Γ keep t true with
        | some p => folded p.Γ p.t (w ∘ p.wrap) fuel
        | none => return none
    if let some r ← folded Γ t id 16 then return r
    if let some (_, kn) := (← read).lits.find? (·.1 == n) then return (id, Γ, t, .litE (.const kn))
    if n > Erasure.peanoMaxLiteral then giveUp s!"the literal {n} is not in the λ□ term"
    return (id, Γ, t, .lit)
  | .lit _ => giveUp "a literal that is not a number"
  | .erased => return (id, Γ, t, .erased)
  | .proj .. => return (id, Γ, t, .proj)
  | .fvar f args =>
    let some A := typeIn Γ.D f | giveUp "application of a variable that is not in scope"
    let some (As, _) := stripArr args.size A | giveUp "application of a variable that has no function type"
    let some as ← argsS Γ args.toList As | giveUp "application of a variable: types"
    let s := mkApps (.fvar f) (as.map ArgS.term)
    let rec go (Γ : Ctx) (t : LBTerm) (w : CC → CC) (fuel : Nat) : M ((CC → CC) × Ctx × LBTerm × LC) := do
      match ← locate Γ t s as false with
      | some (k, ec, ms) =>
        let some t' := kstep (← read).E Γ k t | giveUp "internal: steps of a match"
        return (w ∘ conv k, Γ, t', .app (as.map (argC ms)) ec)
      | none =>
        if fuel == 0 then giveUp "application of a variable: not in the λ□ term"
        match ← progress Γ keep t true with
        | some p => go p.Γ p.t (w ∘ p.wrap) (fuel - 1)
        | none => giveUp "application of a variable: not in the λ□ term"
    go Γ t id 40
  | .const g _ args _ =>
    let env ← read
    if g == ``Nat.zero then return (id, Γ, t, .zero)
    if g == `getObjTagNat then
      let List.cons (Arg.fvar y) [] := args.toList.drop 1 | giveUp "getObjTagNat: argument"
      let some (.mu bl j) := typeIn Γ.D y | giveUp "getObjTagNat: the type of the argument has no code"
      let ctors := bl.getD j []
      -- the `case` of the λ□ term (its variables may have names), or else a new one
      for (p, u) in ← onFocus caseNodes t do
        if let .case ip (.fvar y') brs := u then
          if let some (k, _) := runMatch Γ [] (.fvar y') (.fvar y) then
            if tagB env.E ip.1 ip.2 brs ctors then
              let k := atP (p ++ List.cons .scrut []) k
              let some t' := kstep env.E Γ k t | giveUp "internal: steps of a match for getObjTagNat"
              return (conv k, Γ, t', .tag brs)
      let n := ctors.length
      let some nfs := ctors.mapM (fun (n, _) => do return ((← env.E.ctorOf n).2, (← env.E.T.P.ctor? n).2)) | giveUp "getObjTagNat: tables"
      let brs := (List.range n).map fun i =>
        (List.replicate (((nfs.find? (·.1 == i)).map (·.2)).getD 0) BinderName.anon, LM.Init.numL env.E.T.iid i)
      return (id, Γ, t, .tag brs)
    if let some (np, nfl) := env.P.ctor? g then
      let bl? ← ctorBlock tv Γ g d args np
      let some (bl, j) := bl? | giveUp s!"constructor {g}: no code of its type"
      let some (_, Fs) := (bl.getD j []).find? (·.1 == g) | giveUp s!"constructor {g}: not in its type"
      let some as ← argsS Γ args.toList (Fs.map (fldTy bl)) | giveUp s!"constructor {g}: types of the arguments"
      let _ := nfl
      return (id, Γ, t, .ctor bl j (as.map (argC [])))
    let res ← try some <$> resRT tv d.type catch _ => pure none
    let arity := match env.decls[g]? with
      | some d => d.params.size
      | none => if g == ``Nat.succ then 1 else builtinArity g
    if args.size < arity then return ← papv tv keep Γ t d g args arity
    call tv keep Γ t g args res
  | _ => giveUp "a value of another phase"

/-- The block of the constructor `g`: from the type of the `let`, with the types of the arguments where that is unknown. -/
partial def ctorBlock (tv : TV) (Γ : Ctx) (g : Name) (d : LetDecl .pure) (args : Array (Arg .pure)) (np : Nat) :
    M (Option (Block × Nat)) := do
  let fits (A : RT) : Option (Block × Nat) := match A with
    | .mu bl j =>
      match (bl.getD j []).find? (·.1 == g) with
      | some (_, Fs) =>
        if Fs.length == args.size && ((Fs.map (fldTy bl)).zip args.toList).all fun (F, a) => match F, a with
          | .top, _ => true
          | .erased, .fvar y => typeIn Γ.D y == some .erased
          | .erased, _ => true
          | F, .fvar y => typeIn Γ.D y == some F
          | _, _ => false
        then some (bl, j) else none
      | none => none
    | _ => none
  let A ← try argRT tv d.type catch _ => pure .top
  if let some r := fits A then return some r
  -- the type of the constructor with type variables, matched with the arguments
  let some (.ctorInfo cv) := (← getEnv).find? g | return none
  let xs ← (List.range np).mapM fun _ => freshVar "_ty"
  let ty := mkAppN (.const cv.induct (cv.levelParams.map fun _ => Level.zero)) (xs.map Lean.Expr.fvar).toArray
  let tv' := xs.zipIdx.map fun (x, i) => (x, RT.var i)
  let G ← try argRT (tv' ++ tv) ty catch _ => return none
  let .mu bl j := G | return none
  let some (_, Fs) := (bl.getD j []).find? (·.1 == g) | return none
  let τ := ((Fs.map (fldTy bl)).zip args.toList).foldl (init := []) fun τ (F, a) => match a with
    | .fvar y => match typeIn Γ.D y with
      | some A => unify τ F A
      | none => τ
    | _ => τ
  return fits (G.subst (tauOf (tauList τ 12)))

/-- A call. -/
partial def call (tv : TV) (keep : Array Keep) (Γ0 : Ctx) (t0 : LBTerm) (g : Name) (args : Array (Arg .pure))
    (res : Option RT) : M ((CC → CC) × Ctx × LBTerm × LC) := do
  let env ← read
  let hasCode := match env.decls[g]? with
    | some d => match d.value with | .code _ => true | _ => false
    | none => false
  let finishCall (w : CC → CC) (Γ : Ctx) (t : LBTerm) (k : KC) (l : LC) : M ((CC → CC) × Ctx × LBTerm × LC) := do
    let some t' := kstep env.E Γ k t | giveUp s!"internal: steps of a match for {g}"
    return (w ∘ conv k, Γ, t', l)
  let rec go (Γ : Ctx) (t : LBTerm) (w : CC → CC) (fuel : Nat) (drop : Bool) : M ((CC → CC) × Ctx × LBTerm × LC) := do
    let C ← cents
    -- an entry that fits
    let refs := (C.loc.toList.zipIdx.map fun (e, i) => (Ref.loc i, e)) ++
      (C.done.toList.zipIdx.map fun (e, i) => (Ref.done i, e))
    -- the call stands in the term with these arguments: an entry that gives only a value comes after an entry for it
    let direct ← if !hasCode || fuel != 40 then pure false else do
      let bodies := (List.cons g (List.cons (baseName g) [])).filterMap fun n => env.fnBody[toString (repr (toKername n))]?
      let us ← onFocus stuckCalls t
      pure <| us.any fun (_, u) =>
        let (h, as) := spine u []
        bodies.any (teq h ·) && args.size ≤ as.length && args.size > 0 &&
          (as.zip args.toList).all fun (a, y) => match y with
            | .fvar y => (match a with | .box => true | _ => (runMatch Γ [] a (.fvar y)).isSome)
            | _ => true
    for (r, e) in refs do
      if e.g == g then
        if let some (k, l) ← useEntry Γ t r e args.toList res (fuel == 40 || !hasCode) then
          let value := match l with
            | .call _ _ _ (.vform _) _ | .call _ _ _ (.run ..) _ | .call _ _ _ (.step (.run ..) _) _ => true
            | _ => false
          if direct && value then
            if let some r ← newEntry tv Γ t g args then
              if let some e := (← cents).get? r then
                if let some (k, l) ← useEntry Γ t r e args.toList res false then return ← finishCall w Γ t k l
          -- the call is not in the term (a push of an array literal): the constructor of the arguments, which can be matched later
          if value && hasCode && !(match (spine e.t []).1 with | .construct .. => true | _ => false) then
            if let some r ← ownEntry g then
              if let some e := (← cents).get? r then
                if let some (k, l) ← useEntry Γ t r e args.toList res true then return ← finishCall w Γ t k l
          return ← finishCall w Γ t k l
    -- a lemma on numbers first
    if !hasCode then
      for (p, u) in ← onFocus stuckCalls t do
        for (u', k) in lemmaSteps env.E Γ u do
          let some t' := atPath p (fun _ => some u') t | continue
          for (r, e) in refs do
            if e.g == g then
              if let some (k', l) ← useEntry Γ t' r e args.toList res false then
                return ← finishCall w Γ t (seqK (atP p k) k') l
      -- also a successor inside a value, and a named call
      if let some r ← insideLemma Γ t g args refs then return ← finishCall w Γ t r.1 r.2
    -- a new entry
    if hasCode then
      if let some r ← newEntry tv Γ t g args then
        let C ← cents
        let some e := C.get? r | giveUp "internal: new entry"
        let own := match (spine e.t []).1 with | .construct .. => true | _ => false
        if let some (k, l) ← useEntry Γ t r e args.toList res own then return ← finishCall w Γ t k l
        modify fun σ => { σ with fails := σ.fails.push s!"{g}: the new entry does not fit its call" }
    if fuel == 0 then giveUp s!"call of {g}: not found"
    match ← progress Γ keep t true drop with
    | some p => go p.Γ p.t (w ∘ p.wrap) (fuel - 1) drop
    | none => giveUp s!"the compiled code calls `{g}`, and the Lean definition has no call that fits (`{g}` may come from `@[csimp]` or from the \
      `@[implemented_by]` of a function without a theorem)"
  -- first by unfolding what is in the way, then by a name for the pending computations that LCNF skips
  let σ ← get
  try go Γ0 t0 id 40 false
  catch _ =>
    modify fun σ' => { σ' with blk := σ.blk }
    go Γ0 t0 id 40 true

/-- `n + 1` in LCNF, a constructor in the λ□ term: any subterm `S a` at a strict position. -/
partial def insideLemma (Γ : Ctx) (t : LBTerm) (g : Name) (args : Array (Arg .pure)) (refs : List (Ref × Ent)) :
    M (Option (KC × LC)) := do
  let env ← read
  if g != ``Nat.add && g != ``Nat.succ then return none
  let rec subs (p : List Dir) (t : LBTerm) (acc : List (List Dir × LBTerm)) : List (List Dir × LBTerm) :=
    match t with
    | .app u v =>
      let acc := subs (p ++ List.cons .appL []) u (subs (p ++ List.cons .appR []) v acc)
      match u with
      | .construct i 1 [] => if iidEq i env.E.T.iid then (p, t) :: acc else acc
      | _ => acc
    | .letIn _ a _ => subs (p ++ List.cons .letB []) a acc
    | .case _ d _ => subs (p ++ List.cons .scrut []) d acc
    | .proj _ d => subs (p ++ List.cons .proj []) d acc
    | _ => acc
  for (p, u) in ← onFocus (fun t => subs [] t []) t do
    for (r, e) in refs do
      if e.g == g then
        let τ : List RT := []
        let some as ← argsS Γ args.toList e.As | continue
        let s := fsub (e.ps.zip (as.map ArgS.term)) e.t
        if let some (k, ms) := runMatch Γ (holes as) u s then
          return some (atP p k, .call r τ (as.map (argC ms)) (.strict p) [])
        for (u', k) in lemmaSteps env.E Γ u do
          if let some (k', ms) := runMatch Γ (holes as) u' s then
            return some (atP p (seqK k k'), .call r τ (as.map (argC ms)) (.strict p) [])
  return none

/-- A partial application: a function value `s` of the λ□ term. -/
partial def papv (tv : TV) (keep : Array Keep) (Γ : Ctx) (t : LBTerm) (d : LetDecl .pure) (g : Name)
    (args : Array (Arg .pure)) (arity : Nat) : M ((CC → CC) × Ctx × LBTerm × LC) := do
  let env ← read
  let n := args.size
  let vals := Γ.K.foldl (init := funVals t (if isFn t then #[t] else #[])) fun a (_, s) => funVals s a
  -- an entry that is there already (a builtin has one)
  let C ← cents
  for (e, i) in C.done.toList.zipIdx do
    if e.g != g || e.ps.length != arity || !e.pre.isEmpty then continue
    let τ := tauFor Γ e args.toList none
    let some as ← argsS Γ args.toList ((e.As.take n).map (·.subst (tauOf τ))) | continue
    for v in vals do
      let qs ← (List.range (arity - n)).mapM fun _ => freshVar "_arg"
      let Γ' := Γ.pars qs ((e.As.drop n).map (·.subst (tauOf τ)))
      let goal := fsub (e.ps.zip (as.map ArgS.term ++ qs.map .fvar)) e.t
      let u := mkApps v (qs.map .fvar)
      let r ← match runMatch Γ' (holes as) u goal with
        | some (k, ms) => pure (some (k, ms))
        | none =>
          try
            let (u', k) ← noFocus (norm Γ' keep u)
            pure ((runMatch Γ' (holes as) u' goal).map fun (k', ms) => (seqK k k', ms))
          catch _ => pure none
      if let some (k, ms) := r then return (id, Γ, t, .pap (.done i) τ (as.map (argC ms)) (.vform v) qs k)
  -- a call of a function that returns a function, or a function value, on new variables: a call of `g` with all arguments
  if let some gd := env.decls[g]? then
    let parts := vals.toList.map (fun v => (v, EC.vform v)) ++ (← onFocus stuckCalls t).map fun (p, u) => (u, EC.strict p)
    let (As, _, _) ← sigRT [] gd.params gd.type
    -- type variables from the types of the arguments
    let τ := (As.zip args.toList).foldl (init := []) fun τ (A, a) => match a with
      | .fvar y => match typeIn Γ.D y with
        | some A' => unify τ A A'
        | none => τ
      | _ => τ
    let As := As.map (·.subst (tauOf (tauList τ 12)))
    let mono := (As.drop n).all fun | .var _ | .self _ => false | _ => true
    if mono then
      for (u, ec) in parts do
        if (spine u []).2.isEmpty && !(match u with | .fix .. | .lambda .. => true | _ => false) then continue
        let qs ← (List.range (arity - n)).mapM fun _ => freshVar "_arg"
        let Γ' := Γ.pars qs (As.drop n)
        let u' := mkApps u (qs.map .fvar)
        let args' := args.toList ++ qs.map (Arg.fvar ·)
        let σ ← get
        try
          let C ← cents
          let refs := (C.loc.toList.zipIdx.map fun (e, i) => (Ref.loc i, e)) ++
            (C.done.toList.zipIdx.map fun (e, i) => (Ref.done i, e))
          let whole (r : Ref) (e : Ent) : M (Option (KC × LC)) := do
            match ← noFocus (useEntry Γ' u' r e args' none false) with
            | some (k, .call r τ as (.strict []) []) => return some (k, .pap r τ (as.take n) ec qs k)
            | _ => return none
          for (r, e) in refs do
            if e.g == g then
              if let some (_, l) ← whole r e then return (id, Γ, t, l)
          if let some r ← noFocus (newEntry tv Γ' u' g args'.toArray) then
            if let some e := (← cents).get? r then
              if let some (_, l) ← whole r e then return (id, Γ, t, l)
        catch _ => modify fun σ' => { σ' with blk := σ.blk }
  let some gd := env.decls[g]? | giveUp s!"partial application of the builtin {g}"
  let (As, B, _) ← sigRT [] gd.params gd.type
  let ps := declParams gd
  let ys := args.toList.map fun | .fvar y => some y | _ => none
  for v in vals do
    let qs ← (List.range (arity - n)).mapM fun _ => freshVar "_arg"
    -- `v qs` reduced by β only, with the arguments replaced by their variables
    let mut v' := v
    let vsz := (ys.filterMap id).filterMap fun y => (Γ.K.find? fun (z, s) => z == y && isV s).map fun (_, s) => (y, s)
    for (y, s) in (vsz.toArray.qsort fun a b => tsize a.2 > tsize b.2) do v' := replT s y v'
    let b0 := mkApps v' (qs.map .fvar)
    let mut b := b0
    let mut k : KC := .refl
    for i in List.range (arity - n) do
      let rest := arity - n - 1 - i
      let (h, as) := spine b []
      match h, as with
      | .lambda _ c, a :: more => b := mkApps (csubst a 0 c) more; k := seqK k (atP (List.replicate rest .appL) .beta)
      | _, _ => break
    let θ := (ys.zipIdx.filterMap fun (y, i) => y.map fun y => (y, LBTerm.fvar (ps.getD i default))) ++
      (qs.zipIdx.map fun (q, i) => (q, LBTerm.fvar (ps.getD (n + i) default)))
    -- the function value on the parameters as it is, then after β
    for (b', k') in List.cons (b0, KC.refl) (List.cons (b, k) []) do
      let et := fsub θ b'
      unless (fvars et).all ps.contains do continue
      let e : Ent := { g, ps, As, B, t := et }
      if (← get).bad.any fun (g', t') => g' == g && teq t' et then continue
      let r? ← try some <$> proveDecl e catch _ => pure none
      let some r := r? | modify fun σ => { σ with bad := σ.bad.push (g, et) }; continue
      let τ := tauFor Γ e args.toList none
      let some as ← argsS Γ args.toList ((As.take n).map (·.subst (tauOf τ))) | continue
      return (id, Γ, t, .pap r τ (as.map (argC [])) (.vform v') qs k')
  let _ := (tv, keep, d)
  giveUp s!"partial application of {g}: no function value of the λ□ term fits"

/-- The entry of a declaration that is a constructor of its arguments (`Array.push`), with its own term. -/
partial def ownEntry (g : Name) : M (Option Ref) := do
  let env ← read
  let some d := env.decls[g]? | return none
  let .code c := d.value | return none
  let (As, B, _) ← sigRT [] d.params d.type
  let ps := declParams d
  let some u := lineTerm env.E (ps.zip As) c | return none
  unless (match (spine u []).1 with | .construct .. => true | _ => false) do return none
  let e : Ent := { g, ps, As, B, t := u }
  if let some i := (← get).done.findIdx? (sameEnt e) then return some (.done i)
  tryEntry e [] proveDecl

/-- Try to make an entry for `g` from a call in `t`. -/
partial def newEntry (tv : TV) (Γ : Ctx) (t : LBTerm) (g : Name) (args : Array (Arg .pure)) : M (Option Ref) := do
  let env ← read
  let _ := tv
  let some d := env.decls[g]? | return none
  let (As, B, _) ← sigRT [] d.params d.type
  let ps := declParams d
  let ys := args.toList.map fun | .fvar y => some y | _ => none
  let recG ← isRecursive g
  let calls := (← onFocus stuckCalls t) ++ Γ.K.filterMap fun (_, s) => if isV s then none else some ([], s)
  -- a name for a call with too few arguments, applied to the rest: `z := loop l; z s`
  let rs := match (← get).blk with | some b => b.rs | none => []
  let calls : List (List Dir × LBTerm) := calls.map fun (p, u) => match spine u [] with
    | (.fvar z, a :: as) => match Γ.K.find? (fun (y, _) => y == z) with
      | some (_, s) => match (spine s []).1 with
        | .fix .. | .lambda .. => if isV s then (p, u) else (p, mkApps s (a :: as))
        | .fvar r => if rs.contains r then (p, mkApps s (a :: as)) else (p, u)
        | _ => (p, u)
      | none => (p, u)
    | _ => (p, u)
  -- how many arguments belong to the call: a function that returns a function may take more in LCNF than in λ□
  let counts (lo full : Nat) : List Nat :=
    if full ≤ lo then List.cons lo [] else
    match B with
    | .arr .. => List.cons lo (List.cons full [])
    | _ => List.cons full (List.cons lo [])
  let names := (List.cons (toString (repr (toKername g))) (List.cons (toString (repr (toKername (baseName g)))) []))
  let score (u : LBTerm) : Nat :=
    let h := (spine u []).1
    if teq h (.const (env.kn g)) then 0 else
    if names.any fun n => match env.fnBody[n]? with | some b => teq b h || (instOf b h).isSome | none => false then 0 else 1
  let calls := calls.map fun (_, u) => (score u, u)
  -- a constructor of the arguments (`Array.mkEmpty`), and no call by name in the term: its own term first, once
  if !ps.isEmpty && !calls.any (·.1 == 0) then
    if let .code c := d.value then
      if let some u := lineTerm env.E (ps.zip As) c then
        let e : Ent := { g, ps, As, B, t := u }
        if (match (spine u []).1 with | .construct .. => true | _ => false) && !(← get).done.any (sameEnt e) then
          if let some r ← tryEntry e [] proveDecl then return some r
  let calls := (calls.filter (·.1 == 0) ++ calls.filter (·.1 == 1)).map (·.2)
  -- a declaration without parameters: the constant of the same name first
  if ps.isEmpty then
    let u : LBTerm := .const (env.kn g)
    if (lookupConst env.E.T.lenv (env.kn g)).isSome && !((← get).bad.any fun (g', t') => g' == g && teq t' u) then
      match ← attempt (proveDecl { g, ps, As, B, t := u }) with
      | some r => return some r
      | none => modify fun σ => { σ with bad := σ.bad.push (g, u) }
  let cands := preCands Γ ys ps
  for u in calls do
    let (h, as) := spine u []
    -- the number of arguments that belong to the call
    let blk := (← get).blk
    match h with
    | .fix defs i =>
      if as.length < headArity h then continue
      unless isClosed h do continue
      for m in counts (max (headArity h) 1) as.length do
        let some tm ← generalise Γ (as.take m) ys ps | continue
        let e : Ent := { g, ps, As, B, t := mkApps h tm }
        if let some r ← tryEntry e cands fun e => if recG then proveBlock e defs i tm else proveDecl e then return some r
    | .lambda .. =>
      if recG then continue
      if as.length < headArity h then continue
      -- a function of the program after β with its first arguments: these are arguments of the entry too
      let inst := names.findSome? fun n => (env.fnBody[n]?).bind fun b => if teq b h then none else (instOf b h).map (b, ·)
      for (m, deep) in (counts (headArity h) as.length).flatMap fun m => List.cons (m, false) (List.cons (m, true) []) do
        let et? ← match inst with
          | some (b, pre) => do
            let some tm ← generalise Γ (pre ++ as.take m) ys ps deep | pure none
            pure (some (mkApps (betaInst b (tm.take pre.length)) (tm.drop pre.length)))
          | none => do
            let some tm ← generalise Γ (as.take m) ys ps deep | pure none
            if isClosed h then pure (some (mkApps h tm)) else
            let some hm ← generalise Γ (List.cons h []) (ys.map fun _ => none) ps | pure none
            pure (hm.head?.map (mkApps · tm))
        let some et := et? | continue
        let e : Ent := { g, ps, As, B, t := et }
        if let some r ← tryEntry e cands proveDecl then return some r
    | .const kn =>
      let some k := (← read).fnBody[toString (repr kn)]? | continue
      if recG || headArity k != 0 || as.length < ps.length then continue
      let some tm ← generalise Γ (as.take ps.length) ys ps | continue
      let e : Ent := { g, ps, As, B, t := mkApps h tm }
      if let some r ← tryEntry e cands proveDecl then return some r
    | .fvar r =>
      let some b := blk | continue
      let some j := b.rs.idxOf? r | continue
      -- a member of the block is recursive with the first one
      let g0 := (b.es[0]?.map (·.e.g)).getD g
      unless g == g0 || ((env.reach.getD g []).contains g0 && (env.reach.getD g0 []).contains g) do continue
      let some dj := b.defs[j]? | continue
      let ar := max (lamCount dj.body) 1
      if as.length < ar then continue
      let some tm ← generalise Γ (as.take ar) ys ps | continue
      if tm.any fun a => (fvars a).any b.rs.contains then continue
      if b.es.size > 12 then continue
      let e : Ent := { g, ps, As, B, t := mkApps (.fix b.defs j) tm }
      let idx := b.es.size
      modify fun σ => { σ with blk := some { b with es := b.es.push ⟨e, j, tm⟩ } }
      return some (.loc idx)
    | _ => continue
  -- a parameterless declaration: any term
  if ps.isEmpty then
    for u in calls ++ List.cons t [] do
      unless isClosed u do continue
      let e : Ent := { g, ps, As, B, t := u }
      if (← get).bad.any fun (g', t') => g' == g && teq t' e.t then continue
      match ← try some <$> proveDecl e catch _ => pure none with
      | some r => return some r
      | none => modify fun σ => { σ with bad := σ.bad.push (g, e.t) }
  -- a declaration of constructors and projections only: its own term
  else if let .code c := d.value then
    if let some u := lineTerm env.E (ps.zip As) c then
      if let some r ← tryEntry { g, ps, As, B, t := u } [] proveDecl then return some r
  return none

/-- Prove the entry `e`; if that fails, with one of the preconditions `cands`, then with all of them. -/
partial def tryEntry (e : Ent) (cands : List (LBTerm × LBTerm)) (prove : Ent → M Ref) : M (Option Ref) := do
  unless (← get).bad.any fun (g', t') => g' == e.g && teq t' e.t do
    match ← attempt (prove e) with
    | some r => return some r
    | none => modify fun σ => { σ with bad := σ.bad.push (e.g, e.t) }
  let cands := cands.take 4
  let sets := cands.map (List.cons · []) ++ (if cands.length > 1 then List.cons cands [] else [])
  for pre in sets do
    let e := { e with pre }
    if (← get).badPre.any (sameEnt e) then continue
    match ← attempt (prove e) with
    | some r => return some r
    | none => modify fun σ => { σ with badPre := σ.badPre.push e }
  return none

/-- Prove an entry of a declaration that is not recursive. -/
partial def proveDecl (e : Ent) : M Ref := do
  let env ← read
  if let some i := (← get).done.findIdx? (sameEnt e) then return .done i
  let some d := env.decls[e.g]? | giveUp s!"{e.g}: no declaration"
  let .code body := d.value | giveUp s!"{e.g}: no code"
  if (← get).busy.length > env.maxDepth then giveUp "too many entries in progress"
  let σ ← get
  set { σ with blk := none, busy := e.g :: σ.busy }
  let (_, _, tv) ← sigRT [] d.params d.type
  let zs ← e.pre.mapM fun _ => freshVar "_pre"
  let c ← try noFocus (do rel tv (← keepFor body) ((Ctx.pars {} e.ps e.As).pre zs e.pre) e.B e.t body 0)
    catch ex => modify fun σ' => { σ' with blk := σ.blk, busy := σ.busy }; throw ex
  modify fun σ' => { σ' with blk := σ.blk, busy := σ.busy, done := σ'.done.push e, ents := σ'.ents.push (.decl e zs c) }
  return .done ((← get).done.size - 1)

/-- Prove a block of recursive declarations, from the entry of its first call. -/
partial def proveBlock (e : Ent) (defs : List (@FixDef LBTerm)) (i : Nat) (tm : List LBTerm) : M Ref := do
  let env ← read
  if let some i := (← get).done.findIdx? (sameEnt e) then return .done i
  let σ ← get
  if σ.busy.length > env.maxDepth then giveUp "too many entries in progress"
  let rs ← defs.mapM fun _ => freshVar "_rec"
  set { σ with blk := some ⟨defs, rs, #[⟨e, i, tm⟩]⟩, busy := e.g :: σ.busy }
  let restore : M Unit := modify fun σ' => { σ' with blk := σ.blk, busy := σ.busy }
  let mut cs : Array (List FVarId × CC) := #[]
  try
    for n in List.range 16 do
      let some b := (← get).blk | giveUp "internal: block"
      let some q := b.es[n]? | break
      let some d := env.decls[q.e.g]? | giveUp s!"{q.e.g}: no declaration"
      let .code body := d.value | giveUp s!"{q.e.g}: no code"
      let some fd := defs[q.i]? | giveUp "internal: member"
      let (_, _, tv) ← sigRT [] d.params d.type
      let t0 := mkApps (substl (rs.reverse.map .fvar) fd.body) q.tm
      let zs ← q.e.pre.mapM fun _ => freshVar "_pre"
      let Γ0 : Ctx := { Ctx.pars {} q.e.ps q.e.As with V := rs.map (·, .top) }
      cs := cs.push (zs, ← noFocus (do rel tv (← keepFor body) (Γ0.pre zs q.e.pre) q.e.B t0 body 0))
  catch ex => restore; throw ex
  let some b := (← get).blk | giveUp "internal: block"
  restore
  let n := (← get).done.size
  modify fun σ' => { σ' with
    done := σ'.done ++ b.es.map (·.e)
    ents := σ'.ents.push (.block defs rs (b.es.toList.zip cs.toList)) }
  return .done n
end

/-! ## Programs -/

def reachTable (ds : List (Decl .pure)) : Std.HashMap Name (List Name) := Id.run do
  let mut direct : Std.HashMap Name (List Name) := {}
  for d in ds do
    if let .code c := d.value then direct := direct.insert d.name (callsOf c).eraseDups
  let mut r : Std.HashMap Name (List Name) := {}
  for d in ds do
    let mut seen : List Name := []
    let mut todo := direct.getD d.name []
    for _ in List.range 10000 do
      match todo with
      | [] => break
      | g :: rest =>
        todo := rest
        unless seen.contains g do
          seen := g :: seen
          todo := direct.getD g [] ++ todo
    r := r.insert d.name seen
  return r

/-- Search for a certificate of the program `f`. The messages are the failures on the way, the last one first. -/
def find (lenvE : GlobalDeclarations) (tb : LBTerm) (P : Prog) (ds : List (Decl .pure)) (f : Name)
    (ci : Option (Name → Option Nat)) (trace : Bool := false) (strict : Bool := false) (copy : Name → Option Name := fun _ => none) :
    CoreM (Except String PCert × Array String) := do
  let E := cenvOf (tableLems strict) (tableEnts strict) ci lenvE P
  let T := E.T
  let fnBody := lenvE.foldl (init := ({} : Std.HashMap String LBTerm)) fun m (kn, _) =>
    match bodyVia lenvE 8 kn with
    | some b => m.insert (toString (repr kn)) b
    | none => m
  -- a copy stands under the name of its original too
  let kn (g : Name) : Kername := match copy g with
    | some g' => if (lookupConst lenvE (toKername g')).isSome then toKername g' else toKername g
    | none => toKername g
  let fnBody := (ds.flatMap fun d => List.cons d.name (List.cons (baseName d.name) [])).foldl (init := fnBody) fun m g =>
    match m[toString (repr (kn g))]? with
    | some b => m.insert (knStr g) b
    | none => m
  let limit := (← IO.getNumHeartbeats) + 200000000
  let lits := litConsts E.T.iid lenvE
  let env : SEnv := { E, P := T.P, decls := ds.foldl (fun m d => m.insert d.name d) {}, reach := reachTable ds, fnBody, trace, kn, lits, limit }
  let some d := env.decls[f]? | return (.error "no declaration", #[])
  let .code body := d.value | return (.error "no code", #[])
  let run : M PCert := do
    let c ← rel [] (← keepFor body) {} .nat tb body 0
    return ⟨(← get).ents.toList, c⟩
  let go (steps part : Nat) : CoreM (Except String PCert × Array String) := do
    let ref ← IO.mkRef ({ done := E.C0, steps } : SState)
    try
      let r ← (run { env with part }) ref
      return (.ok r, (← ref.get).fails)
    catch ex => return (.error (← ex.toMessageData.toString), (← ref.get).fails)
  -- few steps first: with many of them a search follows its bad candidates for longer
  match ← go 200000 2000 with
  | (.ok r, fails) => return (.ok r, fails)
  | (.error e, fails) => if fails.contains "no steps left" then go 4000000 50000 else return (.error e, fails)

end LcnfGen.Search
