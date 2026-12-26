import LeanToLambdaBox.Erasure.Collect
import LeanToLambdaBox.Nested.Elim

/-!
# Nested inductive elimination: the front-end entry

`ofExpr` translates a `Lean.Expr` of the exported environment into the export syntax (binder
names, binder information and metadata dropped; free variables and metavariables rejected), the
counterpart of the export format Metalean reads (`ML Export/Basic.lean`). `gather` collects, with
`EnvView.find?`, the block, its recursors (`T.rec` and the auxiliary recursors `main.rec_i`) and
the inductive types its constructor types mention, transitively (the containers), with their
constructors. `nestElim` runs `elimBlock` on them. Trusted glue, as `EnvView.ofEnvironment` is.
-/

namespace LeanToLambdaBox.Nested

open Lean (Name ConstantInfo)

def ofLevel : Lean.Level → Except String XLevel
  | .zero => pure .zero
  | .succ l => .succ <$> ofLevel l
  | .max a b => return .max (← ofLevel a) (← ofLevel b)
  | .imax a b => return .imax (← ofLevel a) (← ofLevel b)
  | .param n => pure (.param n)
  | .mvar _ => throw "level metavariable"

def ofExpr : Lean.Expr → Except String X
  | .bvar i => pure (.bvar i)
  | .sort l => .sort <$> ofLevel l
  | .const n us => .const n <$> us.mapM ofLevel
  | .app f a => return .app (← ofExpr f) (← ofExpr a)
  | .lam _ t b _ => return .lam (← ofExpr t) (← ofExpr b)
  | .forallE _ t b _ => return .forallE (← ofExpr t) (← ofExpr b)
  | .letE _ t v b _ => return .letE (← ofExpr t) (← ofExpr v) (← ofExpr b)
  | .lit (.natVal n) => pure (.natLit n)
  | .lit (.strVal s) => pure (.stringLit s)
  | .mdata _ e => ofExpr e
  | .proj s i e => .proj s i <$> ofExpr e
  | .fvar _ => throw "free variable"
  | .mvar _ => throw "metavariable"

def ofInd (v : Lean.InductiveVal) : Except String XInd := do
  pure { name := v.name, levelParams := v.levelParams, type := ← ofExpr v.type,
         numParams := v.numParams, numIndices := v.numIndices, all := v.all, ctors := v.ctors,
         numNested := v.numNested }

def ofCtor (v : Lean.ConstructorVal) : Except String XCtor := do
  pure { name := v.name, levelParams := v.levelParams, type := ← ofExpr v.type, induct := v.induct,
         cidx := v.cidx, numParams := v.numParams, numFields := v.numFields }

def ofRec (v : Lean.RecursorVal) : Except String XRec := do
  pure { name := v.name, levelParams := v.levelParams, type := ← ofExpr v.type, all := v.all,
         numParams := v.numParams, numIndices := v.numIndices, numMotives := v.numMotives,
         numMinors := v.numMinors, k := v.k,
         rules := ← v.rules.mapM fun r => do
           pure { ctor := r.ctor, nfields := r.nfields, rhs := ← ofExpr r.rhs } }

/-- Constant names of an expression. -/
def constNames : X → List Name
  | .const n _ => [n]
  | .app f a => constNames f ++ constNames a
  | .lam t b => constNames t ++ constNames b
  | .forallE t b => constNames t ++ constNames b
  | .letE t v b => constNames t ++ constNames v ++ constNames b
  | .proj _ _ e => constNames e
  | _ => []

/-- Add the mutual block of the inductive `n` (types and constructors) to `env`, and return the
names its constructor types mention. -/
def addBlock (view : Erasure.EnvView) (env : XEnv) (n : Name) : Except String (XEnv × List Name) := do
  let some (.inductInfo v) := view.find? n | pure (env, [])
  if env.inds.any (·.name == n) then return (env, [])
  let mut env := env
  let mut next : List Name := []
  for m in v.all do
    let some (.inductInfo w) := view.find? m | throw s!"not an inductive: {m}"
    env := { env with inds := env.inds ++ [← ofInd w] }
    for c in w.ctors do
      let some (.ctorInfo cv) := view.find? c | throw s!"not a constructor: {c}"
      let xc ← ofCtor cv
      env := { env with ctors := env.ctors ++ [xc] }
      next := next ++ constNames xc.type
  pure (env, next)

/-- The closure of `addBlock` from the block of `main`, bounded by `fuel` blocks. -/
def gatherInds (view : Erasure.EnvView) : Nat → XEnv → List Name → Except String XEnv
  | _, env, [] => pure env
  | 0, _, _ => throw "gather: fuel"
  | fuel + 1, env, n :: ns => do
    let (env, next) ← addBlock view env n
    gatherInds view fuel env (ns ++ next.filter fun m => !env.inds.any (·.name == m))

/-- The auxiliary recursors `main.rec_i, main.rec_{i+1}, …` that the view has, appended to `recs`,
up to `fuel` of them. -/
def auxRecs (view : Erasure.EnvView) (main : Name) (recs : List XRec) (i : Nat) :
    Nat → Except String (List XRec)
  | 0 => pure recs
  | fuel + 1 =>
    match view.find? (Erasure.nameAppendIndex (Name.str main "rec") i) with
    | some (.recInfo r) => do auxRecs view main (recs ++ [← ofRec r]) (i + 1) fuel
    | _ => pure recs

/-- Gather what `elimBlock` reads for the block of `main`. -/
def gather (view : Erasure.EnvView) (main : Name) : Except String XEnv := do
  let env ← gatherInds view 10000 { inds := [], ctors := [], recs := [] } [main]
  let some mv := env.findInd main | throw s!"not an inductive: {main}"
  let mut recs : List XRec := []
  for t in mv.all do
    let some (.recInfo r) := view.find? (Name.str t "rec") | throw s!"no recursor for {t}"
    recs := recs ++ [← ofRec r]
  -- the auxiliary recursors `main.rec_1, main.rec_2, …`
  recs ← auxRecs view main recs 1 9999
  -- names that `mk_unique_name` must avoid: the `_nested.J_i` declared in the environment
  let candidates := (env.inds.map (·.name)).flatMap fun J =>
    (List.range 64).map fun i => Erasure.nameAppendIndex (nestedPrefix ++ J) (i + 1)
  let taken := candidates.filter fun n => (view.find? n).isSome
  pure { env with recs, taken }

/-- The pass σ on the nested block of `main`: the translated (mutual, non-nested) block with its
recursors, and the nest map. -/
def nestElim (view : Erasure.EnvView) (main : Name) : Except Erasure.EraseError NestOut :=
  match gather view main >>= fun env => elimBlock env main with
  | .ok r => .ok r
  | .error msg => .error (.failed s!"nestElim: {msg}")

end LeanToLambdaBox.Nested
