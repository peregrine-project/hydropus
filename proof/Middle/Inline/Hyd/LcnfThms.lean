import Middle.Inline.Hyd.HasValue
import Middle.Inline.Hyd.Repl

/-!
# The proofs in the source of the compiler front as theorems

`SrcEval` evaluates every argument of a recursive function (`deltaRec`), a proof too. A cast along an equation (`Eq.rec`) has no value there, nor a match on a proof whose constructor has
fields, so a program that passes a proof with one of them has none. The loop of `for i in [a:b]` passes `(i + step - a) % step = 0` to its next step, with casts, and that of
`for x in xs` a proof with a match on `∃ bs, bs ++ as' = as`. A theorem is a value.

`proofsOutSource` makes each largest proof with such a part a theorem of its own (`Repl.asTheorem`), in the functions that a run can reach. A proof that builds a constructor with fields
stays, with its parts as theorems, for a match on it has a value. `Compiled.hypotheses` asks for this source only where the test finds no value for the old one. Nothing here is trusted:

* Lean's kernel checks each theorem (`addChecked`), and compares each new body with the old one (`RCBDriver.checkVal`). Where it does not accept, the old body stays. That the old body of a
  recursive function is right is the check `recClaim` of the command.
* The theorem is in the source with its proof, so the typed environment checks it again. It is never an axiom of the program (`Statement.isCarried`).

The λpure program and its text do not depend on the source (`LcnfProgram.withSource`), and every theorem holds for each source.
-/

open Lean Meta Erasure EraseProof
open Middle.FrontProg.Closed (FrontSrc)

namespace Middle.Inline.Hyd

/-- The application `e` itself has no value in a proof: a cast along an equation, or a match on a proof whose constructor has fields. -/
def stuckAt? (σ : EvalEnv) (e : Lean.Expr) : Option Unit := if castAt σ e || (HasValue.proofMatchAt? σ e).isSome then some () else none

/-- The proof `e` builds a constructor with fields, also under λs and `let`s. A match on it has a value, and a match on a theorem in its place has none. -/
partial def buildsFields (σ : EvalEnv) (e : Lean.Expr) : Bool := match e with
  | .lam _ _ b _ | .mdata _ b | .letE _ _ _ b _ => buildsFields σ b
  | e => match e.getAppFn with
    | .const c _ => match findDecl σ.decls c with
      | some (.ctorInfo cv) => cv.numFields != 0
      | _ => false
    | f => e.isApp && buildsFields σ f

/-- What `proofsOutOf` keeps: the terms without a stuck part, for all functions of a program, and the results for the terms of one function. -/
structure Memo where
  seen : Seen := {}
  done : Std.HashMap Lean.Expr Lean.Expr := {}

/-- `e` with its largest proofs that have a stuck part as theorems. A proof that mentions one of the functions `block` stays: the theorem would come before the function. -/
partial def proofsOutOf (σ : EvalEnv) (block : List Name) (e : Lean.Expr) : StateRefT Memo MetaM Lean.Expr := do
  if let some r := (← get).done[e]? then return r
  let (stuck, seen) := (findPart? (stuckAt? σ) e).run (← get).seen
  modify ({ · with seen })
  if stuck.isNone then return e
  let r ← if !buildsFields σ e && (← (isProof e <|> pure false : MetaM Bool)) then
      let D ← inferType e
      let used := (← instantiateMVars e).getUsedConstants ++ (← instantiateMVars D).getUsedConstants
      if used.any block.contains then pure e else (Repl.asTheorem e D : MetaM Lean.Expr)
    else match e with
      | .lam .. => lambdaTelescope e fun xs b => do mkLambdaFVars xs (← proofsOutOf σ block b)
      | .letE n t v b nd =>
        let v ← proofsOutOf σ block v
        withLetDecl n t v (nondep := nd) fun x => do
          mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[x] (← proofsOutOf σ block (b.instantiate1 x))
      | .mdata d b => return .mdata d (← proofsOutOf σ block b)
      | .proj S i b => return .proj S i (← proofsOutOf σ block b)
      | .app .. => return mkAppN (← proofsOutOf σ block e.getAppFn) (← e.getAppArgs.mapM (proofsOutOf σ block))
      | _ => pure e
  modify fun m => { m with done := m.done.insert e r }
  return r

/-- The theorems of `Repl.asTheorem` that `e` reaches and that `known` does not have, each one after those that it mentions. -/
partial def carriedIn (env : Environment) (known : Name → Bool) (acc : Array Name) (e : Lean.Expr) : Array Name :=
  e.getUsedConstants.foldl (init := acc) fun acc t =>
    if !Statement.isCarried t || known t || acc.contains t then acc else match env.find? t with
      | some (.thmInfo d) => (carriedIn env known (carriedIn env known acc d.type) d.value).push t
      | _ => acc

/-- **The source with the proofs that have a part without a value as theorems**, and these theorems. `names` has the newest declaration first, so the theorems of a function stand
after it, and each one before those that it mentions. -/
def proofsOutSource (s : FrontSrc) : MetaM (FrontSrc × List Name) := do
  let σ := NestFront.envOf s
  let reached := reachedFrom σ s.e {}
  let mut vals : NameMap Lean.Expr := {}
  let mut names : Array Name := #[]
  let mut moved : NameSet := {}
  let mut seen : Seen := {}
  for n in s.names do
    let mut thms : Array Name := #[]
    if reached.contains n then
      -- the run reads the compiled body, if there is one
      let slot := Compiler.mkUnsafeRecName n
      let m := if (s.view.find? slot) matches some (.defnInfo _) then slot else n
      if let some (.defnInfo d) := s.view.find? m then
        let block := d.all.flatMap fun f => [f, (Compiler.isUnsafeRecName? f).getD f]
        let (v, memo) ← tryCatchRuntimeEx ((proofsOutOf σ block d.value).run { seen }) fun _ => pure (d.value, { seen })
        seen := memo.seen
        if v != d.value && (← tryCatchRuntimeEx (RCBDriver.checkVal s.view m v) fun _ => pure false) then
          vals := vals.insert m v
          thms := (carriedIn (← getEnv) (fun t => (s.view.find? t).isSome) #[] v).reverse
    moved := thms.foldl (·.insert ·) moved
    -- a theorem of two functions stands after the older one
    names := (names.filter fun m => !thms.contains m).push n ++ thms
  if vals.isEmpty then return (s, List.nil)
  let env ← getEnv
  let (new, thms) := (vals, moved)
  let find (n : Name) : Option ConstantInfo := match s.view.find? n, new.find? n with
    | some (.defnInfo d), some value => some (.defnInfo { d with value })
    | none, _ => if thms.contains n then env.find? n else none
    | ci, _ => ci
  return ({ s with view := { s.view with find? := find }, names := names.toList }, moved.toList)

end Middle.Inline.Hyd
