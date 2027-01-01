import Middle.FrontProg.EqDef

/-!
# Recursive functions without all their arguments

The source semantics continues a call of a recursive function through its compiled body only at all the arguments of the body
(`SrcEval.deltaRec`). Lean's instance `⟨List.append⟩` of `++` uses `List.append` with none. `etaRec` writes `fun as bs => List.append as bs` there. The
new value is equal to the old one by definition, and `saturate` (`Source.lean`) asks the kernel.
-/

open Lean Erasure

namespace Middle.NestFront

open Feat.Rec.WFCheck (lamCount)

/-- `f` under `n` more binders, applied to them; `t` is the value of `f`, whose binders have the types. -/
def etaWrap : Nat → Expr → Expr → Expr
  | n + 1, f, .lam x d b bi => .lam x d (etaWrap n (.app (f.liftLooseBVars 0 1) (.bvar 0)) b) bi
  | _, f, _ => f

/-- `f args` with the missing arguments bound; `u` is the compiled body of `f`. -/
def etaCall (u : DefinitionVal) (f : Expr) (args : Array Expr) : Expr :=
  let t := (u.value.instantiateLevelParams u.levelParams f.constLevels!).beta args
  etaWrap (lamCount u.value - args.size) (mkAppN f args) t

/-- `e`, where each use of a function with a body has all the arguments of the body. `body` is asked for the name without `_unsafe_rec`. -/
partial def etaRec (body : Name → Option DefinitionVal) (e : Expr) : Expr :=
  match e with
  | .app .. | .const .. =>
    let args := e.getAppArgs.map (etaRec body)
    match e.getAppFn with
    | f@(.const c _) => match body ((Compiler.isUnsafeRecName? c).getD c) with
      | some u => if args.size < lamCount u.value then etaCall u f args else mkAppN f args
      | none => mkAppN f args
    | f => mkAppN (etaRec body f) args
  | .lam n d b bi => .lam n d (etaRec body b) bi
  | .letE n d v b nd => .letE n d (etaRec body v) (etaRec body b) nd
  | .mdata m e => .mdata m (etaRec body e)
  | .proj S i e => .proj S i (etaRec body e)
  | e => e

end Middle.NestFront
