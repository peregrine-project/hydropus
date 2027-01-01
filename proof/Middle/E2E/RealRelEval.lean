import Lean
import Mathlib.Tactic.ToExpr

/-!
# The program that proves that a source term computes its meaning

A symbolic evaluator of source terms, in continuation passing style. It builds a proof with one rule of `RealRel.lean`, `RealRelRec.lean` and
`RealRelRules.lean` for each construct; the kernel checks the proof. The rules are named here and not imported: this file imports only Lean.

* `eval`: the value of a term, with the proof of the run. `reify`: the proof that a value represents its meaning. `prove`: `Ev (sub ρ 0 e) A x`.
* Recursion on `Nat` and `List`: by `brecOn`, or by the recursor itself if it has no argument after the major premise (`evalRecLib`). For a type `T` of the
  user, `T.brecOn` and `T.below` are unfolded, and `T.rec` has the theorem `ns.RepR.T.recR` (`evalRec`), which `RealRelType.lean` makes.
  These take the representations of the parameters of `T`, and a projection of a structure is one case of its relation (`evalRules`).
* Not covered: well-founded recursion, proofs as arguments, partial applications of constructors.
-/

set_option autoImplicit false

namespace KleeneReal.Gen
open Lean Meta

mutual
/-- What is known of a value: a representation `rep` of its meaning, a closure, a constructor, or only that it is a value. -/
inductive Kind
  | fact (rep h : Expr)
  | clo (ρ : List SVal) (ρE ok : Expr) (e : Expr)
  | ctor (c : Name) (args : Array SVal)
  | ty
/-- A value: the source term `w`, its meaning `den`, and the proof `val` of `Val P w`. -/
inductive SVal
  | mk (w den val : Expr) (kind : Kind)
end

instance : Inhabited Kind := ⟨.ty⟩
instance : Inhabited SVal := ⟨.mk default default default .ty⟩

def SVal.w : SVal → Expr | .mk w _ _ _ => w
def SVal.den : SVal → Expr | .mk _ d _ _ => d
def SVal.val : SVal → Expr | .mk _ _ v _ => v
def SVal.kind : SVal → Kind | .mk _ _ _ k => k

/-- An environment: its values, its list as a term, and the proof of `EnvOK`. -/
structure Env where
  vals : List SVal
  ρ : Expr
  ok : Expr
  /-- The Lean term that a source term means: a constant that the front made has its value, since Lean does not have it. -/
  lean : Expr → Expr
deriving Inhabited

/-- `P`: the declarations, as a constant; `decls`: the same as data. `goal`: the proposition that is being proved. -/
structure Ctx where
  ns : Name
  P : Expr
  decls : Name → Option ConstantInfo
  lean : Expr → Expr
  goal : Expr := default

abbrev M := ReaderT Ctx (StateRefT (Std.HashMap ExprStructEq Expr) MetaM)

/-- The constants of `KleeneReal`. -/
def kn (c : Name) : Name := `KleeneReal ++ c
def kc (c : Name) (ls : List Level := []) : Expr := mkConst (kn c) ls
def isK (e : Expr) (c : Name) : Bool := e.isAppOf (kn c)

abbrev exprT : Expr := mkConst ``Lean.Expr
abbrev natT : Expr := mkConst ``Nat
abbrev listT : Expr := mkApp (mkConst ``List [.zero]) exprT
def prodT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) a b
def pairE (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) a b x y
def reflB (b : Bool) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr b)
def reflSome (α x : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [.zero]) α) (mkApp2 (mkConst ``some [.zero]) α x)
def listE (xs : List Expr) : Expr := xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [.zero]) exprT x l) (mkApp (mkConst ``List.nil [.zero]) exprT)
def appE (f a : Expr) : Expr := mkApp2 (mkConst ``Lean.Expr.app) f a
/-- The proof of `Free P f` for a term whose head is no constant. -/
def freeR : Expr := .lam `a exprT (reflB false) .default

/-- A rule of the source, with all arguments after `P`. -/
def rule (c : Name) (as : Array Expr) : M Expr := return mkAppN (kc c) (#[(← read).P] ++ as)
def runsP (e v : Expr) : M Expr := return mkApp3 (kc `Runs) (← read).P e v

/-- The term as data, once for each term. Terms with other names of binders are other terms. -/
def quote (e : Expr) : M Expr := do
  if let some q := (← get)[(⟨e⟩ : ExprStructEq)]? then return q
  let q := toExpr e
  modify (·.insert ⟨e⟩ q)
  return q

def Env.nil : M Env := return { vals := [], ρ := listE [], ok := ← rule `EnvOK.nil #[], lean := (← read).lean }
def Env.cons (s : SVal) (E : Env) : M Env := return {
  vals := s :: E.vals, ρ := mkApp3 (mkConst ``List.cons [.zero]) exprT s.w E.ρ, ok := ← rule `EnvOK.cons #[s.w, E.ρ, s.val, E.ok], lean := E.lean }
/-- The source term `e` in the environment. -/
def Env.code (E : Env) (e : Expr) : M Expr := return mkApp3 (kc `sub) E.ρ (mkRawNatLit 0) (← quote e)
/-- Its meaning. -/
def Env.den (E : Env) (e : Expr) : Expr := ((E.lean e).instantiate (E.vals.map SVal.den).toArray).headBeta

def natD : M Expr := return mkConst ((← read).ns ++ `natD)
def listD : M Expr := return mkConst ((← read).ns ++ `listD)
def natCt : M Expr := do rule `NatDecls.ctors #[← natD]
def pairOK : M Expr := do rule `NatDecls.toPairOK #[← natD]

/-! ## Representations of types -/

def levelOf (t : Expr) : M Level := return (← instantiateLevelMVars (← getLevel t)).normalize

/-- The representation for the type `t`. -/
partial def repOf (t : Expr) : M Expr := do
  let P := (← read).P
  let t := (← instantiateMVars t).headBeta
  let t ← if t.getAppFn matches .const (.str _ "below") _ then pure t else whnfR t
  let any : M Expr := return mkApp2 (kc `Rep.any [← levelOf t]) P t
  if ← isProp t then return ← any
  -- a type of `addType` or `#real_type`, at the representations of its parameters
  if let .const c ls := t.getAppFn then
    let r := (← read).ns ++ `Rep ++ c
    if (← getEnv).contains r then return mkAppN (mkConst r ls) (t.getAppArgs ++ (← t.getAppArgs.mapM repOf))
  match t with
  | .sort _ => any
  | .forallE n a b _ =>
    if (← whnfR a).isSort then return ← any
    withLocalDeclD n a fun x => do
      let bx := b.instantiate1 x
      return mkAppN (kc `Rep.arr [← levelOf a, ← levelOf bx]) #[P, a, ← mkLambdaFVars #[x] bx, ← repOf a, ← mkLambdaFVars #[x] (← repOf bx)]
  | _ => match t.getAppFn, t.getAppArgs with
    | .const ``Nat _, _ => return mkApp2 (kc `Rep.nat) P (← natCt)
    | .const ``PUnit _, _ => any
    | .const ``List [l], #[a] =>
      let D ← listD
      -- a program that only builds lists has no `ListDecls`
      unless (← getEnv).contains D.constName! do
        return mkAppN (kc `Rep.list [l]) #[P, reflSome natT (mkRawNatLit 1), reflSome natT (mkRawNatLit 3), a, ← repOf a]
      return mkAppN (kc `Rep.list [l]) #[P, ← rule `ListDecls.nil #[D], ← rule `ListDecls.cons #[D], a, ← repOf a]
    | .const ``Option [l], #[a] =>
      return mkAppN (kc `Rep.option [l]) #[P, reflSome natT (mkRawNatLit 1), reflSome natT (mkRawNatLit 2), a, ← repOf a]
    | .const ``Nat.below _, #[C, n] => do
      let (A, l) ← family natT C
      return mkAppN (kc `Rep.natBelow [l]) #[P, ← pairOK, C, A, n]
    | .const ``List.below [_, k], #[a, C, n] => do
      let (A, l) ← family (mkApp (mkConst ``List [k]) a) C
      return mkAppN (kc `Rep.listBelow [k, l]) #[P, ← pairOK, a, C, A, n]
    | .const ``PProd ls, #[a, b] => return mkAppN (kc `Rep.pprod ls) #[P, ← rule `PairOK.pair #[← pairOK], a, b, ← repOf a, ← repOf b]
    | .const (.str T "below") (_ :: ls), as => do
      let (ps, C) := (as.pop.pop, as[as.size - 2]!)
      let (A, l) ← family (mkAppN (mkConst T ls) ps) C
      return mkAppN (mkConst ((← read).ns ++ `RepB ++ T) (l :: ls)) (ps ++ #[C, A, as.back!])
    | _, _ => throwError "no representation of the type {t}"
where
  /-- The representations of a family of types, and its level. -/
  family (I C : Expr) : M (Expr × Level) := withLocalDeclD `t I fun t => do
    let T := (mkApp C t).headBeta
    return (← mkLambdaFVars #[t] (← repOf T), ← levelOf T)

/-- The type of a representation and its level. -/
def repParts (rep : Expr) : M (Expr × Level) := do
  let T ← whnfR (← inferType rep)
  return (T.appArg!, T.getAppFn.constLevels!.head!)
/-- `rep.R w x`. -/
def holds (rep w x : Expr) : M Expr := do
  let (α, l) ← repParts rep
  return mkAppN (kc `Rep.R [l]) #[(← read).P, α, rep, w, x]
def mkFact (rep w den h : Expr) : M SVal := do
  let (α, l) ← repParts rep
  return .mk w den (mkAppN (kc `Rep.val [l]) #[(← read).P, α, rep, w, den, h]) (.fact rep h)
/-- `Ev e rep x`. -/
def evP (e rep x : Expr) : M Expr := do
  let (α, l) ← repParts rep
  return mkAppN (kc `Ev [l]) #[(← read).P, α, e, rep, x]

/-- From `h : ∃ v, Runs P e v ∧ S v`. -/
def elim (e S h : Expr) (k : (v run s : Expr) → M Expr) : M Expr := do
  let p := .lam `v exprT (mkApp2 (mkConst ``And) (← runsP e (.bvar 0)) (mkApp S (.bvar 0)).headBeta) .default
  let G := (← read).goal
  withLocalDeclD `v exprT fun v => withLocalDeclD `h (mkApp p v).headBeta fun hv => do
    let r ← runsP e v
    let s := (mkApp S v).headBeta
    let b ← k v (mkApp3 (mkConst ``And.left) r s hv) (mkApp3 (mkConst ``And.right) r s hv)
    return mkAppN (mkConst ``Exists.elim [1]) #[exprT, p, G, h, ← mkLambdaFVars #[v, hv] b]

/-- The same for `h : Ev e rep x`. -/
def elimEv (e rep x h : Expr) (k : SVal → Expr → M Expr) : M Expr := do
  elim e (← withLocalDeclD `v exprT fun v => do mkLambdaFVars #[v] (← holds rep v x)) h fun v run s => do k (← mkFact rep v x s) run

/-- The arguments of a source term that is given as data. -/
partial def spineQ (w : Expr) (as : List Expr := []) : List Expr :=
  if w.isAppOfArity ``Lean.Expr.app 2 then spineQ w.appFn!.appArg! (w.appArg! :: as) else as

/-- Unfolds a representation to one of the forms with rules. -/
def repForm (rep : Expr) : M Expr := do
  let r ← whnfR rep
  if isK r `Rep.natBelow || isK r `Rep.listBelow then
    let r' ← whnf r
    -- `whnf` may open `Rep.pprod` too; unfold one step only
    if r'.isAppOf (kn `Rep.mk) then return (← unfoldDefinition? r).getD r else return r'
  else return r

/-- `rep.R w x` as a relation `I ps w x` with rules, and the names of the rules. For a type of the user it is `ns.RepR.T ps w x`, with the parameters of `T` and
their representations as `ps`. -/
def relation (rep w x : Expr) : M (Expr × List Name) := do
  let ns := (← read).ns
  let rep ← whnfR rep
  if let .const r ls := rep.getAppFn then
    let T := r.replacePrefix (ns ++ `Rep) .anonymous
    let R := ns ++ `RepR ++ T
    if (← getEnv).contains R then
      let .inductInfo iv ← getConstInfo T | throwError "{T}"
      return (mkAppN (mkConst R ls) (rep.getAppArgs ++ #[w, x]), iv.ctors.map (·.replacePrefix T R))
  let t ← whnf (← holds rep w x)
  let .const I _ := t.getAppFn | throwError "no relation for {rep}"
  let .inductInfo iv ← getConstInfo I | throwError "no relation for {rep}"
  return (t, iv.ctors)

/-- The fields of the constructor in the conclusion of a rule, from the premises `xs` of the rule. `np`: the number of parameters. -/
def ruleFields (np : Nat) (xs : Array Expr) (concl : Expr) : M (List SVal) := do
  let ws := (spineQ concl.appFn!.appArg!).drop np
  let ds := concl.appArg!.getAppArgs.toList.drop np
  (ws.zip ds).mapM fun (wi, di) => do
    let hyp ← xs.findM? fun h => do
      let t ← inferType h
      return t.isApp && t.appArg! == di && t.appFn!.isApp && t.appFn!.appArg! == wi
    match hyp with
    | some h => mkFact (← repOf (← inferType di)) wi di h
    | none =>
      let some h ← xs.findM? fun h => return (← inferType h) == mkApp2 (kc `Val) (← read).P wi | throwError "the field {wi}"
      return .mk wi di h .ty

/-- The declaration of the type whose `casesOn` is `c`. -/
def casesOf (ctx : Ctx) (c : Name) : Option InductiveVal := match c with
  | .str T "casesOn" => match ctx.decls T with
    | some (.inductInfo iv) => some iv
    | _ => none
  | _ => none

/-- `e` at the levels `us`, as the model has it: Lean's own function also simplifies `max 1 1`. -/
def instLevels (ps : List Name) (us : List Level) (e : Expr) : Expr :=
  let rec at' : Level → Level
    | .param n => ((ps.zip us).lookup n).getD (.param n)
    | .succ l => .succ (at' l)
    | .max a b => .max (at' a) (at' b)
    | .imax a b => .imax (at' a) (at' b)
    | l => l
  if ps.isEmpty then e else e.replace fun
    | .const c ls => some (.const c (ls.map at'))
    | .sort l => some (.sort (at' l))
    | _ => none

/-- `fun xs => b` for the first `k` binders `xs` of the type, as `EraseProof.lamsOf`. -/
def lamsOf : Nat → Expr → Expr → Expr
  | k + 1, .forallE n d t bi, b => .lam n d (lamsOf k t b) bi
  | _, _, b => b

/-! ## The evaluator -/

mutual

/-- Evaluates `e` and goes on with its value and the proof of the run. -/
partial def eval (E : Env) (e : Expr) (k : SVal → Expr → M Expr) : M Expr := do
  let P := (← read).P
  match e with
  | .bvar i =>
    let s := E.vals[i]!
    k s (← rule `Val.run #[s.w, s.val])
  | .mdata d b => eval E b fun s h => do k s (← rule `Runs.mdataAt #[toExpr d, ← E.code b, s.w, h])
  | .lit (.natVal n) =>
    let q := mkRawNatLit n
    k (← mkFact (← repOf natT) (← quote e) e (mkApp (kc `IsNum.lit) q)) (← rule `Runs.lit #[q])
  | .lam n t b bi =>
    let w ← E.code e
    let val ← rule `Val.clo #[E.ρ, E.ok, toExpr n, ← quote t, ← quote b, toExpr bi, reflB true]
    k (.mk w (E.den e) val (.clo E.vals E.ρ E.ok e)) (← rule `Val.run #[w, val])
  | .letE n t a b nd => eval E a fun s h => do
    let E' ← Env.cons s E
    eval E' b fun r hr => do
      k r (← rule `Runs.letAt #[E.ρ, E.ok, toExpr n, ← quote t, ← quote a, ← quote b, s.w, r.w, toExpr nd, h, s.val, hr])
  | .proj S i b => eval E b fun s h => do
    -- the field `i`, for the constructor `w` with the fields `fs`
    let field := fun (w hw : Expr) (fs : List SVal) (k : SVal → Expr → M Expr) => do
      let r := fs[i]!
      let fsE := listE (fs.map SVal.w)
      k r (← rule `Runs.proj #[toExpr S, mkRawNatLit i, ← E.code b, w, r.w, fsE, hw,
        reflSome (prodT natT listT) (pairE natT listT (mkRawNatLit 0) fsE), reflSome exprT r.w])
    match s.kind with
    | .ctor c args =>
      let some (.ctorInfo cv) := (← read).decls c | throwError "{c}"
      field s.w h (args.toList.drop cv.numParams) k
    | .fact rep hr =>
      let r ← repForm rep
      unless r.isAppOfArity (kn `Rep.pprod) 6 do
        let denAt := fun x => .proj S i x
        return ← evalRules (← E.code e) (← E.code b) s rep hr h (fun x => do repOf (← inferType (denAt x))) denAt (fun _ => field) k
      let #[_, _, α, β, A, B] := r.getAppArgs | unreachable!
      let q := mkAppN (kc (if i = 0 then `PairOK.fst else `PairOK.snd) r.getAppFn.constLevels!) #[P, ← pairOK, α, β, A, B, ← E.code b, s.w, s.den, h, hr]
      elimEv (← E.code e) (if i = 0 then A else B) (.proj ``PProd i s.den) q k
    | _ => throwError "projection"
  | .const .. | .app .. => evalSpine E e k
  | .sort _ | .forallE .. => evalTy E e k
  | _ => throwError "no rule for {e}"

/-- The value of a type. -/
partial def evalTy (E : Env) (e : Expr) (k : SVal → Expr → M Expr) : M Expr := do
  elim (← E.code e) (mkApp (kc `Val) (← read).P) (← rule `tyEv_run #[E.ρ, E.ok, ← quote e, reflB true]) fun v run s => k (.mk v (E.den e) s .ty) run

/-- The value of an argument. Types without definitions are evaluated by `tyEv`. -/
partial def evalArg (E : Env) (e : Expr) (k : SVal → Expr → M Expr) : M Expr := do
  if !(e matches .bvar _ | .lam ..) && plain (← read).decls e && (← whnfR (← inferType (E.den e))).isSort then evalTy E e k else eval E e k
where
  plain (decls : Name → Option ConstantInfo) : Expr → Bool
    | .bvar _ | .sort _ | .forallE .. | .lam .. => true
    | .const c _ => (decls c matches some (.inductInfo _) | some (.axiomInfo _))
    | .app f a => plain decls f && plain decls a && !(f.getAppFn matches .bvar _ && (E.vals[f.getAppFn.bvarIdx!]!.kind matches .clo ..))
    | _ => false

partial def evalArgs (E : Env) : List Expr → (List SVal → Expr → M Expr) → M Expr
  | [], k => do k [] (← rule `RunsL.nil #[])
  | a :: as, k => evalArg E a fun s h => evalArgs E as fun ss hs => do
    k (s :: ss) (← rule `RunsL.cons #[← E.code a, s.w, listE (← as.mapM E.code), listE (ss.map SVal.w), h, hs])

/-- The definition, constructor, match or recursion at the head of `e`, or an application. -/
partial def evalSpine (E : Env) (e : Expr) (k : SVal → Expr → M Expr) : M Expr := do
  let ctx ← read
  let args := e.getAppArgs
  if let .const c us := e.getAppFn then
    let usE := toExpr us
    match ctx.decls c with
    | none => throwError "{c} is not declared"
    | some (.ctorInfo cv) =>
      if args.size = cv.numParams + cv.numFields then
        return ← evalArgs E args.toList fun ss h => do
          let ws := listE (ss.map SVal.w)
          let hc := reflSome natT (mkRawNatLit args.size)
          let ok ← ss.foldrM (fun s E => Env.cons s E) (← Env.nil)
          let w := ss.foldl (fun f s => appE f s.w) (← quote e.getAppFn)
          k (.mk w (E.den e) (← rule `Val.ctor #[toExpr c, usE, ws, hc, ok.ok]) (.ctor c ss.toArray))
            (← rule `Runs.ctorAt #[toExpr c, usE, listE (← args.toList.mapM E.code), ws, hc, h])
      if args.size < cv.numParams + cv.numFields then throwError "partial application of the constructor {c}"
    | some (.recInfo rv) =>
      if args.isEmpty then
        -- the value of `T.rec._hydropus_rec`, which the front uses for some types (`RecBody.lean`)
        let ar := rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1
        let body := lamsOf ar (instLevels rv.levelParams us rv.type) (mkAppN e ((List.range ar).reverse.map Expr.bvar).toArray)
        return ← eval (← Env.nil) body fun s _ => do
          k (.mk s.w (E.den e) s.val s.kind) (← rule `Runs.etaAt #[toExpr c, usE, ← quote body, reflSome exprT (← quote body), reflB true])
      if c == ``Nat.rec && args.size = 4 || c == ``List.rec && args.size = 5 then return ← evalRecLib E e c us args k
      if args.size = rv.numParams + rv.numMinors + 2 && (← getEnv).contains (ctx.ns ++ `RepR ++ c.getPrefix ++ `recR) then return ← evalRec E e c.getPrefix us args k
      if args.size ≤ rv.numParams + rv.numMinors + 2 then throwError "no rule for the recursor {c} at {args.size} arguments"
    | some (.inductInfo _) | some (.axiomInfo _) | some (.thmInfo _) | some (.opaqueInfo _) =>
      return ← evalArgs E args.toList fun ss h => do
        let ok ← ss.foldrM (fun s E => Env.cons s E) (← Env.nil)
        let w := ss.foldl (fun f s => appE f s.w) (← quote e.getAppFn)
        let q ← rule `Runs.atomAt #[toExpr c, usE, reflB true, mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [.zero]) natT)
          (mkApp (mkConst ``none [.zero]) natT), listE (← args.toList.mapM E.code), listE (ss.map SVal.w), h, ok.ok]
        let r ← runsP (← E.code e) w
        let s := mkApp2 (kc `Val) ctx.P w
        k (.mk w (E.den e) (mkApp3 (mkConst ``And.right) r s q) .ty) (mkApp3 (mkConst ``And.left) r s q)
    | some ci =>
      -- a case that cannot occur: the meaning of the argument is a proof of `False`
      if c == ``False.elim && args.size = 2 then return mkApp2 (mkConst ``False.elim [.zero]) ctx.goal (E.den args[1]!)
      if c == ``Nat.brecOn && args.size = 3 || c == ``List.brecOn && args.size = 4 then return ← evalBrec E e c us args k
      if let some iv := casesOf ctx c then
        let maj := iv.numParams + 1 + iv.numIndices
        if args.size = maj + 1 + iv.ctors.length then return ← evalCases E e c us args iv maj k
      if args.isEmpty then
        let thm := ctx.ns ++ c
        if (← getEnv).contains thm then
          return ← elimEv (← E.code e) (← repOf (← inferType e)) e (mkConst thm) k
        let .defnInfo d := ci | throwError "no rule for the constant {c}"
        let body := instLevels d.levelParams us d.value
        let hu := reflSome exprT (← quote body)
        return ← eval (← Env.nil) body fun s h => do k (.mk s.w (E.den e) s.val s.kind) (← rule `Runs.unfoldAs #[toExpr c, usE, ← quote body, s.w, hu, reflB true, h])
  let .app f a := e | throwError "no rule for {e}"
  eval E f fun fv hf => evalArg E a fun av ha => do
    let free ← match e.getAppFn with
      | .bvar i => match E.vals[i]!.kind with
        | .fact rep h => do
          let r ← repForm rep
          let #[P, α, β, A, B] := r.getAppArgs | throwError "application of a value with {rep}"
          let hd := mkAppN (kc `Rep.arr_lam r.getAppFn.constLevels!) #[P, α, β, A, B, E.vals[i]!.w, E.vals[i]!.den, h]
          -- the head of `f` is the value of the variable, also if `f` has arguments
          rule `Free.of_lam #[← E.code f, hd]
        | _ => pure freeR
      | _ => pure freeR
    apply (← E.code f) (← E.code a) fv hf free av ha k

/-- The application of the value `fv` of `f` to the value `av` of `a`. -/
partial def apply (f a : Expr) (fv : SVal) (hf free : Expr) (av : SVal) (ha : Expr) (k : SVal → Expr → M Expr) : M Expr := do
  match fv.kind with
  | .clo ρ ρE ok (.lam n t b bi) =>
    let E' ← Env.cons av ⟨ρ, ρE, ok, (← read).lean⟩
    eval E' b fun r hr => do k r (← rule `Runs.appClo #[ρE, ok, toExpr n, ← quote t, ← quote b, f, a, av.w, r.w, toExpr bi, free, hf, ha, av.val, hr])
  | .fact rep h =>
    let r ← repForm rep
    unless r.isAppOfArity (kn `Rep.arr) 5 do throwError "application of a value with {rep}"
    let #[P, α, β, A, B] := r.getAppArgs | unreachable!
    let hx ← reify av A
    let q := mkAppN (kc `Rep.arr_app r.getAppFn.constLevels!) #[P, α, β, A, B, f, a, fv.w, av.w, fv.den, av.den, free, hf, h, ha, hx]
    elimEv (appE f a) (mkApp B av.den).headBeta (mkApp fv.den av.den).headBeta q k
  | .ty =>
    let w := appE fv.w av.w
    let q ← rule `Runs.atomApp #[f, fv.w, a, av.w, free, hf, fv.val, reflB true, freeR, ha, av.val]
    let r ← runsP (appE f a) w
    let s := mkApp2 (kc `Val) (← read).P w
    k (.mk w (mkApp fv.den av.den).headBeta (mkApp3 (mkConst ``And.right) r s q) .ty) (mkApp3 (mkConst ``And.left) r s q)
  | _ => throwError "application of {fv.den}"

/-- The application of a case, whose head is an abstraction or a variable, to the fields. -/
partial def applyAll (f : Expr) (fv : SVal) (hf : Expr) : List SVal → (SVal → Expr → M Expr) → M Expr
  | [], k => k fv hf
  | s :: ss, k => do apply f s.w fv hf freeR s (← rule `Val.run #[s.w, s.val]) fun r hr => applyAll (appE f s.w) r hr ss k

/-- A proof that the value represents its meaning. -/
partial def reify (s : SVal) (rep : Expr) : M Expr := do
  let r ← repForm rep
  if isK r `Rep.any then return s.val
  match s.kind with
  | .fact _ h => return h
  | .clo ρ ρE ok (.lam n t b bi) =>
    unless r.isAppOfArity (kn `Rep.arr) 5 do throwError "a function for {rep}"
    let #[P, α, β, A, B] := r.getAppArgs | unreachable!
    let body ← withLocalDeclD `a exprT fun a => withLocalDeclD `x α fun x => do
      withLocalDeclD `hx (← holds A a x) fun hx => do
        let E' ← Env.cons (← mkFact A a x hx) ⟨ρ, ρE, ok, (← read).lean⟩
        mkLambdaFVars #[a, x, hx] (← prove E' b (mkApp B x).headBeta (mkApp s.den x).headBeta)
    return mkAppN (kc `Rep.arr_clo r.getAppFn.constLevels!) #[P, α, β, A, B, ρE, ok, toExpr n, ← quote t, ← quote b, toExpr bi, reflB true, s.den, body]
  | .ctor c args =>
    if c == ``Nat.zero then return kc `IsNum.zero
    if c == ``Nat.succ then return mkApp3 (kc `IsNum.succ) args[0]!.w args[0]!.den (← reify args[0]! rep)
    if isK r `Rep.pprod then
      let #[P, h, α, β, A, B] := r.getAppArgs | unreachable!
      let #[t, t', a, b] := args | throwError "{c}"
      let us := s.w.appFn!.appArg!.appFn!.appArg!.appFn!.appArg!.appFn!.appArg!.appArg! -- the head of an application to four arguments, as data
      return mkAppN (kc `Rep.pprod_mk r.getAppFn.constLevels!) #[P, h, α, β, A, B, us, t.w, t'.w, a.w, b.w, s.den, t.val, t'.val, ← reify a A, ← reify b B]
    let (T, rules) ← relation rep s.w s.den
    let some (.ctorInfo cv) := (← read).decls c | throwError "{c}"
    let g ← mkFreshExprMVar T
    let gs ← g.mvarId!.apply (mkConst rules[cv.cidx]! T.getAppFn.constLevels!)
    for m in gs do
      if ← m.isAssigned then continue
      let t ← instantiateMVars (← m.getType)
      let isVal := isK t `Val
      let w := if isVal then t.appArg! else t.appFn!.appArg!
      if isVal && w == s.w then m.assign s.val else
        let some a := args.find? (·.w == w) | throwError "the field {w}"
        if isVal then m.assign a.val else m.assign (← reify a (← repOf (← inferType a.den)))
    instantiateMVars g
  | _ => throwError "no representation of {s.den}"

/-- **`Ev (sub ρ 0 e) rep x`.** -/
partial def prove (E : Env) (e rep x : Expr) : M Expr := do
  let code ← E.code e
  let goal ← evP code rep x
  withReader ({ · with goal }) <| eval E e fun s h => intro code rep x s h

/-- The end of a run. -/
partial def intro (code rep x : Expr) (s : SVal) (h : Expr) : M Expr := do
  let p ← withLocalDeclD `v exprT fun v => do mkLambdaFVars #[v] (mkApp2 (mkConst ``And) (← runsP code v) (← holds rep v x))
  return mkApp4 (mkConst ``Exists.intro [1]) exprT p s.w (mkApp4 (mkConst ``And.intro) (← runsP code s.w) (← holds rep s.w x) h (← reify s rep))

/-- A match: a known constructor selects its case, else there is one case for each constructor. -/
partial def evalCases (E : Env) (e : Expr) (c : Name) (us : List Level) (args : Array Expr) (iv : InductiveVal) (maj : Nat)
    (k : SVal → Expr → M Expr) : M Expr := do
  let ctx ← read
  let code ← E.code e
  let nameT := mkConst ``Name
  let hcases := fun (T : Name) (m a : Nat) =>
    reflSome (prodT nameT (prodT natT natT)) (pairE nameT (prodT natT natT) (toExpr T) (pairE natT natT (mkRawNatLit m) (mkRawNatLit a)))
  let mE ← E.code args[maj]!
  -- the run of the match for the constructor `i` with the fields `fs`
  let branch := fun (i : Nat) (mv : Expr) (hm : Expr) (fs : List SVal) (k : SVal → Expr → M Expr) => do
    let alt := args[maj + 1 + i]!
    let altE ← E.code alt
    eval E alt fun fv hf => do
      applyAll altE fv hf fs fun r hr => do
        let fsE := listE (fs.map SVal.w)
        k r (← rule `Runs.casesG #[toExpr c, toExpr us, listE (← args.toList.mapM E.code), fsE, mE, mv, altE, r.w, toExpr iv.name, mkRawNatLit maj,
          mkRawNatLit args.size, mkRawNatLit i, hcases iv.name maj args.size, mkApp2 (mkConst ``Eq.refl [1]) natT (mkRawNatLit args.size), reflSome exprT mE,
          reflSome (prodT natT listT) (pairE natT listT (mkRawNatLit i) fsE), reflSome exprT altE, hm, hr])
  eval E args[maj]! fun mv hm => do
    match mv.kind with
    | .ctor cn as =>
      let some (.ctorInfo cv) := ctx.decls cn | throwError "{cn}"
      branch cv.cidx mv.w hm (as.toList.drop cv.numParams) k
    | .fact rep h =>
      let dargs := args.map E.den
      let xT ← inferType mv.den
      let denAt := fun x => mkAppN e.getAppFn (dargs.set! maj x)
      let repAt := fun x => do repOf (mkApp dargs[iv.numParams]! x).headBeta
      if iv.name == ``Nat then
        let #[M₀, m, z, s] := args | unreachable!
        let Q ← withLocalDeclD `x xT fun x => withLocalDeclD `v exprT fun v => do mkLambdaFVars #[x, v] (← holds (← repAt x) v (denAt x))
        let h0 ← prove E z (← repAt (mkConst ``Nat.zero)) dargs[2]!
        let h1 ← withLocalDeclD `k natT fun n => withLocalDeclD `u exprT fun u => withLocalDeclD `hu (mkApp2 (kc `IsNum) u n) fun hu => do
          let r ← repAt (mkApp (mkConst ``Nat.succ) n)
          let x := (mkApp dargs[3]! n).headBeta
          let sE ← E.code s
          let cd := appE sE u
          let fu ← mkFact rep u n hu
          let goal ← evP cd r x
          let b ← withReader ({ · with goal }) <| eval E s fun fv hf => applyAll sE fv hf [fu] fun t ht => intro cd r x t ht
          mkLambdaFVars #[n, u, hu] b
        let q ← rule `Runs.natCases #[toExpr us, ← E.code M₀, ← E.code m, ← E.code z, ← E.code s, hcases ``Nat 1 4, ← natCt, mv.w, mv.den, h, hm, Q, h0, h1]
        elimEv code (← repAt mv.den) (denAt mv.den) q k
      else evalRules code mE mv rep h hm repAt denAt branch k
    | _ => throwError "a match on {mv.den}"

/-- The value of `code`, which means `denAt mv.den`, by one case for each rule of the relation of `mv`: `branch` has the number of the constructor, its code, the
proof that `mE` evaluates to it, and its fields. -/
partial def evalRules (code mE : Expr) (mv : SVal) (rep h hm : Expr) (repAt : Expr → M Expr) (denAt : Expr → Expr)
    (branch : Nat → Expr → Expr → List SVal → (SVal → Expr → M Expr) → M Expr) (k : SVal → Expr → M Expr) : M Expr := do
  let xT ← inferType mv.den
  let (T, rules) ← relation rep mv.w mv.den
  let (I, ls) := (T.getAppFn.constName!, T.getAppFn.constLevels!)
  let ps := T.getAppArgs.pop.pop
  let motive ← withLocalDeclD `w exprT fun w => withLocalDeclD `x xT fun x => withLocalDeclD `h (mkAppN (mkConst I ls) (ps ++ #[w, x])) fun hh => do
    mkLambdaFVars #[w, x, hh] (← mkArrow (← runsP mE w) (← evP code (← repAt x) (denAt x)))
  let mut q := mkAppN (mkConst (I ++ `casesOn) ls) (ps ++ #[motive, mv.w, mv.den, h])
  for i in [0:rules.length] do
    let ct := mkAppN (mkConst rules[i]! ls) ps
    let b ← forallTelescope (← inferType ct) fun xs concl => do
      let w := concl.appFn!.appArg!
      let x := concl.appArg!
      let .ctorInfo cv ← getConstInfo x.getAppFn.constName! | throwError "{x}"
      let fs ← ruleFields cv.numParams xs concl
      let r ← repAt x
      let goal ← evP code r (denAt x)
      withLocalDeclD `hm (← runsP mE w) fun hm => do
        mkLambdaFVars (xs.push hm) (← withReader ({ · with goal }) <| branch i w hm fs fun t ht => intro code r (denAt x) t ht)
    q := mkApp q b
  elimEv code (← repAt mv.den) (denAt mv.den) (mkApp q hm) k

/-- The recursor of `Nat` or `List` in the source itself, without a further argument. -/
partial def evalRecLib (E : Env) (e : Expr) (c : Name) (us : List Level) (args : Array Expr) (k : SVal → Expr → M Expr) : M Expr := do
  let #[M, z, s, m] := (if c == ``Nat.rec then args else args.extract 1 5) | unreachable!
  eval E z fun zv hz => eval E s fun sv hs => eval E m fun mv hm => do
    let I ← inferType mv.den
    let (A, l) ← repOf.family I (E.den M)
    -- the types of the two cases, from the type of the recursor
    let .forallE _ tz b _ ← whnf (← inferType (mkAppN e.getAppFn ((args.extract 0 (args.size - 3)).map E.den))) | throwError "{e}"
    let .forallE _ ts _ _ ← whnf (b.instantiate1 zv.den) | throwError "{e}"
    let hx ← reify zv (← repOf tz)
    let hf ← reify sv (← repOf ts)
    let hw ← reify mv (← repOf I)
    let as := #[A, toExpr us, ← E.code M, ← E.code z, ← E.code s, ← E.code m, zv.w, sv.w, mv.w, mv.den, zv.den, sv.den, hz, hx, hs, hf, hm, hw]
    let q ← if c == ``Nat.rec then do
        let C ← withLocalDeclD `t I fun t => do mkLambdaFVars #[t] (mkApp (E.den M) t).headBeta
        pure <| mkAppN (kc `Ev.natRec [l]) (#[(← read).P, ← natCt, ← rule `NatDecls.recB #[← natD], C] ++ as)
      else do
        let el := I.appArg!
        pure <| mkAppN (kc `Ev.listRec [us[1]!, l]) (#[(← read).P, ← listD, el, ← repOf el, E.den M, as[0]!, as[1]!, ← E.code args[0]!] ++ as.extract 2 as.size)
    elimEv (← E.code e) (mkApp A mv.den).headBeta (E.den e) q k

/-- Evaluates all terms of a list. -/
partial def evalAll (E : Env) : List Expr → (List (SVal × Expr) → M Expr) → M Expr
  | [], k => k []
  | a :: as, k => evalArg E a fun s h => evalAll E as fun ss => k ((s, h) :: ss)

/-- The recursor of a type `T` of the user, by the theorem `ns.RepR.T.recR`: one case for each constructor, with the values at the smaller arguments. -/
partial def evalRec (E : Env) (e : Expr) (T : Name) (us : List Level) (args : Array Expr) (k : SVal → Expr → M Expr) : M Expr := do
  let ns := (← read).ns
  let R := ns ++ `RepR ++ T
  let .inductInfo iv ← getConstInfo T | throwError "{T}"
  let (np, dargs) := (iv.numParams, args.map E.den)
  let denAt := fun x => mkAppN e.getAppFn (dargs.set! (args.size - 1) x)
  let repAt := fun x => do repOf (mkApp dargs[np]! x).headBeta
  evalAll E (args.toList.drop (np + 1)) fun vs => do
    let (mv, hm) := vs.getLast!
    let ms := vs.dropLast
    let I ← whnfR (← inferType mv.den)
    let rI ← repOf I
    let (ls, ps) := (I.getAppFn.constLevels!, rI.getAppArgs) -- the parameters and their representations
    let runs ← ms.mapM fun (m, _) => rule `Val.run #[m.w, m.val]
    let Q ← withLocalDeclD `t I fun t => withLocalDeclD `v exprT fun v => do mkLambdaFVars #[t, v] (← holds (← repAt t) v (denAt t))
    let cases ← (iv.ctors.zip (ms.zip runs)).mapM fun (c, (m, _), run) => do
      forallTelescope (← inferType (mkAppN (mkConst (c.replacePrefix T R) ls) ps)) fun xs concl => do
        let fs ← ruleFields np xs concl
        -- not all fields of the head `T`: the parameter can be a type `T α` too
        let ys ← fs.filterMapM fun f => return if ← withReducible <| isDefEq (← inferType f.den) I then some f.den else none
        withLocalDeclsDND (ys.toArray.mapIdx fun i _ => ((`i).appendIndexAfter i, exprT)) fun is => do
          let hyps ← (ys.toArray.zip is).mapIdxM fun i (y, v) => return ((`q).appendIndexAfter i, ← holds (← repAt y) v (denAt y))
          withLocalDeclsDND hyps fun qs => do
            let ihs ← (ys.toArray.zip (is.zip qs)).mapM fun (y, v, q) => do mkFact (← repAt y) v (denAt y) q
            let as := fs ++ ihs.toList
            let x := concl.appArg!
            let r ← repAt x
            let code := as.foldl (fun f s => appE f s.w) m.w
            let goal ← evP code r (denAt x)
            mkLambdaFVars (xs ++ is ++ qs) (← withReader ({ · with goal }) <| applyAll m.w m run as fun t ht => intro code r (denAt x) t ht)
    let codes ← args.mapM E.code
    let q := mkAppN (mkConst (R ++ `recR) ls) (ps ++ #[toExpr us] ++ codes.extract 0 (np + 1) ++ (ms.map (·.1.w)).toArray ++ #[reflB true] ++ runs.toArray ++
      #[Q] ++ cases.toArray ++ #[mv.den, mv.w, ← reify mv rI] ++ codes.extract (np + 1) codes.size ++ #[reflB true] ++
      (ms.map (·.2)).toArray ++ #[hm])
    elimEv (← E.code e) (← repAt mv.den) (denAt mv.den) q k

/-- Structural recursion on a number or a list. -/
partial def evalBrec (E : Env) (e : Expr) (c : Name) (us : List Level) (args : Array Expr) (k : SVal → Expr → M Expr) : M Expr := do
  let P := (← read).P
  let isNat := c == ``Nat.brecOn
  let #[M₀, m, f] := (if isNat then args else args.extract 1 4) | unreachable!
  eval E M₀ fun Mv hM₀ => eval E m fun mv hm => eval E f fun Fv hf => do
    let .clo _ ρM okM (.lam n t b bi) := Mv.kind | throwError "the motive {M₀}"
    let .clo ρF ρFE okF (.lam nF tF (.lam nF' tF' bF biF') biF) := Fv.kind | throwError "the functional {f}"
    let I ← inferType mv.den
    let D ← if isNat then natD else listD
    let rI ← repOf I
    let hw ← reify mv rI
    let belowT := fun x => if isNat then mkApp2 (mkConst ``Nat.below us) Mv.den x else mkApp3 (mkConst ``List.below us) (E.den args[0]!) Mv.den x
    let (A, l) ← repOf.family I Mv.den
    let bT ← withLocalDeclD `t I fun x => mkLambdaFVars #[x] (belowT x)
    let (B, l') ← repOf.family I bT
    let (α, lI) ← repParts rI
    -- the relation of the argument
    let Rel ← withLocalDeclD `w exprT fun w => withLocalDeclD `t I fun x => do mkLambdaFVars #[w, x] (← whnf (← holds rI w x))
    let valI ← withLocalDeclD `w exprT fun w => withLocalDeclD `t I fun x => do
      withLocalDeclD `h (mkApp2 Rel w x).headBeta fun h => mkLambdaFVars #[w, x, h] (mkAppN (kc `Rep.val [lI]) #[P, α, rI, w, x, h])
    let (R1, val1) ← withLocalDeclD `w exprT fun w => do
      let q ← withLocalDeclD `t I fun x => mkLambdaFVars #[x] (mkApp2 Rel w x).headBeta
      let ex := mkApp2 (mkConst ``Exists [lI]) I q
      let v ← withLocalDeclD `h ex fun h => do
        mkLambdaFVars #[w, h] (mkAppN (mkConst ``Exists.elim [lI]) #[I, q, mkApp2 (kc `Val) P w, h, (mkApp valI w).headBeta])
      return (← mkLambdaFVars #[w] ex, v)
    let hM ← rule `MotOK.clo #[ρM, okM, R1, val1, toExpr n, ← quote t, ← quote b, toExpr bi, reflB true, .lam `w exprT (reflB true) .default]
    let body ← withLocalDeclD `w exprT fun w => withLocalDeclD `t I fun x => do
      withLocalDeclD `hw (mkApp2 Rel w x).headBeta fun hw => withLocalDeclD `d exprT fun d => withLocalDeclD `x (belowT x) fun y => do
        let rB := (mkApp B x).headBeta
        withLocalDeclD `hx (← holds rB d y) fun hy => do
          let E1 ← Env.cons (← mkFact rI w x hw) ⟨ρF, ρFE, okF, (← read).lean⟩
          let E2 ← Env.cons (← mkFact rB d y hy) E1
          mkLambdaFVars #[w, x, hw, d, y, hy] (← prove E2 bF (mkApp A x).headBeta (mkApp2 Fv.den x y).headBeta)
    let hF := mkAppN (kc `FunOK.clo [lI, l, l']) #[P, I, Mv.den, bT, Rel, valI, B, A, ρFE, okF, toExpr nF, toExpr nF', ← quote tF, ← quote tF', ← quote bF,
      toExpr biF, toExpr biF', reflB true, Fv.den, body]
    let lE := us.map toExpr
    let go := fun q => do elimEv (← E.code e) (mkApp A mv.den).headBeta (E.den e) q k
    if isNat then
      go <| mkAppN (kc `Ev.natBrecOn [l]) #[P, D, Mv.den, A, lE[0]!, Mv.w, Fv.w, ← E.code m, ← E.code f, mv.w, mv.den, ← E.code M₀,
        hM, hM₀, Fv.den, hF, hf, hm, hw]
    else
      let S₀ := args[0]!
      let el := I.appArg!
      evalTy E S₀ fun Sv hS => do
        go <| mkAppN (kc `Ev.listBrecOn [us[1]!, l]) #[P, D, el, ← repOf el, Mv.den, A, lE[0]!, lE[1]!, Sv.w, ← E.code S₀, Mv.w, Fv.w, ← E.code m, ← E.code f, mv.w,
          mv.den, ← E.code M₀, Sv.val, hS, hM, hM₀, Fv.den, hF, hf, hm, hw]

end

/-- The theorem `ns.c : Ev (.const c []) rep c`. -/
def addFun (ns : Name) (P : Expr) (decls : Name → Option ConstantInfo) (cn : Name) : MetaM Unit := do
  let e := mkConst cn
  let act : M (Expr × Expr) := do
    let rep ← repOf (← inferType e)
    let some (.defnInfo d) := decls cn | throwError "{cn} is no definition"
    let goal ← evP (← quote e) rep e
    let q ← withReader ({ · with goal }) <| eval (← Env.nil) d.value fun s h => do
      let h ← rule `Runs.unfoldAs #[toExpr cn, toExpr ([] : List Level), ← quote d.value, s.w, reflSome exprT (← quote d.value), reflB true, h]
      intro (← quote e) rep e s h
    return (goal, q)
  let env ← getEnv
  let lean := fun (e : Expr) => e.replace fun
    | .const c us => if env.contains c then none else match decls c with
      | some (.defnInfo d) => some (d.value.instantiateLevelParams d.levelParams us)
      | _ => none
    | _ => none
  let ((type, value), _) ← (act.run { ns, P, decls, lean }).run {}
  addDecl <| .thmDecl { name := ns ++ cn, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars value }

end KleeneReal.Gen
