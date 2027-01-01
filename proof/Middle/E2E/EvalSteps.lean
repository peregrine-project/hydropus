import Lean

/-!
# Evaluation in steps

`decide_steps` proves `b = true` for a closed computation `b`, as `decide_cbv` does. The recursion depth of `cbv` grows with the length of a
sequential program. Where `cbv` exceeds it, `decide_steps` does one step at the head (it unfolds a definition, or evaluates the value on which a
`match` or an `if` decides) and goes on in a loop. The proof is the chain of the equations of the steps, and the kernel checks it.
-/

set_option autoImplicit false

open Lean Meta Elab

namespace EvalSteps

/-- The functions that are evaluated by the rules of `cbv_eval` and not unfolded: first the arguments, then a rule. -/
initialize rulesExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun ns => ns.foldl (fun s a => a.foldl NameSet.insert s) {} }

/-- `steps_by_rules f g` declares functions that `steps_def` and `decide_steps` evaluate by the rules of `cbv_eval`. -/
elab "steps_by_rules" fs:(ppSpace ident)+ : command => Command.liftTermElabM do
  for f in fs do
    let n ← realizeGlobalConstNoOverload f
    modifyEnv (rulesExt.addEntry · n)

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : decide c = true) : ite c a b = a := by
  simp [of_decide_eq_true h]
theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : decide c = false) : ite c a b = b := by
  simp [of_decide_eq_false h]

/-- A value and the proof that the term is equal to it; no proof stands for `rfl`. -/
abbrev Res := Expr × Option Expr

/-- `cbv`, or `none` if it exceeds the recursion depth or `n` million heartbeats. The limit of the declaration stays in force. -/
def cbv? (e : Expr) (n : Nat) : MetaM (Option Res) := do
  let now ← IO.getNumHeartbeats
  let ctx ← readThe Core.Context
  let left := ctx.maxHeartbeats - (now - ctx.initHeartbeats)
  -- a limit of `0` would be no limit
  let limit := if ctx.maxHeartbeats = 0 then n * 1000000 else max 1 (min (left / 2) (n * 1000000))
  let run : MetaM Res := do
    match ← Tactic.Cbv.cbvEntry e with
    | .step e' h .. => return (← instantiateMVars e', some h)
    | _ => return (e, none)
  tryCatchRuntimeEx
    (some <$> withTheReader Core.Context ({ · with initHeartbeats := now, maxHeartbeats := limit }) run) fun ex => do
      if ex.isRuntime then
        checkSystem "evaluation in steps"
        return none
      else throw ex

/-- The composition of two proofs. -/
def trans? : Option Expr → Option Expr → MetaM (Option Expr)
  | none, q => return q
  | p, none => return p
  | some p, some q => some <$> mkEqTrans p q

/-- The composition of a chain of proofs, as a balanced tree, so that the depth of the proof is logarithmic. -/
partial def chain (ps : Array Expr) : MetaM (Option Expr) := do
  if ps.size = 0 then return none
  if ps.size = 1 then return some ps[0]!
  let k := ps.size / 2
  trans? (← chain ps[0:k]) (← chain ps[k:])

/-- The proof of `e = v` as a lemma of its own. -/
def lemma? (e v : Expr) (p : Option Expr) : MetaM Res := do
  let some p := p | return (v, none)
  let t ← instantiateMVars (← mkEq e v)
  let p ← instantiateMVars p
  if t.hasFVar || t.hasMVar || p.hasFVar || p.hasMVar then return (v, some p)
  return (v, some (mkConst (← mkAuxLemma .nil t p)))

/-- The head is a `match` or an `if`, so its step evaluates a value. -/
def decides (e : Expr) : MetaM Bool :=
  return (← matchMatcherApp? e.headBeta (alsoCasesOn := true)).isSome || e.isAppOf ``ite

/-- A `match` on the value of another `match`. -/
def nested (e : Expr) : MetaM Bool := do
  let some app ← matchMatcherApp? e.headBeta (alsoCasesOn := true) | return false
  app.discrs.anyM fun d => return (← matchMatcherApp? d (alsoCasesOn := true)).isSome

/-- The type of a `match` with this motive, and the types of its values, do not depend on the values. -/
partial def constMotive : Expr → Bool
  | .lam _ t b _ => !t.hasLooseBVars && constMotive b
  | b => !b.hasLooseBVars

/-- Half of the heartbeats of the declaration are used. `eval` then returns the term that it has reached. -/
def over : MetaM Bool := do
  let ctx ← readThe Core.Context
  return ctx.maxHeartbeats != 0 && 2 * ((← IO.getNumHeartbeats) - ctx.initHeartbeats) > ctx.maxHeartbeats

mutual
/-- The value of `e`, or the term that it has reached when `over` holds. -/
partial def eval (e : Expr) : MetaM Res := do
  let mut cur := e
  let mut ps : Array Expr := #[]
  -- the number of evaluating steps before the next attempt with `cbv`; it and the heartbeats of the attempt double after each failure
  -- in a `match` on a `match` the inner one is evaluated first, so an attempt on the outer one is of no use
  let mut wait := if ← nested e then 1 else 0
  let mut next := 1
  repeat
    if ← over then return ← lemma? e cur (← chain ps)
    if wait = 0 then
      wait := next
      let r? ← cbv? cur (2 * next)
      next := 2 * next
      if let some r := r? then
        if ps.isEmpty then return r
        return ← lemma? e r.1 (← chain (ps ++ r.2.toArray))
    let byRule := (rulesExt.getState (← getEnv)).contains (cur.getAppFn.constName?.getD .anonymous)
    if byRule || (← isConstructorApp? cur).isSome then
      let mut as := cur.getAppArgs
      for i in [0:as.size] do
        if (← isProof as[i]!) || (← isType as[i]!) || (← isClass? (← inferType as[i]!)).isSome then continue
        let (v, q) ← eval as[i]!
        if let some q := q then
          let as0 := as
          let f ← withLocalDeclD `d (← inferType as[i]!) fun x => mkLambdaFVars #[x] (mkAppN cur.getAppFn (as0.set! i x))
          unless ← isTypeCorrect f do throwError "dependent field{indentExpr cur}"
          ps := ps.push (← mkCongrArg f q)
          as := as.set! i v
      let mut v := mkAppN cur.getAppFn as
      if byRule && !(← over) then
        if let some (v', q) ← cbv? v 1000 then
          ps := ps ++ q.toArray
          v := v'
      return ← lemma? e v (← chain ps)
    let (e', q) ← try step cur catch ex =>
      -- no step at the head: `cbv` with all that is left
      match ← cbv? cur 1000 with
      | some r => return ← lemma? e r.1 (← chain (ps ++ r.2.toArray))
      | none => throw ex
    if q.isSome && (← decides cur) then wait := wait - 1
    ps := ps ++ q.toArray
    cur := e'
  return (cur, none)

/-- One step at the head. -/
partial def step (e : Expr) : MetaM Res := do
  let e := e.headBeta
  if let .letE n t v b _ := e then
    if (← whnfR t).isForall || (← isProp t) then return (b.instantiate1 v, none)
    let (v', q) ← eval v
    let f := Expr.lam n t b .default
    if let some q := q then
      if (← isTypeCorrect f) then return (b.instantiate1 v', some (← mkCongrArg f q))
    return (b.instantiate1 v, none)
  if let .mdata _ b := e then return (b, none)
  if let some app ← matchMatcherApp? e (alsoCasesOn := true) then
    let mut p : Option Expr := none
    let mut ds := app.discrs
    for i in [0:ds.size] do
      let (d', q) ← eval ds[i]!
      if let some q := q then
        let ds0 := ds
        let f ← withLocalDeclD `d (← inferType ds[i]!) fun x => do
          mkLambdaFVars #[x] { app with discrs := ds0.set! i x }.toExpr
        -- under a dependent `match` the value cannot be replaced; `reduceMatcher?` evaluates it by definitional unfolding
        if constMotive app.motive || (← isTypeCorrect f) then
          p ← trans? p (some (← mkCongrArg f q))
          ds := ds.set! i d'
    let e' := { app with discrs := ds }.toExpr
    if ← over then return (e', p)
    match ← reduceMatcher? e' with
    | .reduced e'' => return (e''.headBeta, p)
    | _ =>
      let e'' ← whnfCore e'
      if e'' == e' then throwError "match on{indentExpr e'}"
      return (e'', p)
  if e.isAppOf ``ite && e.getAppNumArgs ≥ 5 then
    let as := e.getAppArgs
    let dec ← mkAppOptM ``Decidable.decide #[as[1]!, as[2]!]
    let (b, q) ← eval dec
    let q ← match q with
      | some q => pure q
      | none => mkEqRefl dec
    let isT := b.isConstOf ``Bool.true
    if (← over) && !isT && !b.isConstOf ``Bool.false then return (e, none)
    unless isT || b.isConstOf ``Bool.false do throwError "condition{indentExpr b}"
    let mut h ← mkAppOptM (if isT then ``ite_t else ``ite_f) #[as[0]!, as[1]!, as[2]!, as[3]!, as[4]!, q]
    for a in as[5:] do h ← mkCongrFun h a
    return ((mkAppN as[if isT then 3 else 4]! as[5:]).headBeta, some h)
  -- only the projection: `whnfCore` on the whole term would go on into the arguments
  if let .proj S i s := e.getAppFn then
    if let some f ← projectCore? s i then return ((mkAppN f e.getAppArgs).headBeta, none)
    if (← isClass? (← inferType s)).isSome then
      if let some f ← projectCore? (← whnf s) i then return ((mkAppN f e.getAppArgs).headBeta, none)
    else
      let (s', q) ← eval s
      let e' := (mkAppN ((← projectCore? s' i).getD (.proj S i s')) e.getAppArgs).headBeta
      let some q := q | return (e', none)
      let f ← withLocalDeclD `d (← inferType s) fun x => mkLambdaFVars #[x] (mkAppN (.proj S i x) e.getAppArgs)
      if ← isTypeCorrect f then return (e', some (← mkCongrArg f q))
  let .const c us := e.getAppFn | do
    let e' ← whnfCore e
    if e' == e then throwError "no head{indentExpr e}"
    return (e', none)
  -- by the equation of the definition: for a step by definitional unfolding the kernel can evaluate the arguments
  if let some eqn ← getUnfoldEqnFor? c (nonRec := true) then
    let h := mkConst eqn us
    let n ← forallTelescope (← inferType h) fun xs _ => pure xs.size
    let as := e.getAppArgs
    if n ≤ as.size then
      let mut h := mkAppN h as[0:n]
      for a in as[n:] do h ← mkCongrFun h a
      let some (_, _, r) := (← instantiateMVars (← inferType h)).eq? | throwError "equation {eqn}"
      return (r.headBeta, some h)
  if let some e' ← unfoldDefinition? e then return (e'.headBeta, none)
  let e' ← whnfCore e
  unless e' == e do return (e', none)
  let some e' ← unfoldProjInst? e | throwError "no step{indentExpr e}"
  return (e', none)
end

/-- Closes a goal `b = true` for a closed computation `b`. -/
elab "decide_steps" : tactic => Tactic.liftMetaFinishingTactic fun g => do
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  let (v, p) ← eval l
  unless v == r do throwError "the value is{indentExpr v}"
  g.assign (← match p with
    | some p => pure p
    | none => mkEqRefl l)

/-- `steps_def x := e` defines `x` as the value of the closed computation `e` and proves `x_eq : e = x`. If the value needs more than the heartbeats
of one declaration, `x` is the term that the evaluation has reached, and another `steps_def y := x` goes on from there. -/
elab "steps_def " x:ident " := " t:term : command => Command.liftTermElabM do
  let e ← Term.elabTermAndSynthesize t none
  let e ← instantiateMVars e
  -- a constant without arguments: from its value, which is equal by definition
  let e0 ← match e with
    | .const c .nil => pure (((← getEnv).find? c).bind (·.value?) |>.getD e)
    | _ => pure e
  let (v, p) ← eval e0
  if ← over then logInfo m!"{x.getId} is not yet the value"
  let ty ← instantiateMVars (← inferType e)
  let n := (← getCurrNamespace) ++ x.getId
  addDecl <| .defnDecl { name := n, levelParams := .nil, type := ty, value := v, hints := .abbrev, safety := .safe }
  enableRealizationsForConst n
  let p ← match p with
    | some p => pure p
    | none => mkEqRefl e
  addDecl <| .thmDecl { name := n.appendAfter "_eq", levelParams := .nil, type := ← mkEq e (mkConst n), value := ← instantiateMVars p }

end EvalSteps
