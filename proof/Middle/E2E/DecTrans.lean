import Middle.E2E.RealRelTestEval

/-!
# From a decidable goal to a test in the class

`closedTests ns ps` gives for each goal `p` a term `q : Bool` and a proof of `p = (q = true)`. The class has no `Decidable` and no `%`, since these bring proofs into the program. So
`if a ≤ b then x else y` becomes a `match` on `Nat.ble a b`, `a % b` becomes `modN a b`, and a number above 100 is written in the base 100. Each function `f`
that the goal calls and that changes gets a copy `f'`, compiled by Lean from the changed unfolding equation, with a theorem `f = f'`. Recursion on a measure in ℕ
becomes recursion on fuel, the measure plus 1 (`addFuel`): the class has no `WellFounded.Nat.fix`, whose proofs are part of the program. Nothing here is trusted:
the kernel checks all proofs.
-/

set_option autoImplicit false

namespace Hydropus.IO.Word.Trans
open Lean Meta Elab KleeneReal.RelTest

theorem le_ble (a b : ℕ) : (a ≤ b) = (Nat.ble a b = true) := by rw [Nat.ble_eq]
theorem lt_ble (a b : ℕ) : (a < b) = (Nat.ble (a + 1) b = true) := by rw [Nat.ble_eq]; rfl
theorem ge_ble (a b : ℕ) : (a ≥ b) = (Nat.ble b a = true) := by rw [Nat.ble_eq]
theorem gt_ble (a b : ℕ) : (a > b) = (Nat.ble (b + 1) a = true) := by rw [Nat.ble_eq]; rfl
theorem eq_beq (a b : ℕ) : (a = b) = (Nat.beq a b = true) := by rw [Nat.beq_eq]
theorem ite_test {α : Sort*} (b : Bool) {i : Decidable (b = true)} (x y : α) : @ite α (b = true) i x y = cond b x y := by cases b <;> simp
theorem decide_test (b : Bool) {i : Decidable (b = true)} : @decide (b = true) i = b := by cases b <;> simp
theorem and_test (a b : Bool) : (a = true ∧ b = true) = (and a b = true) := by simp
theorem or_test (a b : Bool) : (a = true ∨ b = true) = (or a b = true) := by simp
theorem not_test (b : Bool) : (¬ b = true) = (not b = true) := by simp
theorem ne_test (a b : ℕ) : (a ≠ b) = (not (Nat.beq a b) = true) := by rw [ne_eq, eq_beq, not_test]
theorem false_test (b : Bool) : (b = false) = (not b = true) := by simp
theorem beq_nat (a b : ℕ) : (a == b) = Nat.beq a b := by rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]
theorem bne_nat (a b : ℕ) : (a != b) = not (Nat.beq a b) := by rw [bne, beq_nat]
theorem mod_modN (a b : ℕ) : a % b = modN a b := (modN_eq a b).symm
theorem not_cond (b : Bool) : not b = cond b false true := by cases b <;> rfl
theorem and_cond (a b : Bool) : and a b = cond a b false := by cases a <;> rfl
theorem or_cond (a b : Bool) : or a b = cond a true b := by cases a <;> rfl
/-- Lean unfolds `cond` in the body of a recursive `def` and keeps it in the equation. The class wants the same constants in both, and a `match` stays. -/
theorem cond_match {α : Sort*} (b : Bool) (x y : α) : cond b x y = match b with | true => x | false => y := by cases b <;> rfl

/-- **Recursion on a measure is recursion on fuel.** `g k x` is `F` at `x` with `k` nested calls, and any value at `k = 0`. The proofs that the calls are smaller are used
here and are not in `g`. -/
theorem fix_fuel {α : Sort*} {C : α → Sort*} (h : α → ℕ) (F : ∀ x, (∀ y, InvImage (· < ·) h y x → C y) → C x) (g : ℕ → ∀ x, C x)
    (hg : ∀ k x, g (k + 1) x = F x fun y _ => g k y) (x : α) : WellFounded.Nat.fix h F x = g (h x + 1) x := by
  suffices H : ∀ k x, h x < k → WellFounded.Nat.fix h F x = g k x from H _ _ (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
  | succ k ih =>
    intro x hx
    rw [WellFounded.Nat.fix_eq, hg]
    exact congrArg (F x) (funext fun y => funext fun hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx)))

def rules : List Name := [``dite_eq_ite, ``sizeOf_nat, ``cond_match,``not_cond, ``and_cond, ``or_cond, ``le_ble, ``lt_ble, ``ge_ble, ``gt_ble, ``eq_beq, ``ite_test, ``decide_test,
  ``and_test, ``or_test, ``not_test, ``ne_test, ``false_test, ``beq_nat, ``bne_nat, ``mod_modN]

/-- The constants that are as they should be. -/
def kept : List Name := [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pred, ``Nat.ble, ``Nat.beq, ``modN]

/-- The functions that are done: a copy and the theorem, or none if nothing changes. -/
abbrev TrM := StateRefT (NameMap (Option (Name × Name))) TermElabM

/-- Rewrites `e` by the rules and by `f = f'` for the functions that are done. -/
def rewrite (e : Lean.Expr) : TrM Simp.Result := do
  let mut s : SimpTheorems := {}
  for n in rules do s ← s.addConst n
  for (_, r) in (← get) do if let some (_, thm) := r then s ← s.addConst thm
  let conf : Simp.Config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false, ground := false, autoUnfold := false }
  let ctx ← Simp.mkContext conf (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simp e ctx).1

/-- `n` in the base 100. -/
partial def digits (n : ℕ) : Lean.Expr :=
  if n ≤ 100 then mkNatLit n else mkNatAdd (mkNatMul (digits (n / 100)) (mkNatLit 100)) (mkNatLit (n % 100))
/-- `k + 2` for `2 + k`: Lean looks for this form in a recursive call. -/
def back (e : Lean.Expr) : Lean.Expr := match_expr e with
  | HAdd.hAdd _ _ _ _ a b => if a.nat?.isSome && b.nat?.isNone then mkNatAdd b a else e
  | _ => e
/-- The arguments of a recursive call in a compiled function: this is a projection of the values below. -/
def belowArgs? (e : Lean.Expr) : Option (Lean.Expr × Array Lean.Expr) :=
  let (h, as) := (e.getAppFn, e.getAppArgs)
  if h matches .proj ``PProd .. then some (h, as)
  else if (h.isConstOf ``PProd.fst || h.isConstOf ``PProd.snd) && as.size > 3 then some (mkAppN h (as.extract 0 3), as.extract 3 as.size) else none
/-- `e` with its numbers in the base 100, and `2 + k` for `k + 2`: the check of the class unfolds `k + 2`, and with it all that depends on it, at 5 to 9 times the
cost. An argument of a recursive call keeps `k + 2`. The proof has one equation for each change: if the kernel had to compare the two terms, it would evaluate them. -/
partial def small (e : Lean.Expr) : MetaM Simp.Result := do
  let conf : Simp.Config := { zeta := false, zetaDelta := false, iota := false, proj := false, beta := false, eta := false }
  let ctx ← Simp.mkContext conf (congrTheorems := ← getSimpCongrTheorems)
  let pre : Simp.Simproc := fun e => do
    if let some (h, as) := belowArgs? e then if as.size != 0 then
      let mut r : Simp.Result := { expr := h }
      for a in as do
        let ra ← small a
        let b := back ra.expr
        let ra ← if b == ra.expr then pure ra else
          ra.mkEqTrans { expr := b, proof? := some (mkApp2 (mkConst ``Nat.add_comm) ra.expr.appFn!.appArg! ra.expr.appArg!) }
        r ← if (← whnf (← inferType r.expr)).isArrow then Simp.mkCongr r ra else if ra.expr == a then Simp.mkCongrFun r a else
          throwError "compiled_decide: a recursive call with a dependent argument"
      return .done r
    let some n := (if e.isAppOfArity ``OfNat.ofNat 3 && !e.appFn!.appFn!.appArg!.isConstOf ``Nat then none else e.nat? <|> e.rawNatLit?) | return .continue
    if n ≤ 100 then return .done { expr := e }
    let d := digits n
    return .done { expr := d, proof? := some (mkExpectedPropHint (← mkEqRefl e) (← mkEq e d)) }
  let post : Simp.Simproc := fun e => do
    let_expr HAdd.hAdd α _ _ _ a b := e | return .continue
    unless α.isConstOf ``Nat && b.nat?.isSome && a.nat?.isNone do return .continue
    return .done { expr := mkNatAdd b a, proof? := some (mkApp2 (mkConst ``Nat.add_comm) a b) }
  return (← Simp.main e ctx (methods := { pre, post })).1

/-- `e` without annotations: `@&` in the type of `Nat.gcd` leaves one at the type of each number. -/
def plain (e : Lean.Expr) : CoreM Lean.Expr := Core.transform e (pre := fun e => return if let .mdata _ b := e then .visit b else .continue)

/-- A closed value of the type `t`, by at most `k` nested constructors. -/
partial def someValue (k : ℕ) (t : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let t ← whnf t
  let .const T us := t.getAppFn | return none
  if T == ``Nat then return some (mkNatLit 0)
  let .inductInfo iv ← getConstInfo T | return none
  if k == 0 || iv.numIndices != 0 || t.hasFVar then return none
  iv.ctors.findSomeM? fun c => do
    let e := mkAppN (mkConst c us) t.getAppArgs
    forallTelescope (← inferType e) fun xs _ => do
      let vs ← xs.toList.mapM fun x => do someValue (k - 1) (← inferType x)
      return (vs.mapM id).map fun vs => mkAppN e vs.toArray

/-- The variables in the packed argument `t`, each with its place in `z`. -/
partial def places (t z : Lean.Expr) : Option (List (Lean.Expr × Lean.Expr)) :=
  if t.isFVar then some [(t, z)] else match_expr t with
    | PSigma.mk _ _ a b => return (← places a (.proj ``PSigma 0 z)) ++ (← places b (.proj ``PSigma 1 z))
    | _ => none

/-- `e` with β steps and with the cases and projections of packed arguments done. -/
def unpack (e : Lean.Expr) : MetaM Lean.Expr := Meta.transform e (pre := fun e => do
  let e' := e.headBeta
  let e' ← if e'.isAppOf ``PSigma.casesOn || e'.getAppFn matches .proj ``PSigma .. then whnfCore e' else pure e'
  return if e' == e then .continue else .visit e')

/-- For a function `f` by recursion on a measure in ℕ: adds the function `g`, which has one more argument, the fuel, and is structural in it. The result is
`v = fun x .. => g (measure x .. + 1) x ..`, and a proof of `f = v`. The body of `g` is that of the unfolding equation of `f`. Another function is refused with the reason. -/
def addFuel (g f : Name) (d : DefinitionVal) : TermElabM (Lean.Expr × Lean.Expr) := withDeclNameForAuxNaming g do
  let refuse {α : Type} (why : MessageData) : TermElabM α := throwError "compiled_decide: the recursion of `{f}` {why}"
  if d.value.getUsedConstants.any (· matches .str _ "_mutual") then refuse "is mutual"
  let old ← deltaExpand d.value (· == f ++ `_unary)
  forallTelescope d.type fun xs C => do
    let e ← Core.betaReduce (old.beta xs)
    unless e.getAppFn.isConstOf ``WellFounded.Nat.fix do
      refuse (if e.getAppFn.isConstOf ``WellFounded.fix then "is not structural, and not on a measure in ℕ" else "has a form that the tactic does not know")
    let_expr WellFounded.Nat.fix α _ h F t := e | refuse "gives a function"
    if C.hasFVar then refuse m!"has a result type that depends on the arguments: {C}"
    if (places t t).isNone then refuse "has arguments in a form that the tactic does not know"
    let some stop ← someValue 3 C | refuse m!"has the result type {C}, for which the tactic finds no value"
    let nat := mkConst ``Nat
    let gType := .forallE `k nat d.type .default
    -- `r k` at the packed argument `z`
    let at' := fun (r k z : Lean.Expr) => (mkAppN r (#[k] ++ xs)).replace fun x => ((places t z).getD []).lookup x
    -- the right side of the unfolding equation has the recursive calls without their proofs, also below a `match` on the arguments
    let some eqn ← getUnfoldEqnFor? f | refuse "has no unfolding equation"
    let some (_, l, body) := (← instantiateForall (← getConstInfo eqn).type xs).eq? | refuse "has no unfolding equation"
    unless l == mkAppN (mkConst f) xs do refuse "has an unfolding equation in another form"
    let body ← plain body
    let call := fun (r k : Lean.Expr) => body.replace fun e => if e.isConstOf f then some (.app r k) else none
    -- `F z` at the function `g k`
    let atF := fun (k z : Lean.Expr) => do
      let .forallE _ A _ _ ← whnf (← inferType (.app F z)) | refuse "has a form that the tactic does not know"
      return mkApp2 F z (← forallBoundedTelescope A (some 2) fun ys _ => mkLambdaFVars ys (at' (mkConst g) k ys[0]!))
    let value ← withLocalDeclD `r gType fun r => do
      let step ← withLocalDeclD `k nat fun k => mkLambdaFVars #[k] (call r k)
      let v ← withLocalDeclD `n nat fun n => do
        let (n', stop, step) := (← Term.exprToSyntax n, ← Term.exprToSyntax stop, ← Term.exprToSyntax step)
        let m ← Term.withSynthesize <| Term.elabTermEnsuringType (← `(match $n':term with | 0 => $stop | k + 1 => $step k)) C
        mkLambdaFVars (#[n] ++ xs) (← Core.betaReduce (← instantiateMVars m))
      return v.replaceFVar r (mkConst g)
    let noStx := Syntax.missing
    addPreDefinitions (.empty, .empty) #[{ ref := noStx, kind := .def, levelParams := .nil, modifiers := {}, declName := g, binders := noStx, type := gType, value
                                           termination := .none }]
    let G ← withLocalDeclD `k nat fun k => withLocalDeclD `z α fun z => mkLambdaFVars #[k, z] (at' (mkConst g) k z)
    let hg ← withLocalDeclD `k nat fun k => do
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq (call (mkConst g) k) (← unpack (← atF k t)))
      let rest ← Tactic.run m.mvarId! <| Tactic.evalTactic (← `(tactic| first | rfl | (repeat' split) <;> first | rfl | simp_all))
      unless rest.isEmpty do throwError "compiled_decide: no proof that the recursion of `{f}` is one on fuel"
      let h ← instantiateMVars m
      withLocalDeclD `z α fun z => do
        let h := h.replace fun x => ((places t z).getD []).lookup x
        mkLambdaFVars #[k, z] (mkExpectedPropHint h (← mkEq (mkApp2 G (mkNatAdd k (mkNatLit 1)) z).headBeta (← atF k z)))
    let v := mkAppN (mkConst g) (#[mkNatAdd (← unpack (.app h t)) (mkNatLit 1)] ++ xs)
    let p ← mkAppOptM ``fix_fuel #[none, none, some h, some F, some G, some hg, some t]
    let p ← xs.foldrM (fun x p => do mkFunExt (← mkLambdaFVars #[x] p)) (← mkExpectedTypeHint p (← mkEq (mkAppN (mkConst f) xs) v))
    return (← mkLambdaFVars xs v, p)

mutual
/-- Makes the copies of the functions in `e`, and then of `e`. -/
partial def term (ns : Name) (self : Option Name) (e : Lean.Expr) : TrM Simp.Result := do
  let r ← rewrite e
  for c in r.expr.getUsedConstants do if some c != self then func ns c
  let r' ← rewrite r.expr
  let r ← r.mkEqTrans r'
  r.mkEqTrans (← small r.expr)

/-- Makes the copy of the function `f`, if it changes. -/
partial def func (ns f : Name) : TrM Unit := do
  if (← get).contains f || kept.contains f || f.isInternal || (← isMatcher f) || isAuxRecursor (← getEnv) f || isNoConfusion (← getEnv) f then return
  if f == ``WellFounded.fix || f == ``WellFounded.Nat.fix then throwError "compiled_decide: the goal uses a recursion that is not structural"
  let .defnInfo d ← getConstInfo f | return
  if (← isProp d.type) || (← isInstance f) then return
  modify (·.insert f none)
  let isFix := fun (c : Name) => c == ``WellFounded.fix || c == ``WellFounded.Nat.fix || c == f ++ `_unary || c matches .str _ "_mutual"
  if d.value.getUsedConstants.any isFix then
    unless d.levelParams.isEmpty do throwError "compiled_decide: outside the class: `{f}` is polymorphic"
    let (g, f') := (ns ++ f ++ `fuel, ns ++ f)
    let (v, p) ← addFuel g f d
    copy ns g (← getConstInfoDefn g)
    let r ← term ns none v
    addAndCompile <| .defnDecl { d with name := f', value := r.expr, all := .cons f' .nil, hints := .abbrev }
    let thm := f' ++ `same
    addDecl <| .thmDecl { name := thm, levelParams := .nil, type := ← mkEq (mkConst f) (mkConst f'), value := ← mkEqTrans p (← r.getProof) }
    modify (·.insert f (some (f', thm)))
  else copy ns f d

/-- The copy of the function `f` by structural recursion or without recursion. -/
partial def copy (ns f : Name) (d : DefinitionVal) : TrM Unit := do
  let env ← getEnv
  let old ← deltaExpand d.value (fun n => n.isInternal && f.isPrefixOf n && !isMatcherCore env n)
  let old ← plain (← Core.betaReduce old)
  let r ← term ns (some f) old
  let f' := if ns.isPrefixOf f then f ++ `copy else ns ++ f
  -- `f'` for `f`, and in its arguments again `k + 2` for `2 + k`
  let swap := fun (e : Lean.Expr) => Core.transform e (post := fun e => do
    unless e.getAppFn.isConstOf f || (e.isApp && e.getAppFn.isConstOf f') do return .continue
    return .done (mkAppN (mkConst f') (e.getAppArgs.map back)))
  let eqn? ← (← getUnfoldEqnFor? f).mapM fun eqn => do forallTelescope (← getConstInfo eqn).type fun xs eq => do
    let some (_, _, b) := eq.eq? | throwError "compiled_decide: no equation for `{f}`"
    let b ← plain b
    let b' := (← term ns (some f) b).expr
    return (← mkLambdaFVars xs (← swap b'), b' != b)
  if r.expr == old && !eqn?.any (·.2) then return
  unless d.levelParams.isEmpty do throwError "compiled_decide: outside the class: `{f}` is polymorphic"
  match eqn? with
  | some (value, _) =>
    let type := d.type
    let noStx := Syntax.missing
    let pre : PreDefinition := { ref := noStx, kind := .def, levelParams := .nil, modifiers := {}, declName := f', binders := noStx, type, value, termination := .none }
    addPreDefinitions (.empty, .empty) #[pre]
    unless (← getUnfoldEqnFor? f').isSome do throwError "compiled_decide: Lean does not accept the translation of `{f}`"
  | none => addAndCompile <| .defnDecl { d with name := f', value := r.expr, all := .cons f' .nil }
  let thm := f' ++ `same
  addDecl <| .thmDecl { name := thm, levelParams := .nil, type := ← mkEq (mkConst f) (mkConst f'), value := ← r.getProof }
  modify (·.insert f (some (f', thm)))
end

/-- For each `p`: **`q : Bool` and a proof of `p = (q = true)`.** The copies have names below `ns`, and the goals share them. -/
def closedTests (ns : Name) (ps : List Lean.Expr) : TermElabM (List (Lean.Expr × Lean.Expr)) := do
  let go : TrM (List (Lean.Expr × Lean.Expr)) := ps.mapM fun p => do
    if p.hasFVar || p.hasMVar || p.hasLevelParam then throwError "compiled_decide: the goal is not closed{indentExpr p}"
    let r ← term ns none (← plain p)
    let some (_, q, t) := r.expr.eq? | throwError "compiled_decide: no test for the goal{indentExpr r.expr}"
    unless t.isConstOf ``Bool.true do throwError "compiled_decide: no test for the goal{indentExpr r.expr}"
    return (q, ← r.getProof)
  return (← go.run {}).1

end Hydropus.IO.Word.Trans
