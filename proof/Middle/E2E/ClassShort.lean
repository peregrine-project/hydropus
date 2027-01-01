import Lean

/-!
# Short proofs of the unfolding equations, for the class test

The class test checks the declarations of the program again, with the theorems `f.eq_def` that it needs for recursive functions. Lean proves these by
rewriting: a proof repeats the body of `f` many times, and most of the time of the test goes there. `shortEqns` replaces the proof by one that makes the
cases of the arguments and computes, where there is one. The theorems on the class hold for every view, so nothing about this function is assumed: the test
checks the new proofs. A theorem without a short proof keeps the one of Lean.
-/

set_option autoImplicit false

namespace KleeneReal
open Lean Meta Elab Term

/-- A proof of `eq : f a .. = r`. If `f a ..` unfolds to `Nat.brecOn (n + 1) F ..`, the step of `brecOn` is stated for a variable in place of `F`: a checker
that unfolds the newest definition first unfolds the body of `f` otherwise, and compares two copies of it. Else the proof is `Eq.refl`. -/
def brecStep (eq : Lean.Expr) : MetaM Lean.Expr := do
  let some (β, l, _) := eq.eq? | throwError "no equation"
  let v ← getLevel β
  let refl := mkApp2 (mkConst ``Eq.refl [v]) β l
  let some b ← delta? l | return refl
  let b := b.headBeta
  let (.const ``Nat.brecOn us, bs) := (b.getAppFn, b.getAppArgs) | return refl
  let (M, s, F) := (bs[0]!, bs[1]!, bs[2]!)
  let some n := s.app1? ``Nat.succ | return refl
  let hd := fun F => mkApp3 (mkConst ``Nat.brecOn us) M s F
  let step := fun F => mkApp2 F s (mkApp3 (mkConst ``Nat.brecOn.go us) M n F)
  let α ← inferType (hd F)
  let u ← getLevel α
  let eqA := fun (x y : Lean.Expr) => mkApp3 (mkConst ``Eq [u]) α x y
  let lem ← withLocalDeclD `F (← inferType F) fun F => do
    return Lean.Expr.app (.lam `h (← mkForallFVars #[F] (eqA (hd F) (step F))) (.bvar 0) .default)
      (← mkLambdaFVars #[F] (mkApp2 (mkConst ``Eq.refl [u]) α (step F)))
  let mot ← withLocalDeclD `z α fun z => withLocalDeclD `h (eqA (hd F) z) fun h =>
    mkLambdaFVars #[z, h] (mkApp3 (mkConst ``Eq [v]) β l (mkAppN z bs[3:].toArray))
  return mkAppN (mkConst ``Eq.rec [.zero, u]) #[α, hd F, mot, refl, step F, .app lem F]

/-- A proof of the equation `ty` by the cases of its first argument, with `brecStep` for each case. If the right side is still a match after that, the next
argument is split too; `k` arguments may be split. -/
partial def brecEqn (k : Nat) (ty : Lean.Expr) : MetaM Lean.Expr := forallBoundedTelescope ty (some 1) fun as body => do
  let some a := as[0]? | throwError "no argument"
  let A ← whnf (← inferType a)
  let (.const T us, ps) := (A.getAppFn, A.getAppArgs) | throwError "no cases"
  let cs ← (← getConstInfoInduct T).ctors.mapM fun c => do
    let c := mkAppN (mkConst c us) ps
    forallTelescope (← inferType c) fun ys _ => do
      let t := body.replaceFVar a (mkAppN c ys)
      let stuck ← forallTelescope t fun xs eq => return xs.size > 0 && (← matchMatcherApp? (← whnfCore eq.appArg!)).isSome
      mkLambdaFVars ys (← if stuck && k > 1 then brecEqn (k - 1) t else forallTelescope t fun xs eq => do mkLambdaFVars xs (← brecStep eq))
  mkLambdaFVars as (mkAppN (mkConst (T ++ `casesOn) (.zero :: us)) (ps ++ #[← mkLambdaFVars as body, a] ++ cs.toArray))

/-- `brecEqn`, if Lean's kernel accepts it. It is a direct term: the proof that the tactic `cases` makes has casts in it, so that a checker compares the two
sides several times. Its names also depend on the module where it is made, and those of `brecEqn` do not. -/
def directEqn? (ty : Lean.Expr) : MetaM (Option Lean.Expr) := do
  try
    let p ← instantiateMVars (← brecEqn 2 ty)
    let .ok t := Kernel.check (← getEnv) {} p | return none
    return if (Kernel.isDefEq (← getEnv) {} t ty).toOption == some true then some p else none
  catch _ => return none

/-- A proof of the equation `ty` by the cases of at most two of the first three arguments, with `casesOn` in place of the names that only the tactic uses. -/
def shortEqn? (ty : Lean.Expr) : TermElabM (Option Lean.Expr) := do
  let tac ← `(tactic| first
    | (intro a; cases a <;> intros <;> rfl) | (intro a b;cases a <;> cases b <;> rfl) | (intro _ b; cases b <;> rfl)
    | (intro a _ c; cases a <;> cases c <;> rfl) | (intro a b _; cases a <;> cases b <;> rfl))
  try
    let g ← mkFreshExprMVar ty
    unless (← Tactic.run g.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))).isEmpty do return none
    return some <| (← instantiateMVars g).replace fun
      | .const ``Nat.casesAuxOn us => some (.const ``Nat.casesOn us)
      | _ => none
  catch _ => return none

/-- **The declarations `find?` with short proofs of the equations** among the names `ns`. A proof may use only the constants in `ns`. -/
def shortEqns (find? : Name → Option ConstantInfo) (ns : List Name) : TermElabM (Name → Option ConstantInfo) := do
  let known : NameSet := ns.foldl (·.insert ·) {}
  let mut new : NameMap ConstantInfo := {}
  for n in ns do
    if let (.str _ "eq_def", some (.thmInfo d)) := (n, find? n) then
      if let some p ← (do if let some p ← directEqn? d.type then return some p else shortEqn? d.type) then
        if p.getUsedConstants.all known.contains then new := new.insert n (.thmInfo { d with value := p })
  return fun n => (new.find? n).orElse fun _ => find? n

end KleeneReal
