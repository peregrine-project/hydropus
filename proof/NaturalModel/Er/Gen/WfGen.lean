import NaturalModel.Er.Gen.WfInd

/-!
# The measure of a definition by well-founded recursion, as declarations

`addWf f` adds to the environment, for a definition `f` by well-founded recursion that is not mutual, what the check of the class asks for (`WfM`):
the type, the relation and the measure as functions of the arguments of `f`, the theorem with the induction, and for each recursive call a theorem that the call
is smaller. Everything is read from the value that Lean gave to `f`: `WellFounded.fix hwf F x`, where `F` has the proof at each call. So no tactic runs, and the theorems
are Lean's proofs with another statement.

Nothing here is trusted. The kernel checks the declarations, and `wfInd` and `decOK` check their statements.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.WfGen

open Lean Meta Elab

/-- The names of the declarations for `f`. -/
def nType (f : Name) : Name := .str f "_hydropus_type"
def nRel (f : Name) : Name := .str f "_hydropus_rel"
def nArg (f : Name) : Name := .str f "_hydropus_arg"
def nInd (f : Name) : Name := .str f "_hydropus_ind"
/-- Not `f._hydropus_eq`, which is the name of a theorem `@f = @g` for a replacement (`Middle/Inline/Hyd/Repl.lean`). -/
def nEq (f : Name) : Name := .str f "_hydropus_wf_eq"
def nDec (f : Name) (i : Nat) : Name := .num (.str f "_hydropus_dec") i

/-- A recursive call in the value: the argument of the call, that of the current call, the proof, and the variable that stands for the recursive function. -/
structure Call where
  y : Expr
  t : Expr
  pf : Expr
  fn : Expr

/-- The type `∀ y, R y t → C y` of the recursive function: `t`, for the relation `r`. -/
def recTy? (r : Expr) (T : Expr) : MetaM (Option Expr) := do
  let .forallE _ A b _ ← whnfCore T | return none
  let .forallE _ q _ _ := b | return none
  unless q.isApp && q.appFn!.isApp do return none
  let t := q.appArg!
  if t.hasLooseBVars || q.appFn!.appArg! != .bvar 0 || q.appFn!.appFn!.hasLooseBVars then return none
  unless q.appFn!.appFn!.getAppFn.constName? == r.getAppFn.constName? do return none
  unless ← isDefEq q.appFn!.appFn! r do return none
  let _ := A
  return some t

/-- The recursive calls in a term, with the local context of each. -/
partial def calls (r : Expr) (k : Call → MetaM Unit) (e : Expr) : MetaM Unit := do
  match e with
  | .lam x D b bi => withLocalDecl x bi D fun z => calls r k (b.instantiate1 z)
  | .letE _ _ v b _ => calls r k v; calls r k (b.instantiate1 v)
  | .mdata _ e | .proj _ _ e => calls r k e
  | .app .. =>
    let fn := e.getAppFn
    let as := e.getAppArgs
    if fn.isFVar && as.size ≥ 2 then
      if let some t ← recTy? r (← inferType fn) then k ⟨as[0]!, t, as[1]!, fn⟩
    unless fn.isFVar do calls r k fn
    for a in as do calls r k a
  | _ => return ()

/-- The variables that a term needs, in the order of the context, without `fixed`-independent ones. -/
def varsOf (e : Expr) : MetaM (Array Expr) := do
  let mut s := collectFVars {} (← instantiateMVars e)
  let mut i := 0
  while i < s.fvarIds.size do
    s := collectFVars s (← s.fvarIds[i]!.getType)
    i := i + 1
  return (← sortFVarIds s.fvarIds).map .fvar

/-- **The declarations for `f`.** The result says whether they were made. -/
def addWf (f : Name) : MetaM Bool := do
  if (← getEnv).contains (nInd f) then return true
  let some info := WF.eqnInfoExt.find? (← getEnv) f | return false
  unless info.declNames.size = 1 do return false
  let perm := info.fixedParamPerms.perms[0]!
  let g := info.declNameNonRec
  let some (.defnInfo d) := (← getEnv).find? g | return false
  let some (.defnInfo df) := (← getEnv).find? f | return false
  let lps := df.levelParams
  let us := lps.map Level.param
  let K := perm.size
  forallBoundedTelescope df.type K fun xs _ => do
    let fixed := perm.pickFixed xs
    let val := (d.value.instantiateLevelParams d.levelParams us).beta fixed
    -- `WellFounded.fix hwf F` or `WellFounded.Nat.fix h F`, perhaps below the abstraction of the argument
    let val := val.eta
    let as := val.getAppArgs
    let some (hwf, F) ← (match val.getAppFn, as with
      | .const ``WellFounded.fix _, #[_, _, _, hwf, F] => return some (hwf, F)
      | .const ``WellFounded.Nat.fix _, #[_, _, h, F] => return some (← mkAppOptM ``WellFoundedRelation.wf #[none, some (← mkAppM ``measure #[h])], F)
      | _, _ => return none) | return false
    let A := as[0]!
    let u ← getLevel A
    let packed ← info.argsPacker.pack A 0 (perm.pickVarying xs)
    let decl (n : Name) (thm : Bool) (ty v : Expr) : MetaM Unit := do
      let ty ← instantiateMVars ty
      let v ← instantiateMVars v
      if thm then addDecl (.thmDecl { name := n, levelParams := lps, type := ty, value := v })
      else addDecl (.defnDecl { name := n, levelParams := lps, type := ty, value := v, hints := .abbrev, safety := .safe })
    lambdaBoundedTelescope F 2 fun zs body => do
      let #[x, a] := zs | return false
      let .forallE _ _ (.forallE _ q _ _) _ ← whnfCore (← inferType a) | return false
      unless q.isApp && q.appFn!.isApp && q.appArg! == x do return false
      let r := q.appFn!.appFn!
      decl (nType f) false (← mkForallFVars xs (.sort u)) (← mkLambdaFVars xs A)
      decl (nRel f) false (← mkForallFVars xs (← mkArrow A (← mkArrow A (.sort .zero)))) (← mkLambdaFVars xs r)
      decl (nArg f) false (← mkForallFVars xs A) (← mkLambdaFVars xs packed)
      let c (n : Name) (as : Array Expr) : Expr := mkAppN (.const n us) as
      -- the induction
      let P := mkApp3 (wfW u) (c (nType f) xs) (c (nRel f) xs) (c (nArg f) xs)
      let pf ← withLocalDeclD `P (← mkArrow A (.sort .zero)) fun P => do
        let hT ← withLocalDeclD `x A fun x => do
          let ih ← withLocalDeclD `y A fun y => do mkForallFVars #[y] (← mkArrow (mkApp2 r y x) (.app P y))
          mkForallFVars #[x] (← mkArrow ih (.app P x))
        withLocalDeclD `h hT fun h => withLocalDeclD `x A fun x => do
          mkLambdaFVars #[P, h, x] (mkAppN (.const ``WellFounded.induction (u :: .nil)) #[A, r, hwf, P, x, h])
      decl (nInd f) true (← mkForallFVars xs P) (← mkLambdaFVars xs pf)
      -- the equation, with the `@[macro_inline]` definitions unfolded as the command unfolds them in the value of `f`: a constant that only the
      -- equation mentions, as `dite`, is not known to be older than `f`
      if let some h ← getUnfoldEqnFor? f (nonRec := true) then
        let some h := (← getEnv).find? h | return false
        decl (nEq f) true (Erasure.inlineMacros (Erasure.EnvView.ofEnvironment (← getEnv)) Erasure.macroInlineFuel h.type) (.const h.name us)
      -- the calls
      let n ← IO.mkRef 0
      let unpack (e : Expr) : Option (Array Expr) := (info.argsPacker.unpack e).map fun (_, as) => perm.buildArgs fixed as
      let gf := mkAppN (.const g us) fixed
      -- the recursive function is `g` at the fixed arguments, and `g` at a tuple is `f`
      let toF (e : Expr) : Expr := if g == f then e else e.replace fun s =>
        if s.isApp && s.appFn! == gf then (unpack s.appArg!).map (c f) else none
      -- `f` in a term that is already changed can contain more tuples, so this is repeated to a fixed point
      let rec fix (m : Nat) (e : Expr) : Expr := match m with
        | 0 => e
        | m + 1 => let e' := toF e; if e' == e then e else fix m e'
      calls r (e := body) fun cl => do
        let subst (e : Expr) : MetaM Expr := do
          let fns := (← varsOf e).filterM fun z => do return (← recTy? r (← inferType z)).isSome
          let mut e := e
          for z in ← fns do
            let v ← lambdaBoundedTelescope (← etaExpand z) 2 fun ys _ => mkLambdaFVars ys (.app gf ys[0]!)
            e := e.replaceFVar z v
          return fix 64 (← Core.betaReduce e)
        let some ys := unpack (← subst cl.y) | return ()
        let some ts := unpack (← subst cl.t) | return ()
        let S := mkApp2 (c (nRel f) ts) (c (nArg f) ys) (c (nArg f) ts)
        let pf ← subst cl.pf
        let vs ← varsOf (.app S pf)
        decl (nDec f (← n.get)) true (← mkForallFVars vs S) (← mkLambdaFVars vs pf)
        n.modify (· + 1)
      return true

end NaturalModel.E4.Gen.WfGen
