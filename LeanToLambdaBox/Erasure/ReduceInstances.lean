import Lean.Meta
import LeanToLambdaBox.Erasure.Collect
import LeanToLambdaBox.Erasure

/-!
# Instance projections reduced before erasure, checked by the kernel

`#erase` erases the bodies of the program's definitions as they are in the environment. In those
bodies, arithmetic and literals go through type classes: `a + b` on `Nat` is
`HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a b` and `3` is `OfNat.ofNat Nat 3 (instOfNatNat 3)`.
Erased, every such occurrence builds the instance records at run time and calls their fields
through closures.

`reducedValues` computes new values for the definitions, and `EnvView.withValues` is the view of the
environment with these values: it answers `find?` with the declarations of the elaboration environment
in which the value of each definition reachable from the entry is replaced by the value in which
every application of a class projection to an instance that reduces to a constructor (with
`.instances` transparency) is replaced by the field (Lean's `Meta.unfoldProjInst?`, the reduction that
`simp` and `dsimp` perform on instances), followed by β. `HAdd.hAdd Nat Nat Nat (instHAdd Nat
instAddNat) a b` becomes `Nat.add a b`, and `OfNat.ofNat Nat 3 (instOfNatNat 3)` the literal `3`.

The eraser is not changed: it erases the environment the view describes. A new value replaces the
old one only if the kernel accepts the declaration `value = value' := rfl` (added to a copy of the
environment that is then dropped, synchronously; `unsafe` if the value mentions an unsafe constant, as the
`_unsafe_rec` pre-definitions do). So the view describes an environment in which each body is
replaced by one of the same type that the kernel has checked to be definitionally equal to it.
Otherwise the body is kept.

Enabled by `set_option erase.reduceInstances true`; off by default.
-/

open Lean Meta

namespace Erasure

register_option erase.reduceInstances : Bool := {
  defValue := false
  descr := "#erase: reduce class projections of instances in the bodies of the program's \
    definitions before erasure, each new body checked by the kernel to be definitionally equal \
    to the old one (BERASE)"
}

register_option erase.ifsAsCases : Bool := {
  defValue := false
  descr := "#erase, with erase.reduceInstances: also rewrite `if c then t else e` to \
    `Bool.casesOn (decide c) e t` (`ite_eq_casesOn`), the new body checked by the kernel with the \
    proof that `simp` builds (BERASE)"
}

register_option erase.unfoldMatchers : Bool := {
  defValue := false
  descr := "#erase, with erase.reduceInstances: also unfold the applications of matchers and β-reduce their alternatives into the branches (BERASE)"
}

/-- `e` with every class projection applied to an instance that reduces to a constructor replaced
by the field, then β-reduced (`Meta.unfoldProjInst?`), bottom-up, until nothing changes. With
`matchers`, also every saturated application of a matcher is unfolded (δ) and β-reduced, so that
its alternatives are substituted into the branches of its `casesOn` tree instead of being bound
once and called from each branch. -/
def reduceInstProjs (e : Expr) (matchers := false) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    if matchers && e.isHeadBetaTarget then return .visit e.headBeta
    match ← unfoldProjInst? e with
    | some e' => return .visit e'.headBeta
    | none =>
    if matchers then
      if let .const f us := e.getAppFn then
        if let some info ← getMatcherInfo? f then
          if e.getAppNumArgs ≥ info.arity then
            if let some (.defnInfo d) := (← getEnv).find? f then
              let v := d.value.instantiateLevelParams d.levelParams us
              return .visit (mkAppN v e.getAppArgs).headBeta
    return .done e)

/-- `if c then t else e` as a `Bool.casesOn` on `decide c`. `ite` unfolds to `dite`, which in
Lean 4.35 is `Bool.casesOn (motive := fun b => Bool.Reflects b c → α) (decide c) (fun _ => e)
(fun _ => t) Decidable.reflects_decide`: erased, the case returns a closure that is then applied to
the erased proof, so every `if` allocates a closure. The right-hand side has no such argument.
The two sides are equal but not definitionally equal (the scrutinee is stuck). -/
theorem ite_eq_casesOn {α : Sort u} (c : Prop) [h : Decidable c] (t e : α) :
    ite c t e = Bool.casesOn (motive := fun _ => α) (decide c) e t := by
  by_cases hc : c <;> simp [hc]

/-- `v` rewritten (with `ifs`, by `simp only [ite_eq_casesOn]` first; then `reduceInstProjs`),
if that changes it and the kernel accepts the declaration
`∀ fs, @Eq T v[fs] v'[fs] := fun fs => p[fs]` for `v : T`, where `p` is `rfl` or the proof that
`simp` builds, and `fs` are variables that replace the constants `recs` (the declarations of `v`'s
mutual block, to which a recursive body refers: the kernel does not compare two bodies that call an
unsafe recursive definition without unfolding it again and again). The declaration is checked
synchronously (`addDecl` checks definitions in a separate task) in a copy of the environment that is
dropped; `unsafe` if the abstracted values still mention an unsafe constant. -/
def rewriteChecked (lps : List Name) (recs : List (Name × Expr)) (v : Expr) (n : Name)
    (matchers ifs : Bool) : MetaM (Option Expr ⊕ Unit) := do
  try
    let go (fs : Array Expr) : MetaM (Option Expr ⊕ Unit) := do
      let rs := recs.map (·.1)
      let consts := rs.map fun r => (v.find? (·.isConstOf r)).getD (mkConst r (lps.map mkLevelParam))
      let sub (e : Expr) : Expr := e.replace fun x => match x with
        | .const c _ => (rs.zip fs.toList).findSome? fun (r, f) => if r == c then some f else none
        | _ => none
      let a := sub v
      -- `simp` first: it folds raw literals back into `OfNat.ofNat`, which `reduceInstProjs`
      -- then reduces again. The proof is about the result of `simp`; the kernel accepts it for
      -- `a = b` since `b` is definitionally equal to that result.
      let (s, pf) ← if ifs then do
          let ctx ← Simp.mkContext
            (config := { zeta := false, beta := true, eta := false, proj := false, iota := false,
                         decide := false, arith := false, autoUnfold := false, etaStruct := .none })
            (simpTheorems := #[← ({} : SimpTheorems).addConst ``ite_eq_casesOn])
            (congrTheorems := ← getSimpCongrTheorems)
          let (r, _) ← simp a ctx
          pure (r.expr, ← match r.proof? with | some p => pure p | none => mkEqRefl a)
        else pure (a, ← mkEqRefl a)
      let b ← reduceInstProjs s matchers
      if b == a then return .inl none
      let ty ← mkForallFVars fs (← mkEq a b)
      let pf ← mkLambdaFVars fs pf
      let env ← getEnv
      let usesUnsafe (e : Expr) := e.getUsedConstants.any fun c => (env.find? c).any (·.isUnsafe)
      let decl := Declaration.defnDecl {
        name := `_berase_check ++ n, levelParams := lps, type := ty, value := pf, hints := .opaque,
        safety := if usesUnsafe ty || usesUnsafe pf then .unsafe else .safe }
      let ctx ← readThe Core.Context
      match Environment.addDeclCore env ctx.maxHeartbeats.toUSize ctx.maxRecDepth.toUSize decl none with
      | .ok _ => return .inl (some (b.replaceFVars fs consts.toArray))
      | .error _ => return .inr ()
    let rec loop (i : Nat) (fs : Array Expr) : MetaM (Option Expr ⊕ Unit) := do
      if h : i < recs.length then
        let (r, ty) := recs[i]
        withLocalDeclD (`f ++ r) ty fun f => loop (i + 1) (fs.push f)
      else go fs
    termination_by recs.length - i
    loop 0 #[]
  catch _ => return .inr ()

/-- Whether the kernel accepts `∀ fs, @Eq T v[fs] v'[fs] := fun fs => rfl` (as in
`rewriteChecked`). -/
def kernelDefEq (lps : List Name) (recs : List (Name × Expr)) (v v' : Expr) (n : Name) :
    MetaM Bool := do
  try
    let rs := recs.map (·.1)
    let rec loop (i : Nat) (fs : Array Expr) : MetaM Bool := do
      if h : i < recs.length then
        let (r, ty) := recs[i]
        withLocalDeclD (`f ++ r) ty fun f => loop (i + 1) (fs.push f)
      else
        let sub (e : Expr) : Expr := e.replace fun x => match x with
          | .const c _ => (rs.zip fs.toList).findSome? fun (r, f) => if r == c then some f else none
          | _ => none
        let ty ← mkForallFVars fs (← mkEq (sub v) (sub v'))
        let pf ← mkLambdaFVars fs (← mkEqRefl (sub v))
        let env ← getEnv
        let usesUnsafe (e : Expr) := e.getUsedConstants.any fun c => (env.find? c).any (·.isUnsafe)
        let decl := Declaration.defnDecl {
          name := `_berase_check ++ n, levelParams := lps, type := ty, value := pf,
          hints := .opaque, safety := if usesUnsafe ty || usesUnsafe pf then .unsafe else .safe }
        let ctx ← readThe Core.Context
        match Environment.addDeclCore env ctx.maxHeartbeats.toUSize ctx.maxRecDepth.toUSize decl none with
        | .ok _ => return true
        | .error _ => return false
    termination_by recs.length - i
    loop 0 #[]
  catch _ => return false

/-- The constants that `find?` and the pre-definitions read from `e`, closed under the values of
definitions. -/
partial def reachableDefs (env : Environment) (roots : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  let mut out := #[]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let u := Compiler.mkUnsafeRecName n
      if env.contains u then todo := u :: todo
      match env.find? n with
      | some (.defnInfo d) =>
        out := out.push n
        todo := d.value.getUsedConstants.toList ++ todo
      | some (.opaqueInfo o) => todo := o.value.getUsedConstants.toList ++ todo
      | some (.inductInfo iv) => todo := iv.ctors ++ todo
      | _ => pure ()
  return out

/-- The value of each definition reachable from `e` whose instance projections reduce, with the
kernel's check (see the module docstring); the definitions whose check fails are logged. -/
def reducedValues (e : Expr) (matchers ifs := false) :
    MetaM (Std.HashMap Name Expr × Nat × List Name) := do
  let env ← getEnv
  let mut m : Std.HashMap Name Expr := {}
  let mut failed : List Name := []
  let names := reachableDefs env e.getUsedConstants
  for n in names do
    let some (.defnInfo d) := env.find? n | continue
    let recs := d.all.filterMap fun r => match env.find? r with
      | some ci => if d.value.getUsedConstants.contains r then some (r, ci.type) else none
      | none => none
    match ← rewriteChecked d.levelParams recs d.value n matchers ifs with
    | .inl (some v') => m := m.insert n v'
    | .inl none => pure ()
    | .inr () => failed := n :: failed
  return (m, names.size, failed)

/-- The view of `env` in which the definitions of `m` have the values of `m`. -/
def EnvView.withValues (env : Environment) (m : Std.HashMap Name Expr) : EnvView :=
  { EnvView.ofEnvironment env with
    find? := fun n => match env.find? n, m.get? n with
      | some (.defnInfo d), some v => some (.defnInfo { d with value := v })
      | ci, _ => ci }

end Erasure
