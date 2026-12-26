import Middle.FrontProg.EnvLit.Checkpoint
import Middle.FrontProg.EnvLit.Gen

/-!
# Checkpoint literals of `buildEnv`, printed

* `clitOf g`: the checkpoint literal of a computed `GEnv` (its signature, environment, and the
  name table on the names of the program);
* `clitRun k tk f P`: `buildEnv` followed by `clitOf`, for the printer;
* `#clit L := t over Z`: the definition `L : CLit` with the value of `t : Option CLit`, printed
  constructor by constructor as `#env_lit` prints a `Lit` (`Gen.lean`); the kernel checks it when
  it is added, and nothing in a proof depends on the interpreter but the kernel's runs of
  `cMatch` against it.

Counterpart: none.
-/

open Lean Elab Command Meta

namespace Middle.FrontProg.EnvLit

open Metalean EraseProof EraseProof.ProgModel.Gen

/-- **The checkpoint literal of a computed `GEnv`.** -/
def clitOf {P : List ConstantInfo} (g : GEnv P) : CLit :=
  ⟨g.ζ, g.E, (namesOf P).filterMap fun n => (g.B n).map fun b => (n, b)⟩

/-- `buildEnv` followed by `clitOf`. -/
def clitRun (k tk f : Nat) (P : List ConstantInfo) : Option CLit :=
  match buildEnv k tk f P with
  | .ok g => some (clitOf g)
  | .error _ => none

namespace Gen

/-- The term of a checkpoint literal. -/
def clitE (v : CLit) (Z : Lean.Expr) : M Lean.Expr := do
  initSigs v.ζ Z
  let L := sigsLength v.ζ
  let c ← get
  let ζE := c.pre[L]!
  let eE ← envE L v.E
  let mbT := Lean.mkApp (mkConst ``EraseProof.MBinding) ζE
  let pairT := mkApp2 (mkConst ``Prod l00) (mkConst ``Name) mbT
  let mut tab := Lean.mkApp (mkConst ``List.nil l0) pairT
  for (n, b) in v.tab.reverse do
    let bE ← mbindingE L b
    tab := mkApp3 (mkConst ``List.cons l0) pairT
      (mkApp4 (mkConst ``Prod.mk l00) (mkConst ``Name) mbT (toExpr n) bE) tab
  pure (mkApp3 (mkConst ``Middle.FrontProg.EnvLit.CLit.mk) ζE eE tab)

unsafe def evalCLitImpl (e : Lean.Expr) : MetaM (Option CLit) :=
  Meta.evalExpr (Option CLit)
    (Lean.mkApp (mkConst ``Option l0) (mkConst ``Middle.FrontProg.EnvLit.CLit)) e

/-- The interpreter's value of a term of `Option CLit`. -/
@[implemented_by evalCLitImpl]
opaque evalCLit (e : Lean.Expr) : MetaM (Option CLit) := pure none

/-- `#clit L := t over Z`: the definition `L : CLit` with the value of `t : Option CLit`, as a
term whose signature is `Z` (a term of `Sigs` with the value of the literal's signature). -/
syntax (name := clitCmd) "#clit " ident " := " term " over " term : command

@[command_elab clitCmd]
def elabCLit : CommandElab := fun stx => do
  let id := stx[1]
  let t := stx[3]
  let z := stx[5]
  let declName := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let e ← Term.elabTermEnsuringType t
      (Lean.mkApp (mkConst ``Option l0) (mkConst ``Middle.FrontProg.EnvLit.CLit))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let Z ← Term.elabTermEnsuringType z (mkConst ``Metalean.Sigs)
    Term.synthesizeSyntheticMVarsNoPostponing
    let Z ← instantiateMVars Z
    match ← evalCLit e with
    | none => throwError "clit: the term evaluates to `none`"
    | some v =>
      let val ← (clitE v Z).run' {}
      let noLps : List Name := List.nil
      addDecl (Declaration.defnDecl (mkDefinitionValEx declName noLps
        (mkConst ``Middle.FrontProg.EnvLit.CLit) val ReducibilityHints.abbrev
        DefinitionSafety.safe (List.cons declName List.nil)))

end Gen

end Middle.FrontProg.EnvLit
