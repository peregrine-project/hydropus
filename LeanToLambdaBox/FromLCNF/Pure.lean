import LeanToLambdaBox.FromLCNF
import LeanToLambdaBox.Erasure.Pure

/-!
# The pure instance of the LCNF translation

`Erasure.FromLCNF.LcnfPureM` runs the translation of `#erase_lcnf` (`addComponent`, `codeTerm`)
without `CoreM`: the environment is given as data (`Erasure.PureCtx`: the list of declarations and
the view), fresh variables come from a counter, and warnings are collected in the state. The
operations of `Erasure.Backend` are those of `Erasure.PureM`, the pure backend of `#erase`.

`eraseLcnfPure` translates a list of components given as data, the input of a correctness theorem;
`componentsOk` checks that the list is closed and ordered (every constant that a component's code
mentions is defined in that component or in an earlier one). The components themselves are computed
by `gatherGraph` and `components` in `CoreM`, which stay outside the pure part.
-/

open Lean
open Lean.Compiler.LCNF

namespace Erasure.FromLCNF

/-- The state of the pure instance: the counter of fresh variables, as in `PureState`, and the
warnings logged so far, oldest first. -/
structure LcnfPureState where
  next : Nat := 0
  warnings : Array String := #[]

/-- The pure instance of the translation's backend. -/
abbrev LcnfPureM := ReaderT PureCtx (StateT LcnfPureState (Except EraseError))

/-- Run an action of `PureM` in `LcnfPureM`, sharing the counter of fresh variables. -/
def liftPure {α : Type} (x : PureM α) : LcnfPureM α := fun pc s =>
  match (x.run pc).run { next := s.next } with
  | .ok (a, ps) => .ok (a, { s with next := ps.next })
  | .error e => .error e

/-- The operations of `Erasure.Backend` at `LcnfPureM`: those of the pure backend `PureM`. -/
instance : Backend LcnfPureM where
  findConst? n := liftPure (Backend.findConst? (m := PureM) n)
  unknownConstant n := liftPure (Backend.unknownConstant (m := PureM) n)
  declInfo? cfg n := liftPure (Backend.declInfo? (m := PureM) cfg n)
  unsafeRecBase? := Backend.unsafeRecBase? (m := PureM)
  freshFVarId := liftPure (Backend.freshFVarId (m := PureM))
  instantiate1 := Backend.instantiate1 (m := PureM)
  isErasable lctx ls e := liftPure (Backend.isErasable (m := PureM) lctx ls e)
  inferType lctx ls e := liftPure (Backend.inferType (m := PureM) lctx ls e)
  whnf lctx ls e := liftPure (Backend.whnf (m := PureM) lctx ls e)
  isPropFormerType e := liftPure (Backend.isPropFormerType (m := PureM) e)
  typeLevel lctx ls e := liftPure (Backend.typeLevel (m := PureM) lctx ls e)
  casesInfo? n := liftPure (Backend.casesInfo? (m := PureM) n)
  ctorArity? n := liftPure (Backend.ctorArity? (m := PureM) n)
  argMask lctx ci := liftPure (Backend.argMask (m := PureM) lctx ci)
  isExtern n := liftPure (Backend.isExtern (m := PureM) n)
  inlineAttr? n := liftPure (Backend.inlineAttr? (m := PureM) n)
  isInstance n := liftPure (Backend.isInstance (m := PureM) n)
  prepare cfg e := liftPure (Backend.prepare (m := PureM) cfg e)
  log s := liftPure (Backend.log (m := PureM) s)
  outOfFuel site := liftPure (Backend.outOfFuel (m := PureM) site)
  error msg := liftPure (Backend.error (m := PureM) msg)
  fail msg := liftPure (Backend.fail (m := PureM) msg)

/-- The inductive type of a name among the declarations; a constant that is not there is
`outOfFragment`, as `unknownConstant` of `PureM`, and one that is not an inductive is `failed`. -/
def LcnfPureM.inductInfo (n : Name) : LcnfPureM InductiveVal := do
  match findConst (← read).decls n with
  | some (.inductInfo iv) => pure iv
  | some _ => throw (.failed s!"'{n}' is not an inductive type")
  | none => throw (.outOfFragment s!"unknown constant {n}")

instance : LcnfBackend LcnfPureM where
  inductInfo := LcnfPureM.inductInfo
  warn s := modify fun st => { st with warnings := st.warnings.push s }

/-- A component given as data: each constant with its LCNF declaration, `none` for a constant
without compiled code (`Node.decl`). -/
abbrev Component := List (Name × Option (Decl .pure))

/-- The code of a declaration, if it has code. -/
def declCode? : Option (Decl .pure) → Option (Code .pure)
  | some { value := .code c, .. } => some c
  | _ => none

/-- The call graph of the components, as `gatherGraph` builds it: a constant with code has the
constants that `codeDeps` finds in it, a constant without code has none. The dependencies are
those of the sign test on `Int` (`intCtors := false`); under `ErasureConfig.intCtors` they may
name constants that are not components, which the translation reads only in its test of
recursion (a component's dependency on itself). -/
def graphOf (machine : Bool) (find? : Name → Option ConstantInfo) (comps : List Component) :
    Std.HashMap Name Node :=
  Std.HashMap.ofList <| comps.flatten.map fun (n, d?) =>
    match d?, declCode? d? with
    | some d, some c => (n, { decl := some d, deps := (codeDeps machine find? false c {}).toArray })
    | _, _ => (n, { decl := none, deps := #[] })

/-- Every constant that the code of a component mentions (`codeDeps`) is a constant of that
component or of an earlier one. Constructors are not dependencies: `register_inductive` adds them
with their inductive. -/
def componentsOk (machine : Bool) (find? : Name → Option ConstantInfo) :
    List Component → Bool :=
  go []
where
  go (seen : List Name) : List Component → Bool
    | [] => true
    | comp :: rest =>
      let scope := seen ++ comp.map (·.1)
      comp.all (fun (_, d?) => match declCode? d? with
        | some c => (codeDeps machine find? false c {}).toArray.all scope.contains
        | none => true) && go scope rest

/-- The translation of `#erase_lcnf` (`eraseDecl`) at the pure instance: the components, in order,
then the constant `root`. The result is the λ□ program and the warnings. -/
def eraseLcnfPure (pc : PureCtx) (cfg : ErasureConfig) (phase : Phase) (comps : List Component)
    (root : Name) : Except EraseError (Program × Array String) := do
  let machine := cfg.nat matches .machine
  let g := graphOf machine (findConst pc.decls) comps
  let x : EraseT LcnfPureM LBTerm := do
    for comp in comps do
      addComponent phase g (comp.map (·.1))
    knOf {} root
  let ((t, s), st) ← (((x.run {}).run { «config» := cfg }).run pc).run {}
  pure (.untyped s.gdecls (some t), st.warnings)

/-- The components of a constant, as data, where `fetch` gives the LCNF declaration of a constant. -/
def componentsBy (fetch : Name → CoreM (Option (Decl .pure))) (cfg : ErasureConfig) (name : Name) :
    CoreM (List Component) := do
  let g ← gatherGraphBy fetch (cfg.nat matches .machine) name cfg.intCtors
  return (components g name).map (·.map fun n => (n, g[n]?.bind (·.decl)))

/-- The components that `#erase_lcnf` computes for a constant, as data. -/
def componentsOf (phase : Phase) (cfg : ErasureConfig) (name : Name) : CoreM (List Component) :=
  componentsBy (fetchDecl phase) cfg name

end Erasure.FromLCNF
