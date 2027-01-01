import LeanToLambdaBox.Erasure.Entry
import NaturalModel.Er.OracleRun
import NaturalModel.Struct3.EmitTLP

/-!
# The runs of the eraser that the certificate speaks of

One emitted body serves all level arguments of a constant, while the relation `ErG` speaks of one zero
pattern of the level arguments. The connection is a computation with the shipped traversal:

* `bodyAt view cfg decls c p`: the traversal erases the declaration `c` with its level parameters
  replaced by `0` or `1` as the pattern `p` says. No other constant is visited (`presetState`). The oracle
  is the strict one (`strictErasable`). The run also returns the constants that stand at the nodes that
  are not erased, with their patterns (`traceBackend`);
* `patterns`: the constants and patterns that a program reaches, if at each of them the body for the
  pattern is the body that the program declares. A structure type at a pattern at which it is a
  proposition is an example where the two bodies differ; then the result is an error with the name.

These functions run the shipped traversal and copy no part of it.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure
open NaturalModel.Struct3.EmitTLP (lbEqB)

/-- A constant with a zero pattern of its level arguments. -/
abbrev At : Type := Name × List Bool

/-- The pure backend with a list of the constants at the visited nodes. -/
abbrev TraceM := StateT (List At) PureM

/-- Whether a level without parameters is `0`. -/
def levelZero : Level → Bool
  | .zero => true
  | .max a b => levelZero a && levelZero b
  | .imax _ b => levelZero b
  | _ => false

/-- The constant at the head of a node. -/
def headAt (e : Expr) : List At :=
  match e.getAppFn with
  | .const c us => [(c, us.map levelZero)]
  | _ => []

/-- **The strict oracle, which also records the constant at the head of each node that is not erased.** -/
def askTrace (ls : List Local) (e : Expr) : TraceM Bool := do
  let pc ← (read : PureM PureCtx)
  match strictErasable ⟨pc.decls⟩ oracleFuel ls e with
  | .ok true => pure true
  | .ok false =>
    modify (headAt e ++ ·)
    pure false
  | .error err => throw err

/-- The pure backend with the strict oracle and the record. All other operations are those of the
shipped pure backend. -/
@[instance_reducible] def traceBackend : Backend TraceM where
  findConst? n := (Backend.findConst? n : PureM _)
  unknownConstant n := (Backend.unknownConstant n : PureM _)
  declInfo? cfg n := (Backend.declInfo? cfg n : PureM _)
  unsafeRecBase? := Backend.unsafeRecBase? (m := PureM)
  freshFVarId := (Backend.freshFVarId : PureM _)
  instantiate1 := Backend.instantiate1 (m := PureM)
  isErasable _ ls e := askTrace ls e
  inferType lctx ls e := (Backend.inferType lctx ls e : PureM _)
  whnf lctx ls e := (Backend.whnf lctx ls e : PureM _)
  isPropFormerType e := (Backend.isPropFormerType e : PureM _)
  typeLevel lctx ls e := (Backend.typeLevel lctx ls e : PureM _)
  casesInfo? n := (Backend.casesInfo? n : PureM _)
  ctorArity? n := (Backend.ctorArity? n : PureM _)
  argMask lctx ci := (Backend.argMask lctx ci : PureM _)
  isExtern n := (Backend.isExtern n : PureM _)
  inlineAttr? n := (Backend.inlineAttr? n : PureM _)
  isInstance n := (Backend.isInstance n : PureM _)
  prepare cfg e := (Backend.prepare cfg e : PureM _)
  log s := (Backend.log s : PureM _)
  outOfFuel s := (Backend.outOfFuel s : PureM _)
  error s := (Backend.error s : PureM _)
  fail s := (throw (.failed s) : PureM _)

/-! ## The declarations at a pattern -/

/-- The level that stands for a pattern: `0`, or `1` for every positive level. -/
def patLevel (b : Bool) : Level := if b then .zero else .succ .zero

/-- An expression with the level parameters `lps` at the pattern `p`. -/
def atPat (lps : List Name) (p : List Bool) (e : Expr) : Expr :=
  e.instantiateLevelParams lps (p.map patLevel)

/-- A definition or opaque constant with its level parameters at the pattern `p`. The names of the
parameters stay, so that a recursive call keeps its number of level arguments. -/
def declAt (p : List Bool) : ConstantInfo → ConstantInfo
  | .defnInfo d => .defnInfo { d with
      type := atPat d.levelParams p d.type
      value := atPat d.levelParams p d.value }
  | .opaqueInfo d => .opaqueInfo { d with
      type := atPat d.levelParams p d.type
      value := atPat d.levelParams p d.value }
  | ci => ci

/-- The declarations with `c` at the pattern `p`. -/
def declsAt (decls : List ConstantInfo) (c : Name) (p : List Bool) : List ConstantInfo :=
  decls.map fun ci => if ci.name == c then declAt p ci else ci

/-- The view with `c` and its compiled pre-definition at the pattern `p`. -/
def viewAt (view : EnvView) (c : Name) (p : List Bool) : EnvView :=
  { view with find? := fun n =>
      if n == c || n == Compiler.mkUnsafeRecName c then (view.find? n).map (declAt p) else view.find? n }

/-- The state in which every constant other than `c` is registered, so that no other constant is visited. -/
def presetState (decls : List ConstantInfo) (c : Name) : ErasureState :=
  { constants := (decls.filter (·.name != c)).foldl (fun s ci => s.insert ci.name (toKername ci.name)) ∅ }

/-- The body that a λ□ environment declares for a name. -/
def bodyOf? (lenv : GlobalDeclarations) (kn : Kername) : Option LBTerm :=
  match lenv.find? (·.1 == kn) with
  | some (_, .constantDecl cb) => cb.cst_body
  | _ => none

/-- **The body of the constant `c` at the zero pattern `p`**, and the constants at its nodes that are not
erased. `none`: the eraser declares `c` without a body. -/
def bodyAt (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (p : List Bool) : Except EraseError (Option LBTerm × List At) := do
  let run := @visitMutual TraceM _ traceBackend travFuel c
  let (((_, s), tr), _) ← ((((run.run (presetState decls c)).run { «config» := cfg }).run []).run
    ⟨declsAt decls c p, viewAt view c p⟩).run {}
  pure (bodyOf? s.gdecls (toKername c), tr)

/-- **The main term**, a term without level parameters, and the constants at its nodes that are not erased. -/
def mainAt (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Expr) :
    Except EraseError (LBTerm × List At) := do
  let run := @visitExpr TraceM _ traceBackend travFuel e
  let (((t, _), tr), _) ← ((((run.run (presetState decls .anonymous)).run { «config» := cfg }).run []).run
    ⟨decls, view⟩).run {}
  pure (t, tr)

/-! ## The patterns that a program reaches -/

/-- Whether the traversal keeps the constant `c` as a constant of λ□. -/
def isKept (decls : List ConstantInfo) (c : Name) : Bool :=
  (casesInfo? decls c).isNone &&
    match findConst decls c with
    | some (.defnInfo _) | some (.opaqueInfo _) | some (.axiomInfo _) => true
    | _ => false

/-- Why a program has no certificate of the general form. -/
inductive NoFit where
  /-- The strict run at the pattern fails. -/
  | stuck (c : At) (err : EraseError)
  /-- The body for the pattern is not the declared body. -/
  | differs (c : At)
  | fuel

/-- Whether two bodies are equal (`lbEqB`). -/
def sameBody : Option LBTerm → Option LBTerm → Bool
  | some a, some b => lbEqB a b
  | none, none => true
  | _, _ => false

/-- Work through the constants `todo`; `done` are those that are checked. -/
def closePatterns (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo)
    (lenv : GlobalDeclarations) : Nat → List At → List At → Except NoFit (List At)
  | _, [], done => .ok done
  | 0, _ :: _, _ => .error .fuel
  | fuel + 1, a :: todo, done =>
    if done.contains a || !isKept decls a.1 then closePatterns view cfg decls lenv fuel todo done
    else match bodyAt view cfg decls a.1 a.2 with
      | .error err => .error (.stuck a err)
      | .ok (b, tr) =>
        if sameBody b (bodyOf? lenv (toKername a.1)) then
          closePatterns view cfg decls lenv fuel (tr.eraseDups ++ todo) (a :: done)
        else .error (.differs a)

/-- **The constants and patterns that the program `e` reaches**, if the declared bodies fit them. -/
def patterns (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Expr)
    (lenv : GlobalDeclarations) (tb : LBTerm) : Except NoFit (List At) :=
  match mainAt view cfg decls e with
  | .error err => .error (.stuck (.anonymous, []) err)
  | .ok (t, tr) =>
    if lbEqB t tb then closePatterns view cfg decls lenv (2 ^ 20) tr.eraseDups List.nil
    else .error (.differs (.anonymous, List.nil))

end NaturalModel.E4.Gen
