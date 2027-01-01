import Hydropus.IO.CodePairWord
import Hydropus.IO.CodeWordData

/-!
# Instances of `code_of_runs_pair`: the data of `twice` at `addTwo`

`twice g n = g (g n)`, so `twice addTwo n` is `n + 4`.

`#io_pair x := c` adds the source of the selector `c` (`x.source`, `x.new`, `x.main`) and the declarations of the model (`x.model`) as data. Compiled code
runs the checks `inClassPair`, `emit` and `o.whole`, so that a refusal has a message. The kernel makes the check of the class again in
`CodePairEnv*.lean`.
-/

open Lean Elab Command EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Hydropus.IO.Instance

/-- The type of a selector. -/
@[reducible] def Sel : Nat → Type
  | 0 => (Nat → Nat) → Nat → Nat
  | _ + 1 => Nat → Nat

/-- `F` at 0 and `h` at 1. -/
def select (F : (Nat → Nat) → Nat → Nat) (h : Nat → Nat) : (i : Nat) → Sel i
  | 0 => F
  | _ + 1 => h

def twice (g : Nat → Nat) (n : Nat) : Nat := g (g n)

def twiceTwo : (i : Nat) → Sel i := select twice addTwo

/-- The premises that the kernel does not evaluate, at the default options with `io`. -/
def outPairB (s : FrontSrc) : Bool :=
  match kernelPure ({} : Config).route.box s with
  | .ok ds => (match emit { io := .function } ds with | .ok o => o.whole | .error _ => false)
  | .error _ => false

/-- The names whose declarations are stored: those of `addSource`, and `more`. -/
def storedNames (u : Middle.Inline.Hyd.Prep.UserSource) (more : List Name) : List Name := (viewNames u.user ++ viewNames u.src ++ more).eraseDups

/-- The `@[extern]` names and the inline attributes of the names `all`. -/
def storedAttrs (env : Environment) (s : FrontSrc) (all : List Name) : List Name × List (Name × Compiler.InlineAttributeKind) :=
  (all.filter s.view.isExtern, all.filterMap fun m => (Compiler.getInlineAttribute? env m).map (m, ·))

/-- The new values of `u` as a list. -/
def storedNew (u : Middle.Inline.Hyd.Prep.UserSource) : List (Name × Lean.Expr) := u.changed.filterMap fun n => (u.new n).map (n, ·)

/-- The source that the stored data give, for the checks by compiled code. -/
def storedOf (env : Environment) (u : Middle.Inline.Hyd.Prep.UserSource) (more : List Name) : Middle.Inline.Hyd.Prep.UserSource :=
  let all := storedNames u more
  let (ext, inl) := storedAttrs env u.user all
  userOf (Hydropus.source u.user.names (viewOf (all.filterMap u.user.view.find?) ext inl) u.user.e) (storedNew u) u.main

/-- `addSource` with the declarations of the names `more`. The class of a recursive function `f` reads the theorem `f.eq_def`, which the term does not
reach, so `addSource` does not store it. -/
def addSourceWith (name : Name) (u : Middle.Inline.Hyd.Prep.UserSource) (more : List Name) : CoreM Unit := do
  let s := u.user
  let add (suffix type : Name) (value : Lean.Expr) := Steps.addData (name ++ suffix) (mkConst type) value
  let addList {α : Type} [ToExpr α] (suffix : Name) (l : List α) := Steps.addData (name ++ suffix) (toTypeExpr (List α)) (toExpr l)
  discard <| addList `new (storedNew u)
  discard <| add `main ``Lean.Expr (toExpr u.main)
  let all := storedNames u more
  let (ext, inl) := storedAttrs (← getEnv) s all
  let names ← addList `names s.names
  let decls ← Steps.addData (name ++ `decls) Steps.declsTy <| Steps.declsE <| all.filterMap fun n => (s.view.find? n).map toExpr
  let ext ← addList `ext ext
  let inl ← addList `inl inl
  let term ← add `term ``Lean.Expr (toExpr s.e)
  let view ← add `view ``Erasure.EnvView (mkApp3 (mkConst ``viewOf) decls ext inl)
  discard <| add `source ``FrontSrc (mkApp3 (mkConst ``Hydropus.source) names view term)

open NaturalModel.E4.Gen.Mach GenMachTest in
/-- `#io_pair x := c` adds the source and the declarations of the model for the selector `c` as data. An error if a check refuses them. The checks are on the
source that the data give, since a declaration that is not stored can make a difference. -/
elab "#io_pair " x:ident " := " c:ident : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  -- the unfolding equations have to be in the environment before the view is taken
  discard <| liftTermElabM <| progM cn cfgM
  let u ← liftCoreM <| (sourceOf {} (mkConst cn)).run'
  unless u.repl.isNone do throwErrorAt c "the source has replacements"
  let v := classView (Erasure.EnvView.ofEnvironment (← getEnv)) u.toUserSource.src
  let D := (classNames v u.toUserSource.src.cfg u.toUserSource.src.e).filterMap v.find?
  let more := modelNames D
  let s := (storedOf (← getEnv) u.toUserSource more).src
  unless outPairB s do throwErrorAt c "no module"
  if let .error m := acceptPairM (opsChk (opsKB 300)) 300 (classP (modelView D) (modelNames D)) s.view s.cfg s.e then
    throwErrorAt c "the class refuses: {m}"
  let n := (← getCurrNamespace) ++ x.getId
  liftCoreM <| addSourceWith n u.toUserSource more
  liftCoreM <| discard <| Steps.addData (n ++ `model) (toTypeExpr (List ConstantInfo)) (toExpr D)

#io_pair tw := twiceTwo

/-- The source of `twiceTwo`. -/
noncomputable abbrev twU : Middle.Inline.Hyd.Prep.UserSource := userOf tw.source tw.new tw.main

/-- The declarations of the model for `twiceTwo`. -/
noncomputable abbrev twP : List ConstantInfo := NaturalModel.E4.Gen.Mach.classP (modelView tw.model) (modelNames tw.model)

end Hydropus.IO.Instance
