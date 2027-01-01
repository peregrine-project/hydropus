import Hydropus.Entry.TotalOne
import Hydropus.Entry.Codec
import Hydropus.ModelView
import NaturalModel.Er.Gen.MachAccTest

/-!
# The premises of `entry_correct_checked` at real programs: the functions of the tests

`TotalOneTestA` to `D` use them, in modules of their own since each one checks the whole typed environment. A build fails if a premise is false, or if a wrong call is
accepted.
-/

set_option autoImplicit false

namespace Hydropus.Entry.TotalOneTest

open Lean Meta Elab Erasure EraseProof NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach GenWalkBuildTest GenMachTest
open Hydropus Hydropus.Entry Hydropus.IO

/-! ## A program with a replaced function -/

def dbl : Nat → Nat | 0 => 0 | n + 1 => dbl n + 2
def dblF : Nat → Nat → Nat | 0, a => a | n + 1, a => dblF n (a + 2)
def dbl2 (n : Nat) : Nat := dblF n 0
theorem dblF_eq : ∀ n a : Nat, dblF n a = dbl n + a
  | 0, a => (Nat.zero_add a).symm
  | n + 1, a => (dblF_eq n (a + 2)).trans ((congrArg (dbl n + ·) (Nat.add_comm a 2)).trans (Nat.add_assoc (dbl n) 2 a).symm)
@[csimp] theorem dbl_eq : @dbl = @dbl2 := funext fun n => (dblF_eq n 0).symm

/-! ## The premises -/

/-- What the theorem speaks about: the source, the written term with the proof of the replacements, the view, and the names of the declarations. -/
structure Data where
  s : Middle.FrontProg.Closed.FrontSrc
  e₀ : Lean.Expr
  pf : Option Lean.Expr
  v : EnvView
  ns : List Name

/-- The proof by computation of the proposition of a call. -/
def reflOf (e₀ : Lean.Expr) (rs : List Nat) : Lean.Expr :=
  .app (.app (.const ``Eq.refl (.cons (.succ .zero) .nil)) (.const ``Out .nil))
    (.app (.app (.app (.const ``Hydropus.IO.run .nil) e₀) (.app e₀ (.lit (.natVal 0)))) (respE rs))

/-- The data for the kit `term`. The unfolding equations are made before the source is read, since its view has to contain them. -/
def dataOfKit (term : Lean.Expr) : TermElabM Data := do
  let name ← mkAuxDeclName `entry
  addDecl <| .defnDecl { name, levelParams := .nil, type := ← inferType term, value := term, hints := .abbrev, safety := .safe }
  discard <| progM name cfgM
  let src := (← sourceOf {} (mkConst name)).src
  let .ok decls := collectDepsMachine src.view src.cfg src.e | throwError "outside the fragment"
  for d in decls do
    if (← getEnv).contains d.name && (preDef? src.view src.cfg d).isSome then discard <| Meta.getUnfoldEqnFor? d.name (nonRec := true)
  let src ← sourceOf {} (mkConst name)
  let s := src.src
  let (e₀, pf) := match src.repl with
    | some (e₀, pf) => (e₀, some pf)
    | none => (s.e, none)
  let v := modelView (classView (EnvView.ofEnvironment (src.replEnv.getD (← getEnv))) s)
  let more := e₀.getUsedConstants.toList ++ (pf.map (·.getUsedConstants.toList)).getD .nil ++ (reflOf e₀ (0 :: .nil)).getUsedConstants.toList ++
    runDefs.map (·.1) ++ runThms.map (·.1) ++ (``Kit :: .nil)
  let ((), (_, order)) := (((classNames v s.cfg s.e).reverse ++ more).forM (visit v)).run ({}, #[])
  return ⟨s, e₀, pf, v, order.toList.reverse⟩

/-- The data for the function `f`. -/
def dataOf (f : Lean.Expr) : TermElabM Data := do
  match ← programOf f with
  | .error m => throwError m
  | .ok c => dataOfKit c.term

/-- A program with input and output: it reads a number, writes the next one, and ends with 7. -/
def next : Hydropus.IO.Tree := .op opGet 0 fun n => .op opPut (n + 1) fun _ => .ret 7

/-- The premises on the program without the class: `boxB`, the compiler and `runEqB`. -/
def checkProgram (D : Data) (replaced : Bool) : TermElabM Unit := do
  let cfg : Hydropus.Config := { io := .function }
  unless D.pf.isSome == replaced do throwError "replaced functions: {D.pf.isSome}"
  unless boxB D.s do throwError "boxB"
  unless runEqB (classP D.v D.ns) do throwError "runEqB"
  match kernelPure cfg.route.box D.s with
  | .error r => throwError "kernelPure: {r}"
  | .ok ds =>
    match emit cfg ds with
    | .error r => throwError "emit: {r}"
    | .ok o => unless o.whole do throwError "whole"

/-- The premise on the class. -/
def checkClass (D : Data) : TermElabM Unit := do
  unless inKit 300 D.ns D.v D.s do throwError "inKit"

/-- **The premise on the run** (`callB`, with the environment built once), at the responses `rs`, for the operations and the result `out`. It has to fail for `bad`, and without
the proof of the replacements. -/
def checkRun (D : Data) (rs rsBad : List Nat) (out bad : List (Nat × Nat) × Option Nat) : TermElabM Unit := do
  let P := classP D.v D.ns
  match buildEnvL 300 P.length P with
  | .error m => throwError "environment: {m}"
  | .ok g =>
    unless (pre? g.E).isSome && eqB g.E g.B && opsChk (opsKB 300) g do throwError "standard environment"
    let known := fun (pf : Option Lean.Expr) (rs : List Nat) (out : List (Nat × Nat) × Option Nat) =>
      knownB g 300 D.e₀ D.s.e pf (reflOf D.e₀ rs) rs out.1 out.2
    unless known D.pf rs out do throwError "the run is not known"
    if known D.pf rsBad bad then throwError "a wrong result is accepted"
    if D.pf.isSome && known none rs out then throwError "the replacement is accepted without a proof"

/-- The premise on the call `a` with the result `r`. It has to fail for the result `bad`. -/
def checkCall (D : Data) (a : Call) (r bad : Option Val) : TermElabM Unit :=
  checkRun D (responses a r) (responses a bad) (operations a r, (result r).2) (operations a bad, (result bad).2)

end Hydropus.Entry.TotalOneTest
