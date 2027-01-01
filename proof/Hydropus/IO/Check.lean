import Hydropus.IO.Run
import Middle.Inline.Tag.Link

/-!
# The program of the emitter, and the checks of the main term

* `srcOf`: the λpure program that the counted program follows.
* `isFunB`, `plainB`, `kitOf`: the form of the main term.

**No check speaks of the calls of the driver.** The gate `rcCheckB` compares the whole counted program with the λpure program. So it also covers the
body of a closure that only the driver applies (`Counted.lean`), and the emitted reset and reuse read the number of fields from the header.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink

namespace Hydropus.IO

/-- The λpure program that the gate compares with the counted program: the reached declarations of the program that the emitter gets. -/
def srcOf (ds : Array (Decl .impure)) : List (Decl .impure) :=
  srcD Middle.RouteRR.Rc0.eV LcnfProof.PassB.mainName (Middle.RouteRR.RcR.srcDs ds)

/-! ## The checks of the main term

These two checks speak about the user's source: a command needs them before it says that a text is a function on numbers, or the program of a tree. -/

open Middle.FrontProg.Closed (FrontSrc)

/-- **The main term is a constant of the declared type `Nat → Nat`.** A command names another term by a definition first. -/
def isFunB (s : FrontSrc) : Bool :=
  match s.e.consumeMData with
  | .const c _ => match s.view.find? c with
    | some ci => match ci.type.consumeMData with
      | .forallE _ a b _ => a.consumeMData.isConstOf ``Nat && b.consumeMData.isConstOf ``Nat
      | _ => false
    | none => false
  | _ => false

/-- The head of `e` is no constant, or one that the program declares and that is no inductive type, constructor, `casesOn`, recursor or quotient
constant. -/
def plainAt (σ : EraseProof.EvalEnv) (e : Lean.Expr) : Bool :=
  match e.getAppFn with
  | .const c _ => (σ.casesOn? c).isNone && match EraseProof.findDecl σ.decls c with
    | none | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) | some (.quotInfo _) => false
    | some _ => true
  | _ => true

/-- **The main term is no constructor, `casesOn`, recursor or quotient function**, with or without arguments (`FrontErase.lean`). A premise of the
theorems on the prepared source `u.src`. `Nat.succ` does not pass; a definition with the value `Nat.succ` does. -/
def plainB (s : FrontSrc) : Bool := plainAt (EraseProof.evalEnvOf s.view s.cfg s.P) s.e

/-- The tree `t` of a term that is `kit t`, after unfolding at most `n` definitions at the head. -/
def kitTerm (view : Erasure.EnvView) : Nat → Lean.Expr → Option Lean.Expr
  | 0, _ => none
  | n + 1, e => match e.consumeMData with
    | .app f t => if f.consumeMData.isConstOf ``Hydropus.IO.kit then some t else none
    | .const c _ => match view.find? c with
      | some (.defnInfo d) => kitTerm view n d.value
      | _ => none
    | _ => none

/-- **The tree of the main term**, if it is a `kit t`. -/
def kitOf (s : FrontSrc) : Option Lean.Expr := kitTerm s.view 100 s.e

end Hydropus.IO
