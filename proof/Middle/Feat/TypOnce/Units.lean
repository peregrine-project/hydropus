import MetaleanExt.Compat.OldSet.SetSemantics.Soundness
import Middle.FrontProg.Closed.FrontCheck

/-!
# The check of one compiled pre-definition

`preAt k tk g s ci P₀` reads a model `g : GEnv Q` of a program `Q` and checks the pre-definition that the eraser
uses for the declaration `ci` of the source `s : FrontSrc`: its constants are `ci` itself or declared in `P₀`, and
it has the type of `ci` in the model. A declaration without a pre-definition passes the check.

The tactic `kernel_rfl` closes an equation by reflexivity and leaves the comparison to the kernel.

Counterpart: none.
-/

open Lean Erasure EraseProof Metalean
open Middle.FrontProg.Closed EraseProof.ProgModel EraseProof.ProgModel.Gen
  EraseProof.ProgModel.SlowF

namespace Middle.Feat.TypOnce

variable {Q : List ConstantInfo}

/-! ## The compiled pre-definitions -/

/-- The check of the compiled pre-definition of one declaration, `P₀` being the older ones. -/
def preAt (k tk : Nat) (g : GEnv Q) (s : FrontSrc) (ci : ConstantInfo) (P₀ : List ConstantInfo) : Bool :=
  match preDef? s.view s.cfg ci with
  | none => true
  | some pre =>
    constsInB (fun c => c == ci.name || (findDecl P₀ c).isSome) pre &&
      constAtB ci.name (ci.levelParams.map .param) pre &&
      match trAny g.E g.B g.hwf k tk ci.levelParams pre, trAny g.E g.B g.hwf k tk ci.levelParams ci.type with
      | some p, some T => (checkTypedP (EraseProof.ProgModel.SlowW.recSel k) g.hwf ctxWF_nil p.1 T.1).toBool
      | _, _ => false

/-! ## A tactic for equations decided by the kernel -/

open Lean.Meta Lean.Elab.Tactic in
/-- Closes `a = b` with `Eq.refl a` and leaves the comparison to the kernel (lists of declarations have no
decidable equality, and the elaborator's comparison is slow on them). -/
elab "kernel_rfl" : tactic => liftMetaTactic fun g => do
  let some (_, a, _) := (← g.getType').eq? | throwError "kernel_rfl: not an equation"
  g.assign (← mkEqRefl a)
  return List.nil

end Middle.Feat.TypOnce
