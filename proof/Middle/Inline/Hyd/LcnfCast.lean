import Middle.Inline.Hyd.LcnfNestedGen
import Middle.Inline.Hyd.FindPart

/-!
# Casts have no value

`SrcEval` has rules for the recursors of types without indices only, so a cast along an equation has no value (`LcnfProof.Keq.noValHead_sound`). Where the run of a program is too
long for `hasValue?`, `validate` names the definitions with a cast that a run can reach (`HasValue.partsOf`).
-/

open Lean Meta Erasure EraseProof
open Middle.FrontProg.Closed (FrontSrc)

namespace Middle.Inline.Hyd

/-- The constant is `False.rec`, or its definition ends in it, as those of `False.elim` and `absurd` do. No run comes to it. -/
def endsInFalse (σ : EvalEnv) : Nat → Name → Bool
  | 0, _ => false
  | k + 1, c => c == ``False.rec || match σ.unfold? c with
    | some (_, v) => (bodyHead v).any (endsInFalse σ k)
    | none => false
where
  /-- The head of the body under the λs. -/
  bodyHead : Lean.Expr → Option Name
    | .lam _ _ b _ => bodyHead b
    | e => e.getAppFn.constName?

/-- The application `e` itself has no value: it is one of `Eq.rec`, or of a definition that ends in it (`noValHead_sound`). `SrcEval` has rules for the recursors of types without indices
only. -/
def castAt (σ : EvalEnv) (e : Lean.Expr) : Bool := LcnfProof.Keq.noValHead σ 6 e && !e.getAppFn.constName?.any (endsInFalse σ 6)

/-- A part of `e` that the evaluation can read, so no type of a binder, is such a cast. -/
def hasCast (σ : EvalEnv) (e : Lean.Expr) : Bool := ((findPart? (fun x => if castAt σ x then some () else none) e).run' {}).run.isSome

end Middle.Inline.Hyd
