import EraseProof.Core.Route6.Card4M
import LeanToLambdaBox.Erasure.Route6Test

/-!
# The eraser's copy of route 6's test is the proof side's

`LeanToLambdaBox/Erasure/Route6Test.lean` states route 6's Boolean conditions as eraser code,
with `Erasure.findConst` and `Erasure.peelForallsE` in place of `EraseProof.findDecl` and
`EraseProof.peelForalls`. The equations below identify each function with the proof side's
(`StepsG.recShapeGenInFragment`, `noRecCtorB`, `ctorSortFieldsB` and the functions it calls), so
that the soundness lemmas of `Card4C.lean`, `Card4M.lean` and `Card3V.lean` apply to the eraser's
test once the fragment test calls it. Counterpart: none.
-/

open Lean Erasure EraseProof

namespace Middle.Feat.BrecOn

theorem peelForallsE_eq : ∀ (k : Nat) (e : Lean.Expr), peelForallsE k e = peelForalls k e
  | 0, _ => rfl
  | k + 1, e => by
    rw [peelForallsE, peelForallsE_eq k e, peelForalls, peelForalls,
      Function.iterate_succ_apply']

theorem ctorNumFieldsE_eq : ctorNumFieldsE = ctorNumFields := rfl

theorem recShapeGenE_eq : recShapeGenE = StepsG.recShapeGenInFragment := rfl

theorem noRecCtorE_eq : noRecCtorE = noRecCtorB := rfl

theorem constSpineE?_eq : ∀ e : Lean.Expr, constSpineE? e = constSpine? e
  | .const _ _ => rfl
  | .app f _ => by rw [constSpineE?, constSpine?, constSpineE?_eq f]
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lam .. | .forallE .. | .letE .. | .lit _
  | .mdata .. | .proj .. => rfl

theorem indInhE_eq : indInhE = indInhB := rfl

theorem leanBaseInhE_eq (P : List ConstantInfo) (A : Lean.Expr) :
    leanBaseInhE P A = leanBaseInhB P A := by
  unfold leanBaseInhE leanBaseInhB
  cases A <;> simp only [constSpineE?_eq, indInhE_eq] <;> rfl

theorem ctorNoRecLE_eq : ctorNoRecLE = ctorNoRecLB := rfl

theorem ctorNoRecLME_eq : ctorNoRecLME = ctorNoRecLMB := rfl

theorem piTargetE_eq : ∀ A : Lean.Expr, piTargetE A = piTarget A
  | .forallE _ _ b _ => by rw [piTargetE, piTarget, piTargetE_eq b]
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lam .. | .app .. | .const .. | .letE .. | .lit _
  | .mdata .. | .proj .. => rfl

theorem paramFieldE_eq : paramFieldE = paramFieldB := rfl

theorem nestedInhE_eq (P : List ConstantInfo) (rec : Lean.Expr → Bool) (A : Lean.Expr) :
    nestedInhE P rec A = nestedInhB P rec A := by
  unfold nestedInhE nestedInhB
  simp only [constSpineE?_eq, peelForallsE_eq, ctorNoRecLE_eq, ctorNoRecLME_eq, paramFieldE_eq]
  rfl

theorem abbrInhE_eq : abbrInhE = abbrInhB := rfl

theorem leanFieldInhE_eq (P : List ConstantInfo) :
    ∀ (fuel : Nat) (A : Lean.Expr), leanFieldInhE P fuel A = leanFieldInhB P fuel A
  | 0, A => by rw [leanFieldInhE, leanFieldInhB, piTargetE_eq, leanBaseInhE_eq]
  | fuel + 1, A => by
    rw [leanFieldInhE, leanFieldInhB, piTargetE_eq, leanBaseInhE_eq, nestedInhE_eq]
    have h : leanFieldInhE P fuel = leanFieldInhB P fuel := funext (leanFieldInhE_eq P fuel)
    rw [h, abbrInhE_eq]

theorem levelEqE_eq : ∀ a b : Level, levelEqE a b = EraseProof.SpineKI.levelEqB a b
  | .zero, .zero | .zero, .succ _ | .zero, .max .. | .zero, .imax .. | .zero, .param _
  | .zero, .mvar _ => rfl
  | .succ a, .succ b => by rw [levelEqE, EraseProof.SpineKI.levelEqB, levelEqE_eq a b]
  | .max a b, .max c d => by
    rw [levelEqE, EraseProof.SpineKI.levelEqB, levelEqE_eq a c, levelEqE_eq b d]
  | .imax a b, .imax c d => by
    rw [levelEqE, EraseProof.SpineKI.levelEqB, levelEqE_eq a c, levelEqE_eq b d]
  | .param _, .param _ | .mvar _, .mvar _ => rfl
  | .succ _, .zero | .succ _, .max .. | .succ _, .imax .. | .succ _, .param _ | .succ _, .mvar _
  | .max .., .zero | .max .., .succ _ | .max .., .imax .. | .max .., .param _ | .max .., .mvar _
  | .imax .., .zero | .imax .., .succ _ | .imax .., .max .. | .imax .., .param _
  | .imax .., .mvar _ | .param _, .zero | .param _, .succ _ | .param _, .max .. | .param _, .imax ..
  | .param _, .mvar _ | .mvar _, .zero | .mvar _, .succ _ | .mvar _, .max .. | .mvar _, .imax ..
  | .mvar _, .param _ => rfl

theorem paramSortE_eq (cv : ConstructorVal) (A : Lean.Expr) :
    paramSortE cv A = paramSortB cv A := by
  unfold paramSortE paramSortB
  cases A with
  | sort u =>
    refine congrArg ((List.range cv.numParams).any) (funext fun q => ?_)
    rw [peelForallsE_eq]
    cases peelForalls q cv.type with
    | none => rfl
    | some e =>
      cases e with
      | forallE n t b bi => cases t <;> first | rfl | exact levelEqE_eq _ _
      | _ => rfl
  | _ => rfl

theorem sortFieldE_eq (P : List ConstantInfo) (cv : ConstructorVal) (f : Nat) :
    sortFieldE P cv f = sortFieldB P cv f := by
  unfold sortFieldE sortFieldB
  rw [peelForallsE_eq]
  cases peelForalls (cv.numParams + f) cv.type with
  | none => rfl
  | some e => cases e <;> simp only [leanFieldInhE_eq, paramSortE_eq]

theorem ctorSortE_eq (P : List ConstantInfo) (cv : ConstructorVal) (mi : RecMinor) :
    ctorSortE P cv mi = ctorSortB P cv mi := by
  unfold ctorSortE ctorSortB
  simp only [sortFieldE_eq]

/-- **The eraser's `ctorSortFieldsE` is the decision `ctorSortFieldsB`** of `Card4C.lean`, whose
soundness is `ctorSortFieldsB_sound`. -/
theorem ctorSortFieldsE_eq (P : List ConstantInfo) (rv : RecursorVal) (ivs : List InductiveVal)
    (cvs : List ConstructorVal) : ctorSortFieldsE P rv ivs cvs = ctorSortFieldsB P rv ivs cvs := by
  unfold ctorSortFieldsE ctorSortFieldsB
  simp only [ctorSortE_eq]
  rfl

end Middle.Feat.BrecOn
