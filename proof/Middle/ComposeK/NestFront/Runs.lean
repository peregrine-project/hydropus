import Middle.ComposeK.Iface15.EvalMA
import Middle.ComposeK.NestFront.TreeGen
import Middle.ComposeK.NestFront.Source
import Middle.ComposeK.NestFront.Front

/-!
# Runs of programs with nested types

`compile_correct_nested` has the premise that the program has a value: `SrcEvalMA σ (Takes ds ts) e (.lit n)`. `takes_of_run` gives it from a run of
the evaluator `evalMA`, which the kernel can check. The oracle `takesB` decides `Takes`: at each call of a recursive function the arguments that the
recursion takes apart are constructors or literals.
-/

open Lean Erasure EraseProof EraseProof.Machine
open Middle.ComposeK.Iface15 LcnfProof.Keq EraseProof.Nest EraseProof.ProgModel.Gen

namespace Middle.NestFront

/-- The decision of `Fits`. -/
def fitsB (ds : List ConstantInfo) : STree → List Lean.Expr → Bool
  | .leaf, _ => true
  | .eval, _ => true
  | .stop, _ => false
  | .split i brs, vs => match vs[i]? with
    | some (.lit (.natVal 0)) => fitsB ds (brs 0) vs
    | some (.lit (.natVal (k + 1))) => fitsB ds (brs 1) (vs ++ [.lit (.natVal k)])
    | some v => match v.getAppFn with
      | .const C _ => match findDecl ds C with
        | some (.ctorInfo cv) => decide ((argsOf v).length = cv.numParams + cv.numFields) &&
            fitsB ds (brs cv.cidx) (vs ++ (argsOf v).drop cv.numParams)
        | _ => false
      | _ => false
    | none => false

theorem fitsB_sound {ds : List ConstantInfo} : ∀ {tr : STree} {vs : List Lean.Expr}, fitsB ds tr vs = true → Fits ds tr vs
  | .leaf, _, _ => trivial
  | .eval, _, _ => trivial
  | .stop, _, h => nomatch h
  | .split i brs, vs, h => by
    unfold fitsB at h
    split at h
    · exact ⟨_, ‹_›, .inr (.inl ⟨rfl, fitsB_sound h⟩)⟩
    · exact ⟨_, ‹_›, .inr (.inr ⟨_, rfl, fitsB_sound h⟩)⟩
    · rename_i v _ _ hv
      split at h
      · rename_i C us hfn
        split at h
        · rename_i cv hC
          rw [Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨v, hv, .inl ⟨C, us, argsOf v, cv, by rw [← hfn, mkAppN_argsOf], hC, h.1, fitsB_sound h.2⟩⟩
        · cases h
      · cases h
    · cases h

/-- The oracle that decides `Takes`. -/
def takesB (ds : List ConstantInfo) (ts : Trees) (f : Name) (_us : List Level) (vs : List Lean.Expr) : Bool := match ts f with
  | some (m, tr) => decide (vs.length = m) && fitsB ds tr vs
  | none => false

theorem takesB_ok (σ : EvalEnv) (ds : List ConstantInfo) (ts : Trees) : CRecC σ (takesB ds ts) (Takes ds ts) := by
  intro f us ci pre vs _ h
  unfold takesB at h
  split at h
  · rename_i m tr ht
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨f, us, vs, m, tr, rfl, ht, h.1, fitsB_sound h.2⟩
  · cases h

/-- The run of a source to the number `n`. -/
def runB (s : Middle.FrontProg.Closed.FrontSrc) (ts : List (Name × Nat × LTree)) (fuel n : Nat) : Bool :=
  runsTo (evalMA (envOf s) (takesB (envOf s).decls (treesFn ts)) fuel s.e) n

/-- **A run of the evaluator is the premise of `compile_correct_nested`.** -/
theorem takes_of_run {s : Middle.FrontProg.Closed.FrontSrc} {ts : List (Name × Nat × LTree)} {fuel n : Nat} (h : runB s ts fuel n = true) :
    SrcEvalMA (envOf s) (Takes (envOf s).decls (treesFn ts)) s.e (.lit (.natVal n)) :=
  evalMA_sound _ _ _ (takesB_ok _ _ _) fuel _ _ (runsTo_some h)

/-- The value of the program by the evaluator, if each call of a recursive function fits its tree. -/
def runValue (s : Middle.FrontProg.Closed.FrontSrc) (ts : List (Name × Nat × LTree)) (fuel : Nat) : Option Nat :=
  (evalMA (envOf s) (takesB (envOf s).decls (treesFn ts)) fuel s.e).bind litOf

/-- **Whatever value the evaluator gives, the premise of `compile_correct_nested` holds for it.** For every program and all trees. -/
theorem takes_of_value {s : Middle.FrontProg.Closed.FrontSrc} {ts : List (Name × Nat × LTree)} {fuel n : Nat} (h : runValue s ts fuel = some n) :
    SrcEvalMA (envOf s) (Takes (envOf s).decls (treesFn ts)) s.e (.lit (.natVal n)) := by
  obtain ⟨v, hv, hn⟩ := Option.bind_eq_some_iff.1 h
  rw [litOf_some hn] at hv
  exact evalMA_sound _ _ _ (takesB_ok _ _ _) fuel _ _ hv

/-- A tree has a branch without a claim. Such a tree comes from the run of the program (`Trace.lean`), and says nothing about other calls. -/
def LTree.partialB : LTree → Bool
  | .leaf | .eval => false
  | .stop => true
  | .split _ brs => brs.attach.any fun ⟨t, _⟩ => t.partialB

end Middle.NestFront
