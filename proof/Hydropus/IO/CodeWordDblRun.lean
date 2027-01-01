import Hydropus.IO.CodeWordData
import LcnfProof.Init.HOpInv
import Middle.E2E.RealRunsStep

/-!
# The source of `double` computes `x + x` for all `x`

`double x` is `x + x`, and `Nat.add` is defined by recursion on its second argument (`Nat.brecOn`), so the evaluator does not run it with a free number.
**`dbl_at`** is by induction:

* `rec_runs`: `Nat.brecOn` at `k` computes `pre (k + 1)`, the pair of the function `x ↦ x + k` and of the pair for `k - 1`.
* `match_runs`: this function takes `a` to `k` successors of `a`.
* `#add_parts` adds the parts of the definition of `Nat.add` as data, from the declarations of the model.
-/

set_option autoImplicit false

open Lean Elab Command
open KleeneReal (Closed IsNum put ev tail bodyAt)
open EraseProof.AbsFV (LBV)
open LcnfProof.Init.HOpInv (lbv_of_B)

namespace Hydropus.IO.Instance

open NaturalModel.E4.Gen.Mach GenMachTest in
/-- Adds the parts of `Nat.add`, `Nat.add._f`, `Nat.brecOn.go` and `Nat.below`, as they occur in the runs of `double`. -/
elab "#add_parts" : command => liftTermElabM do
  discard <| progM ``double cfgM
  let s := (← (sourceOf {} (mkConst ``double)).run').toUserSource.src
  let v := classView (Erasure.EnvView.ofEnvironment (← getEnv)) s
  let P := classP v (classNames v s.cfg s.e)
  let some f := ev P 9 (mkConst ``Nat.add._f) | throwError "Nat.add._f"
  let .lam _ _ (.lam _ _ (.lam x _ b _) _) _ := f | throwError "Nat.add._f"
  let #[m, _, _, h0, hs, _] := b.getAppArgs | throwError "the match"
  let some (.lam _ _ (.lam _ _ r _) _) := ev P 9 (mkConst ``Nat.add) | throwError "Nat.add"
  let #[mot, _, _, _] := r.getAppArgs | throwError "the recursion"
  let .lam _ _ arr _ := mot | throwError "the motive"
  let us : List Level := .cons (.succ .zero) .nil
  let t : Lean.Expr := .lit (.natVal 3)
  let some g := tail P 60 1 (mkApp3 (.const ``Nat.brecOn.go us) mot t f) | throwError "Nat.brecOn.go"
  let #[gM, gZ, gS, _] := g.getAppArgs | throwError "Nat.brecOn.go"
  let some b := tail P 60 1 (mkApp2 (.const ``Nat.below us) mot t) | throwError "Nat.below"
  let #[bM, bZ, bS, _] := b.getAppArgs | throwError "Nat.below"
  discard <| Steps.addData `Hydropus.IO.Instance.addE.x (mkConst ``Name) (toExpr x)
  for (n, e) in #[(`f, f), (`m, m), (`h0, h0), (`hs, hs), (`mot, mot), (`arr, arr), (`gM, gM), (`gZ, gZ), (`gS, gS), (`bM, bM), (`bZ, bZ), (`bS, bS)] do
    discard <| Steps.addData (`Hydropus.IO.Instance.addE ++ n) (mkConst ``Lean.Expr) (toExpr e)

#add_parts

/-- The declarations of the model for `double`. -/
noncomputable abbrev dblP : List ConstantInfo := NaturalModel.E4.Gen.Mach.classP (modelView dbl.model) (modelNames dbl.model)

/-- The runs of the source for these declarations. -/
abbrev DRuns : Lean.Expr → Lean.Expr → Prop := KleeneReal.Runs dblP

namespace AddE

abbrev l1 : Level := .succ .zero
abbrev lm : Level := .max l1 l1
abbrev nat : Lean.Expr := .const ``Nat .nil
abbrev lit (k : ℕ) : Lean.Expr := .lit (.natVal k)
abbrev suc (e : Lean.Expr) : Lean.Expr := .app (.const ``Nat.succ .nil) e

/-- The number `k` as the recursion passes it. -/
def num : ℕ → Lean.Expr
  | 0 => .const ``Nat.zero .nil
  | k + 1 => suc (lit k)

/-- The value of `Nat.below` at `k`. -/
noncomputable def below :ℕ → Lean.Expr
  | 0 => .const ``PUnit (.cons lm .nil)
  | k + 1 => .app (.app (.const ``PProd (.cons l1 (.cons lm .nil))) addE.arr) (below k)

set_option linter.auxLemma false in
/-- The match of `Nat.add` at `x` and `t`, before the last argument. -/
noncomputable abbrev mat (x t : Lean.Expr) : Lean.Expr :=
  .app (.app (.app (.app (.app (.const ``Nat.add.match_1 (.cons l1 .nil)) addE.m) x) t) addE.h0) addE.hs

/-- The value of `Nat.add._f` at `t` and `b`. -/
noncomputable abbrev fn (t b : Lean.Expr) : Lean.Expr := .lam addE.x nat (.app (mat (.bvar 0) t) b) .default

noncomputable abbrev pair (T A x y : Lean.Expr) : Lean.Expr := .app (.app (.app (.app (.const ``PProd.mk (.cons l1 (.cons lm .nil))) T) A) x) y

/-- `pre (k + 1)` is the value of `Nat.brecOn.go` at `k`. -/
noncomputable def pre :ℕ → Lean.Expr
  | 0 => .const ``PUnit.unit (.cons lm .nil)
  | k + 1 => pair addE.arr (below k) (fn (num k) (pre k)) (pre k)

/-- `k` successors of `a`. -/
def res (a : ℕ) : ℕ → Lean.Expr
  | 0 => lit a
  | k + 1 => suc (res a k)

/-- The recursors of `Nat.below` and of `Nat.brecOn.go`. -/
noncomputable abbrev bRec (t : Lean.Expr) : Lean.Expr := .app (.app (.app (.app (.const ``Nat.rec (.cons (.succ lm) .nil)) addE.bM) addE.bZ) addE.bS) t
noncomputable abbrev gRec (t : Lean.Expr) : Lean.Expr := .app (.app (.app (.app (.const ``Nat.rec (.cons lm .nil)) addE.gM) addE.gZ) addE.gS) t
noncomputable abbrev belowAt (t : Lean.Expr) : Lean.Expr := .app (.app (.const ``Nat.below (.cons l1 .nil)) addE.mot) t
noncomputable abbrev brec (t : Lean.Expr) : Lean.Expr := .app (.app (.app (.const ``Nat.brecOn (.cons l1 .nil)) addE.mot) t) (.const ``Nat.add._f .nil)
noncomputable abbrev goAt (t : Lean.Expr) : Lean.Expr := .app (.app (.app (.const ``Nat.brecOn.go (.cons l1 .nil)) addE.mot) t) addE.f

theorem res_isNum (a : ℕ) : ∀ k, IsNum (res a k) (a + k)
  | 0 => .lit a
  | k + 1 => .succ (res_isNum a k)

theorem recOK : KleeneReal.natRecB dblP = true := by krfl
theorem ctorsOK : KleeneReal.natCtorsOK dblP = true := by krfl

/-! ## Closed terms -/

theorem lbv_num : ∀ k n, LBV n (num k)
  | 0, _ => trivial
  | _ + 1, _ => ⟨trivial, trivial⟩

theorem lbv_arr : LBV 0 addE.arr := lbv_of_B (by krfl)
theorem lbv_m : LBV 0 addE.m := lbv_of_B (by krfl)
theorem lbv_h0 : LBV 0 addE.h0 := lbv_of_B (by krfl)
theorem lbv_hs : LBV 0 addE.hs := lbv_of_B (by krfl)

theorem lbv_below : ∀ k, LBV 0 (below k)
  | 0 => trivial
  | k + 1 => ⟨⟨trivial, lbv_arr⟩, lbv_below k⟩

theorem lbv_fn {t b : Lean.Expr} (ht : LBV 0 t) (hb : LBV 0 b) : LBV 0 (fn t b) :=
  ⟨trivial, ⟨⟨⟨⟨⟨trivial, lbv_m.mono (Nat.zero_le _)⟩, Nat.zero_lt_one⟩, ht.mono (Nat.zero_le _)⟩, lbv_h0.mono (Nat.zero_le _)⟩, lbv_hs.mono (Nat.zero_le _)⟩,
    hb.mono (Nat.zero_le _)⟩

theorem lbv_pre : ∀ k, LBV 0 (pre k)
  | 0 => trivial
  | k + 1 => ⟨⟨⟨⟨trivial, lbv_arr⟩, lbv_below k⟩, lbv_fn (lbv_num k 0) (lbv_pre k)⟩, lbv_pre k⟩

theorem closed_pre (k : ℕ) : Closed (pre k) := .of_lbv (lbv_pre k)
theorem closed_below (k : ℕ) : Closed (below k) := .of_lbv (lbv_below k)

/-- The function `x ↦ x + k` at `a`. -/
theorem fn_at (k a : ℕ) : (Lean.Expr.app (mat (.bvar 0) (num k)) (pre k)).instantiate1' (lit a) = .app (mat (lit a) (num k)) (pre k) :=
  congrArg₂ Lean.Expr.app (by cases k <;> krfl) ((closed_pre k).inst _ _)

/-! ## Values -/

theorem arr_runs : DRuns addE.arr addE.arr := .of_eval (n := 5) (by krfl)

theorem below_runs : ∀ k, DRuns (below k) (below k)
  | 0 => .of_eval (n := 5) (by krfl)
  | k + 1 => fun C => .appCong (EraseProof.Nest.not_short_of (by krfl))
      (KleeneReal.Runs.of_eval (P := dblP) (n := 5) (v := .app (.const ``PProd (.cons l1 (.cons lm .nil))) addE.arr) (by krfl) C)
      (LcnfProof.Keq.not_blocksCong_of_congHeadB (by krfl)) (below_runs k C)

theorem pre_runs : ∀ k, DRuns (pre k) (pre k)
  | 0 => .of_eval (n := 5) (by krfl)
  | k + 1 => .ctor₄ (by krfl) arr_runs (below_runs k) (.lam _ _ _ _) (pre_runs k)

theorem bS_runs : DRuns addE.bS addE.bS := .of_eval (n := 5) (by krfl)
theorem bZ_runs : DRuns addE.bZ (below 0) := .of_eval (n := 5) (by krfl)
theorem gS_runs : DRuns addE.gS addE.gS := .of_eval (n := 5) (by krfl)

theorem bS_step (k : ℕ) : DRuns (.app (.app addE.bS (lit k)) (below k)) (below (k + 1)) :=
  .stepAt (n := 20) (e := .app (.app (.const ``PProd (.cons l1 (.cons lm .nil))) (.app addE.mot (lit k))) (below k)) (by krfl) (closed_below k) (by krfl)
    (below_runs k) fun C => .appCong (EraseProof.Nest.not_short_of (by krfl))
      (KleeneReal.Runs.of_eval (P := dblP) (n := 20) (v := .app (.const ``PProd (.cons l1 (.cons lm .nil))) addE.arr) (by krfl) C)
      (LcnfProof.Keq.not_blocksCong_of_congHeadB (by krfl)) (below_runs k C)

theorem bRec_runs (k : ℕ) : DRuns (bRec (lit k)) (below k) :=
  .natRec recOK _ _ bZ_runs bS_runs (below_runs 0) bS_runs below (below_runs 0) bS_step k

/-- The type of the pair for `k`. -/
theorem below_at (k : ℕ) :
    DRuns (.app (.app (.const ``PProd (.cons l1 (.cons lm .nil))) (.app addE.mot (lit k))) (belowAt (lit k))) (below (k + 1)) := fun C =>
  .appCong (EraseProof.Nest.not_short_of (by krfl))
    (KleeneReal.Runs.of_eval (P := dblP) (n := 20) (v := .app (.const ``PProd (.cons l1 (.cons lm .nil))) addE.arr) (by krfl) C)
    (LcnfProof.Keq.not_blocksCong_of_congHeadB (by krfl))
    (KleeneReal.Runs.of_tail (n := 20) (j := 1) (e' := bRec (lit k)) (by krfl) (bRec_runs k) C)

theorem gZ_runs : DRuns addE.gZ (pre 1) := .of_eval (n := 30) (by krfl)

theorem gS_step (k : ℕ) : DRuns (.app (.app addE.gS (lit k)) (pre (k + 1))) (pre (k + 2)) :=
  .stepAt (n := 20)
    (e := pair (.app addE.mot (suc (lit k))) (.app (.app (.const ``PProd (.cons l1 (.cons lm .nil))) (.app addE.mot (lit k))) (belowAt (lit k)))
      (.app (.app addE.f (suc (lit k))) (pre (k + 1))) (pre (k + 1)))
    (by krfl) (closed_pre (k + 1)) (by krfl) (pre_runs (k + 1))
    (.ctor₄ (by krfl) (.of_eval (n := 20) (by krfl)) (below_at k)
      (.stepAt (n := 20) (e := fn (num (k + 1)) (pre (k + 1))) (by krfl) (closed_pre (k + 1)) (by krfl) (pre_runs (k + 1)) (.lam _ _ _ _))
      (pre_runs (k + 1)))

/-- **The recursion of `Nat.add`**: `Nat.brecOn` at `k` is the function `x ↦ x + k`. -/
theorem rec_runs (k : ℕ) : DRuns (brec (lit k)) (fn (num k) (pre k)) :=
  .of_tail (n := 20) (j := 1) (e' := .proj ``PProd 0 (goAt (lit k))) (by krfl)
    (.proj (m := pre (k + 1)) (fs := fn (num k) (pre k) :: pre k :: .nil)
      (.of_tail (n := 20) (j := 1) (e' := gRec (lit k)) (by krfl)
        (.natRec recOK _ _ gZ_runs gS_runs (pre_runs 1) gS_runs (fun k => pre (k + 1)) (pre_runs 1) gS_step k)) (by krfl) rfl)

/-- The function `x ↦ x + k` at `a` gives `k` successors of `a`. -/
theorem match_runs (a : ℕ) : ∀ k, DRuns (.app (mat (lit a) (num k)) (pre k)) (res a k)
  | 0 => .of_eval (n := 60) (by krfl)
  | k + 1 => .stepAt (n := 60) (e := suc (.app (.proj ``PProd 0 (pre (k + 1))) (lit a))) (by krfl) (closed_pre (k + 1)) (by krfl) (pre_runs (k + 1))
      (.succ ctorsOK (.step (by krfl) (.proj (fs := fn (num k) (pre k) :: pre k :: .nil) (pre_runs (k + 1)) (by krfl) rfl) (.lit a)
        (by rw [fn_at]; exact match_runs a k)))

end AddE

open AddE in
/-- **The source of `double` computes `x + x` for all `x`.** -/
theorem dbl_at : RunsAt dblP dblU.src.e (fun x => x + x) where
  check := by krfl
  run k := ⟨res k k, .of_tail (n := 60) (j := 3) (e' := .app (brec (lit k)) (lit k)) (by krfl)
    (.step (by krfl) (rec_runs k) (.lit k) (by rw [fn_at]; exact match_runs k k)), res_isNum k k⟩

end Hydropus.IO.Instance
