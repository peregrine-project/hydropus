import Hydropus.IO.CodePairData
import LcnfProof.Init.HOpInv
import Middle.E2E.RealRunsStep

/-!
# Instances of `code_of_runs_pair`: iteration by structural recursion

`iter g n` applies `g` to 0, `n` times. The argument is `twoUp n = n.succ.succ`, so `iter twoUp n` is `n + n`. The evaluator does not run `iter` with a free
`n`, since the recursion is on `n` (`Nat.brecOn`). **`it_at`**, that the source computes `n + n` for all `n`, is by induction, as `dbl_at` in
`CodeWordDblRun.lean`; here the pairs of the recursion hold numbers and not functions.

* `rec_step`: one step of the recursion at the pair `pre (k + 1)`, whose first component is the number `res k`.
* `#iter_parts` adds the parts of the definition of `iter` as data, from the declarations of the model.
-/

set_option autoImplicit false

open Lean Elab Command
open KleeneReal (Closed IsNum put ev tail bodyAt)
open EraseProof.AbsFV (LBV)
open LcnfProof.Init.HOpInv (lbv_of_B)

namespace Hydropus.IO.Instance

def iter (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => g (iter g n)

def twoUp (n : Nat) : Nat := n.succ.succ

def iterTwo : (i : Nat) → Sel i := select iter twoUp

#io_pair it := iterTwo

/-- The source of `iterTwo`. -/
noncomputable abbrev itU : Middle.Inline.Hyd.Prep.UserSource := userOf it.source it.new it.main

/-- The declarations of the model for `iterTwo`. -/
noncomputable abbrev itP : List ConstantInfo := NaturalModel.E4.Gen.Mach.classP (modelView it.model) (modelNames it.model)

open NaturalModel.E4.Gen.Mach GenMachTest in
/-- Adds the parts of `iter._f`, `Nat.brecOn.go` and `Nat.below`, as they occur in the runs of `iterTwo`. -/
elab "#iter_parts" : command => liftTermElabM do
  discard <| progM ``iterTwo cfgM
  let s := (← (sourceOf {} (mkConst ``iterTwo)).run').toUserSource.src
  let v := classView (Erasure.EnvView.ofEnvironment (← getEnv)) s
  let P := classP v (classNames v s.cfg s.e)
  let some (.proj _ _ go) := tail P 60 3 ((Pair.obs 3).expr s.e) | throwError "the recursion"
  let #[mot, _, f] := go.getAppArgs | throwError "Nat.brecOn.go"
  let .lam _ _ (.lam _ _ b _) _ := f | throwError "iter._f"
  let mc := b.getAppFn
  let #[m, _, h0, hs, _] := b.getAppArgs | throwError "the match"
  let .lam _ _ (.lam _ _ (.app g _) _) _ := hs | throwError "the case of the successor"
  let some r := tail P 60 1 go | throwError "Nat.brecOn.go"
  let #[gM, gZ, gS, _] := r.getAppArgs | throwError "Nat.brecOn.go"
  let some b := tail P 60 1 (mkApp2 (.const ``Nat.below (.cons (.succ .zero) .nil)) mot (.lit (.natVal 3))) | throwError "Nat.below"
  let #[bM, bZ, bS, _] := b.getAppArgs | throwError "Nat.below"
  for (n, e) in #[(`f, f), (`mc, mc), (`m, m), (`h0, h0), (`hs, hs), (`g, g), (`mot, mot), (`gM, gM), (`gZ, gZ), (`gS, gS), (`bM, bM), (`bZ, bZ), (`bS, bS)] do
    discard <| Steps.addData (`Hydropus.IO.Instance.iterE ++ n) (mkConst ``Lean.Expr) (toExpr e)

#iter_parts

namespace IterE

/-- The runs of the source for these declarations. -/
abbrev IRuns : Lean.Expr → Lean.Expr → Prop := KleeneReal.Runs itP

abbrev l1 : Level := .succ .zero
abbrev lm : Level := .max l1 l1
abbrev nat : Lean.Expr := .const ``Nat .nil
abbrev lit (k : ℕ) : Lean.Expr := .lit (.natVal k)
abbrev suc (e : Lean.Expr) : Lean.Expr := .app (.const ``Nat.succ .nil) e

/-- The number `k` as the recursion passes it. -/
def num : ℕ → Lean.Expr
  | 0 => .const ``Nat.zero .nil
  | k + 1 => suc (lit k)

/-- The value of `iter` at `k`. -/
def res : ℕ → Lean.Expr
  | 0 => lit 0
  | k + 1 => suc (suc (res k))

/-- The value of `Nat.below` at `k`. -/
def below : ℕ → Lean.Expr
  | 0 => .const ``PUnit (.cons lm .nil)
  | k + 1 => .app (.app (.const ``PProd (.cons l1 (.cons lm .nil))) nat) (below k)

/-- The match of `iter` at `t`, before the last argument. -/
noncomputable abbrev mat (t : Lean.Expr) : Lean.Expr := .app (.app (.app (.app iterE.mc iterE.m) t) iterE.h0) iterE.hs

abbrev pair (T A x y : Lean.Expr) : Lean.Expr := .app (.app (.app (.app (.const ``PProd.mk (.cons l1 (.cons lm .nil))) T) A) x) y

/-- `pre (k + 1)` is the value of `Nat.brecOn.go` at `k`. -/
def pre : ℕ → Lean.Expr
  | 0 => .const ``PUnit.unit (.cons lm .nil)
  | k + 1 => pair nat (below k) (res k) (pre k)

/-- The recursors of `Nat.below` and of `Nat.brecOn.go`. -/
noncomputable abbrev bRec (t : Lean.Expr) : Lean.Expr := .app (.app (.app (.app (.const ``Nat.rec (.cons (.succ lm) .nil)) iterE.bM) iterE.bZ) iterE.bS) t
noncomputable abbrev gRec (t : Lean.Expr) : Lean.Expr := .app (.app (.app (.app (.const ``Nat.rec (.cons lm .nil)) iterE.gM) iterE.gZ) iterE.gS) t
noncomputable abbrev belowAt (t : Lean.Expr) : Lean.Expr := .app (.app (.const ``Nat.below (.cons l1 .nil)) iterE.mot) t
noncomputable abbrev goAt (t : Lean.Expr) : Lean.Expr := .app (.app (.app (.const ``Nat.brecOn.go (.cons l1 .nil)) iterE.mot) t) iterE.f

theorem res_isNum : ∀ k, IsNum (res k) (k + k)
  | 0 => .lit 0
  | k + 1 => by
    rw [show k + 1 + (k + 1) = k + k + 1 + 1 by omega]
    exact .succ (.succ (res_isNum k))

theorem recOK : KleeneReal.natRecB itP = true := by krfl
theorem ctorsOK : KleeneReal.natCtorsOK itP = true := by krfl

/-! ## Closed terms -/

theorem lbv_res : ∀ k, LBV 0 (res k)
  | 0 => trivial
  | k + 1 => ⟨trivial, trivial, lbv_res k⟩

theorem lbv_below : ∀ k, LBV 0 (below k)
  | 0 => trivial
  | k + 1 => ⟨⟨trivial, trivial⟩, lbv_below k⟩

theorem lbv_pre : ∀ k, LBV 0 (pre k)
  | 0 => trivial
  | k + 1 => ⟨⟨⟨⟨trivial, trivial⟩, lbv_below k⟩, lbv_res k⟩, lbv_pre k⟩

theorem closed_res (k : ℕ) : Closed (res k) := .of_lbv (lbv_res k)
theorem closed_pre (k : ℕ) : Closed (pre k) := .of_lbv (lbv_pre k)
theorem closed_below (k : ℕ) : Closed (below k) := .of_lbv (lbv_below k)

/-! ## Values -/

theorem res_runs (k : ℕ) : IRuns (res k) (res k) := (res_isNum k).runs ctorsOK

theorem below_runs : ∀ k, IRuns (below k) (below k)
  | 0 => .of_eval (n := 5) (by krfl)
  | k + 1 => fun C => .appCong (EraseProof.Nest.not_short_of (by krfl))
      (KleeneReal.Runs.of_eval (P := itP) (n := 5) (v := .app (.const ``PProd (.cons l1 (.cons lm .nil))) nat) (by krfl) C)
      (LcnfProof.Keq.not_blocksCong_of_congHeadB (by krfl)) (below_runs k C)

theorem pre_runs : ∀ k, IRuns (pre k) (pre k)
  | 0 => .of_eval (n := 5) (by krfl)
  | k + 1 => .ctor₄ (by krfl) (.of_eval (n := 5) (by krfl)) (below_runs k) (res_runs k) (pre_runs k)

theorem bS_step (k : ℕ) : IRuns (.app (.app iterE.bS (lit k)) (below k)) (below (k + 1)) :=
  .stepAt (n := 20) (e := .app (.app (.const ``PProd (.cons l1 (.cons lm .nil))) (.app iterE.mot (lit k))) (below k)) (by krfl) (closed_below k) (by krfl)
    (below_runs k) fun C => .appCong (EraseProof.Nest.not_short_of (by krfl))
      (KleeneReal.Runs.of_eval (P := itP) (n := 20) (v := .app (.const ``PProd (.cons l1 (.cons lm .nil))) nat) (by krfl) C)
      (LcnfProof.Keq.not_blocksCong_of_congHeadB (by krfl)) (below_runs k C)

theorem bRec_runs (k : ℕ) : IRuns (bRec (lit k)) (below k) :=
  .natRec recOK _ _ (.of_eval (n := 5) (by krfl)) (.of_eval (n := 5) (by krfl)) (below_runs 0) (.of_eval (n := 5) (by krfl)) below (below_runs 0) bS_step k

/-- The type of the pair for `k`. -/
theorem below_at (k : ℕ) :
    IRuns (.app (.app (.const ``PProd (.cons l1 (.cons lm .nil))) (.app iterE.mot (lit k))) (belowAt (lit k))) (below (k + 1)) := fun C =>
  .appCong (EraseProof.Nest.not_short_of (by krfl))
    (KleeneReal.Runs.of_eval (P := itP) (n := 20) (v := .app (.const ``PProd (.cons l1 (.cons lm .nil))) nat) (by krfl) C)
    (LcnfProof.Keq.not_blocksCong_of_congHeadB (by krfl))
    (KleeneReal.Runs.of_tail (n := 20) (j := 1) (e' := bRec (lit k)) (by krfl) (bRec_runs k) C)

/-- **One step of `iter`**: at `k + 1` it applies `twoUp` to the first component of the pair, the number `res k`. -/
theorem rec_step (k : ℕ) : IRuns (.app (mat (num (k + 1))) (pre (k + 1))) (res (k + 1)) :=
  .stepAt (n := 60) (e := .app iterE.g (.proj ``PProd 0 (pre (k + 1)))) (by krfl) (closed_pre (k + 1)) (by krfl) (pre_runs (k + 1))
    (.stepAt (n := 60) (e := suc (suc (res k))) (by krfl) (closed_res k) (by krfl)
      (.proj (fs := res k :: pre k :: .nil) (pre_runs (k + 1)) (by krfl) rfl) (res_runs (k + 1)))

theorem gS_step (k : ℕ) : IRuns (.app (.app iterE.gS (lit k)) (pre (k + 1))) (pre (k + 2)) :=
  .stepAt (n := 20)
    (e := pair (.app iterE.mot (suc (lit k))) (.app (.app (.const ``PProd (.cons l1 (.cons lm .nil))) (.app iterE.mot (lit k))) (belowAt (lit k)))
      (.app (.app iterE.f (suc (lit k))) (pre (k + 1))) (pre (k + 1)))
    (by krfl) (closed_pre (k + 1)) (by krfl) (pre_runs (k + 1))
    (.ctor₄ (by krfl) (.of_eval (n := 20) (by krfl)) (below_at k)
      (.stepAt (n := 20) (e := .app (mat (num (k + 1))) (pre (k + 1))) (by krfl) (closed_pre (k + 1)) (by krfl) (pre_runs (k + 1)) (rec_step k))
      (pre_runs (k + 1)))

theorem go_runs (k : ℕ) : IRuns (goAt (lit k)) (pre (k + 1)) :=
  .of_tail (n := 20) (j := 1) (e' := gRec (lit k)) (by krfl)
    (.natRec recOK _ _ (vz := pre 1) (vs := iterE.gS) (.of_eval (n := 60) (by krfl)) (.of_eval (n := 5) (by krfl)) (pre_runs 1)
      (.of_eval (n := 5) (by krfl)) (fun k => pre (k + 1)) (pre_runs 1) gS_step k)

end IterE

open IterE in
/-- **The source of `iter` at `twoUp` computes `n + n` for all `n`.** -/
theorem it_at : Pair.RunsAtPair itP itU.src.e (fun n => n + n) where
  check := by krfl
  run k := ⟨res k, .of_tail (n := 60) (j := 3) (e' := .proj ``PProd 0 (goAt (lit k))) (by krfl)
    (.proj (fs := res k :: pre k :: .nil) (go_runs k) (by krfl) rfl), res_isNum k⟩

end Hydropus.IO.Instance
