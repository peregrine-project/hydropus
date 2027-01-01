import Hydropus.IO.CodeWordData
import Hydropus.IO.Returns
import Hydropus.Accept
import Middle.E2E.FoldRan

/-!
# From "the module returned 1" to a proposition

The program is a function `g : ℕ → ℕ`, and the goal `p` is `g x = 1` for one input `x`.

* `outWordB s`: the checks of the module of the source `s`, for compiled code.
* `Checked u P g`: what is known of the program before any run: the checks of the source and of the class, `outWordB`, and `RunsAt`: the source computes `g`.
* **`value_of_word`**: `g x = v` from `Returned o x v l`, which says only that the module, run at `x` with the heap limit `l`, returned `v`; and `Fits o x l`: the
  model of the run returns too. No count wraps around: the module stops at the `2^32`-th reference to an object.
* `value_of_run`: the same from `Ran`, which holds the two facts in one. `Checked.fits`: `Fits` from the cost of the run on λpure.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure
open Veir PureVeir.Compiler PureVeir.Proof.RcMain
open Middle.Inline.Hyd.Prep (UserSource)
open Middle.RouteRR.RcM (VBuilt)

namespace Hydropus.IO.Word
open Hydropus.IO.Fold (Ran foldCfg value_of_ran freed_box)
-- not `open`: in this namespace `Hydropus.IO.outOf` (`RunEq.lean`) would come first
export Hydropus.IO.Fold (outOf)

universe u

/-- `main` at the number `x`. -/
abbrev atObs (x : ℕ) : Obs := .app .main (.num x)

/-- `oneRunB` with the counting passes that the emitter has (`Fast.coreOf`). `cntR` is compiled before these forms are known: each of its passes is a function that
runs the passes before it again at each name, so the time was 8 times as long with each further call in a program: 9 s at seven tests, 77 s at eight. -/
def oneRunF (K : PureVeir.Proof.RcRlink.Kd) (ds : Array (Decl .impure)) : Bool :=
  let X := (Middle.Inline.Hyd.Fast.coreOf K ds).X
  oneB X.dr X.ss
@[csimp] theorem oneRunB_csimp : @oneRunB = @oneRunF := by
  funext K ds
  rw [oneRunB, oneRunF, Middle.Inline.Hyd.Fast.coreOf_X]

/-- The premises about the module of `s`: there is one, it is whole, and it is in the class `oneRunB`. -/
def outWordB (s : Middle.FrontProg.Closed.FrontSrc) : Bool :=
  match kernelPure foldCfg.route.box s with
  | .ok ds => (match emit foldCfg ds with | .ok o => o.whole | .error _ => false) &&
      oneRunB foldCfg.route.kind (foldCfg.route.dsBig ds)
  | .error _ => false

theorem outOf_word {s : Middle.FrontProg.Closed.FrontSrc} (h : outWordB s = true) : ∃ ds, kernelPure foldCfg.route.box s = .ok ds ∧
    emit foldCfg ds = .ok (outOf s) ∧ (outOf s).whole = true ∧
      oneRunB foldCfg.route.kind (foldCfg.route.dsBig ds) = true := by
  unfold outWordB at h
  unfold outOf
  split at h
  case h_2 => cases h
  rename_i ds hds
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h3⟩ := h
  split at h1
  case h_2 => cases h1
  rename_i o ho
  refine ⟨ds, hds, ?_⟩
  rw [hds]
  dsimp only
  rw [ho]
  exact ⟨rfl, h1, h3⟩

/-- The three checks of a use, for the source `u` and the declarations `D` of the model, and the LLVM IR of its module, each in its own thread. There is no
text if the command does not write it (`printed`): the reader `readLlvm` takes it back, and VeIR builds the module (`checkPrintable_llvm`). -/
def runChecks (u : UserSource) (D : List ConstantInfo) : List Bool × Option String :=
  let s := u.src
  let source := Task.spawn fun _ => checksB none u
  let cls := Task.spawn fun _ => inClassFun 300 (Instance.modelNames D) (Instance.modelView D) s
  let out := Task.spawn fun _ => outWordB s
  let code := Task.spawn fun _ => (printed .llvm ((outOf s).code foldCfg)).toOption.map (·.llvm (by decide))
  ([source.get, cls.get, out.get], code.get)

/-- **What is known of the program before a run.** `P` are the declarations of the model for the source `u`. -/
structure Checked (u : UserSource) (P : List ConstantInfo) (g : ℕ → ℕ) : Prop where
  cfg : u.user.cfg = Middle.FrontProg.Inst.cfgK
  source : checksB none u = true
  cls : ∃ k ns v, NaturalModel.E4.Gen.Mach.classP v ns = P ∧ inClassFun k ns v u.src = true
  out : outWordB u.src = true
  runs : RunsAt P u.src.e g

/-- A tower of inaccessible cardinals. Lean does not prove that there is one. -/
def Tower : Prop := ∃ κ : ℕ → Cardinal.{u}, StrictMono κ ∧ ∀ n, (κ n).IsInaccessible

/-- The module computes `g`. -/
theorem Checked.computes {u : UserSource} {P : List ConstantInfo} {g : ℕ → ℕ} (h : Checked u P g) (ht : Tower.{u}) : (outOf u.src).Computes foldCfg g := by
  obtain ⟨κ, hm, hi⟩ := ht
  obtain ⟨hcfg, h1, ⟨k, ns, v, rfl, h2⟩, h3, h4⟩ := h
  obtain ⟨ds, hp, ho, hb, hc⟩ := outOf_word h3
  exact word_of_runs hm hi hcfg h1 h2 hp ho hb hc h4

theorem Checked.word_runs {u : UserSource} {P : List ConstantInfo} {g : ℕ → ℕ} (h : Checked u P g) (ht : Tower.{u}) {x : ℕ} (hx : x < 2 ^ 63) :
    (outOf u.src).Runs foldCfg (fun call => runObs call (atObs x)) (NumFreed (g x)) := by
  obtain ⟨κ, hm, hi⟩ := ht
  obtain ⟨hcfg, h1, ⟨k, ns, v, rfl, h2⟩, h3, h4⟩ := h
  obtain ⟨ds, hp, ho, hb, -⟩ := outOf_word h3
  obtain ⟨C, q, e1, e2, e3⟩ := code_of_runs_word hm hi hcfg h1 h2 hp ho hb h4 x hx
  exact ⟨C, q, e1, e2, fun L μ hμ => (e3 L μ hμ).imp_left fun ⟨res, a, b⟩ => ⟨res, a, b.1⟩⟩

/-- **One use, from `Ran`.** -/
theorem value_of_run {u : UserSource} {P : List ConstantInfo} {g : ℕ → ℕ} (h : Checked u P g) (ht : Tower.{u}) {x v : ℕ} (hx : Nat.blt x (2 ^ 63) = true)
    (hv : Nat.blt v (2 ^ 63) = true) (r : Ran foldCfg (outOf u.src) (atObs x) v) : g x = v :=
  value_of_ran (Nat.le_of_ble_eq_true hv) (h.word_runs ht (Nat.le_of_ble_eq_true hx)) r

/-- **The module `o.text`, run at `x` with the heap limit `l`, returned the word of `v`**, and nothing else. The linked side is the one of `Output.Computes`. -/
def Returned (o : Output) (x v l : ℕ) : Prop :=
  ∃ (C : PureVeir.Compiler.Compiled) (q : VBuilt), foldCfg.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧
    ∃ res, runObs (interpretSym (q.M goodLink.rt)) (atObs x) (q.m₀ goodLink.rt l) = .ok res ∧ res.2 = box v

/-- **The run at `x` stays within the limits of the model**, for the heap limit `l`: the model returns at some bounds. The model has the code of the module, and
fails where a count reaches `2^32` or the memory is full. The module fails there too: its `pg_inc` asks for `2^64 - 1` bytes at the `2^32`-th reference. So this
should follow from `Returned`; that is not proved, since it needs a simulation of the module by the model, and the theorems here are the other direction. -/
def Fits (o : Output) (x l : ℕ) : Prop :=
  ∃ (C : PureVeir.Compiler.Compiled) (q : VBuilt), foldCfg.route.emitBig o.pure = some (C, q) ∧
    ∃ F fi fuel lv y, runObs (model foldCfg.route o.pure C q goodLink F fi fuel lv) (atObs x) (q.m₀ goodLink.rt l) = .ok y

/-- The heap limit of a use: all addresses of 64 bits. -/
def allAddrs : ℕ := 2 ^ 64

/-- The two halves are what `Ran` says in one. -/
theorem ran_of_returned {o : Output} {x v l : ℕ} (r : Returned o x v l) (f : Fits o x l) : Ran foldCfg o (atObs x) v := by
  obtain ⟨C, q, h1, h2, h3⟩ := r
  obtain ⟨C', q', h1', h4⟩ := f
  rw [h1] at h1'
  cases h1'
  exact ⟨C, q, h1, h2, l, goodLink, h4, h3⟩

/-- **One use, from the bare run of the module.** -/
theorem value_of_word {u : UserSource} {P : List ConstantInfo} {g : ℕ → ℕ} (h : Checked u P g) (ht : Tower.{u}) {x v l : ℕ} (hx : Nat.blt x (2 ^ 63) = true)
    (hv : Nat.blt v (2 ^ 63) = true) (r : Returned (outOf u.src) x v l) (f : Fits (outOf u.src) x l) : g x = v :=
  value_of_run h ht hx hv (ran_of_returned r f)

/-- The cost of the run at `x` on λpure is below the limits. `R` counts each argument of each call in the whole run, so a long run that returns can have
`R ≥ 2^32` (`DecCost.lean`): this is sufficient for `Fits` and not necessary, and it must not be an axiom of a use. -/
def CostFits (o : Output) (x l : ℕ) : Prop :=
  ∃ w R A, CostObs (progC (srcOf (foldCfg.route.dsBig o.pure))) (atObs x) w R A ∧ R < 2 ^ 32 ∧
    ∀ (C : PureVeir.Compiler.Compiled) (q : VBuilt), foldCfg.route.emitBig o.pure = some (C, q) → (q.m₀ goodLink.rt l).nextBase + A ≤ min (2 ^ 64) l

theorem Checked.fits {u : UserSource} {P : List ConstantInfo} {g : ℕ → ℕ} (h : Checked u P g) (ht : Tower.{u}) {x l : ℕ} (hx : x < 2 ^ 63)
    (f : CostFits (outOf u.src) x l) : Fits (outOf u.src) x l := by
  obtain ⟨κ, hm, hi⟩ := ht
  obtain ⟨hcfg, h1, ⟨k, ns, v, rfl, h2⟩, h3, h4⟩ := h
  obtain ⟨ds, hp, ho, hb, hc⟩ := outOf_word h3
  obtain ⟨R, A, hC, C, q, hq, -, H⟩ := returns_of_runs_word hm hi hcfg h1 h2 hp ho hb hc h4 x hx
  obtain ⟨hd, -, C', q', hq', -, hg, -⟩ := emit_big ho hb
  obtain ⟨w, R', A', h5, h6, h7⟩ := f
  rw [← hd] at hC hq' hg
  cases hq.symm.trans hq'
  obtain ⟨-, rfl, rfl⟩ := hC.det h5
  obtain ⟨⟨N, y, h8⟩, -⟩ := H h6 l goodLink (2 ^ 64) (goodLink_returns (Middle.Inline.Checks.gateT_linked hq hg) _) (by have := h7 C q hq; omega)
  exact ⟨C, q, hq, N, N, N, N, y, h8 N N N N (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩

/-- 1 for `true`. -/
def ofBool : Bool → ℕ
  | true => 1
  | false => 0

theorem ofBool_eq {b : Bool} (h : ofBool b = 1) : b = true := by
  cases b with
  | true => rfl
  | false => cases h

/-- info: 'Hydropus.IO.Word.value_of_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_of_word
/-- info: 'Hydropus.IO.Word.value_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_of_run

end Hydropus.IO.Word
