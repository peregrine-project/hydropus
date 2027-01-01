import Hydropus.IO.CodeRight
import Middle.E2E.FoldData
import Middle.E2E.FoldParts

/-!
# From a run of a fold to an equation in Lean

* `Ran c o a v`: **what the axiom of one use asserts**, a run of the module with the result `v` at the observation `a`. `value_of_ran`: if the program has the
  number `n` at `a`, then `n = v`.
* `outOf s`: the module of the source `s`. Only compiled code computes it, and `outFoldB s` is the one premise about it.
* `FoldRuns o g`: the module `o` computes `g` at every list of words. `foldRuns_of_parts`: it follows from the checks at the literals.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open Pipeline Pipeline.Spec
open Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit Middle.Prim
open Middle.Inline.Big (NumLink)
open Middle.RouteRR.RcM (VBuilt)
open Middle.ComposeK.Iface9 (frontEndB)
open Middle.ComposeK.Iface15 (frontChecksCB)

namespace Hydropus.IO.Fold

universe u

/-- **What the axiom of one use asserts**, for the observation `a` of the text `o.text`: for one heap limit and one linked side the model returns at some
bounds, and the module returns the word of `v`. -/
def Ran (c : Config) (o : Output) (a : Obs) (v : ℕ) : Prop :=
  ∃ (C : PureVeir.Compiler.Compiled) (q : VBuilt), c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ ∃ (l : ℕ) (L : NumLink),
    (∃ F fi fuel lv y, runObs (model c.route o.pure C q L F fi fuel lv) a (q.m₀ L.rt l) = .ok y) ∧
    ∃ res, runObs (interpretSym (q.M L.rt)) a (q.m₀ L.rt l) = .ok res ∧ res.2 = box v

/-- A result that is the word of `v` is the number `v`: a number of `2^63` or more is an object, at an even address. -/
theorem freed_box {n v : ℕ} {m₀ : MemoryState} {res : MemoryState × RuntimeValue} (h : NumFreed n m₀ res) (hv : v < 2 ^ 63)
    (e : res.2 = box v) : n = v := by
  obtain ⟨⟨p, hp, hr, -, -, h⟩, -⟩ := h
  have hr : res.2 = .addr (.val ⟨UInt64.ofNat p⟩) := by
    have := congrArg (fun a => a[0]?) hr
    simpa using this
  rw [hr] at e
  unfold box at e
  injection e with e
  injection e with e
  have e := congrArg (fun p => p.address.toNat) e
  simp only [UInt64.toNat_ofNat'] at e
  rcases h with ⟨_, h, _⟩ | ⟨_, e', h, ⟨even, _⟩, _⟩ <;> omega

/-- **A run that gave `v` is a run of a program with the value `v`.** -/
theorem value_of_ran {c : Config} {o : Output} {a : Obs} {n v : ℕ} (hv : v < 2 ^ 63) (H : o.Runs c (fun call => runObs call a) (NumFreed n))
    (r : Ran c o a v) : n = v := by
  obtain ⟨C, q, h1, -, l, L, ⟨F, fi, fuel, lv, y, hy⟩, res, hr, e⟩ := r
  exact freed_box (((right_of_runs H h1).2 l L F fi fuel lv y hy).2 res hr) hv e

/-- The options of a fold. -/
abbrev foldCfg : Config := { io := .function }

/-- The module of the source `s`, for compiled code. -/
def outOf (s : FrontSrc) : Output :=
  match kernelPure foldCfg.route.box s with
  | .ok ds => match emit foldCfg ds with
    | .ok o => o
    | .error _ => { pure := #[], text := "" }
  | .error _ => { pure := #[], text := "" }

theorem outOf_ok {s : FrontSrc} (h : outFoldB s = true) : ∃ ds, kernelPure foldCfg.route.box s = .ok ds ∧ emit foldCfg ds = .ok (outOf s) ∧
    (outOf s).whole = true := by
  unfold outFoldB at h
  unfold outOf
  change (match kernelPure foldCfg.route.box s with | .ok ds => _ | .error _ => _) = true at h
  split at h
  case h_2 => cases h
  rename_i ds hds
  split at h
  case h_2 => cases h
  rename_i o ho
  have hds : kernelPure foldCfg.route.box s = .ok ds := hds
  have ho : emit foldCfg ds = .ok o := ho
  refine ⟨ds, hds, ?_⟩
  rw [ho]
  exact ⟨rfl, h⟩

/-- **The module `o` computes `g` at every list of words** below `2^63`. -/
def FoldRuns (o : Output) (g : List ℕ → ℕ) : Prop :=
  ∀ ws : List ℕ, (∀ w ∈ ws, w < 2 ^ 63) → o.Runs foldCfg (fun call => runObs call (foldObs ws)) (NumFreed (g ws))

/-- `FoldRuns` from the checks at the literals `Lf` and `Lc` of the two environments. -/
theorem foldRuns_of_parts {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {s : FrontSrc} (hcfg : s.cfg = cfgK) {Lf : CLit}
    {hf : LitAt s.P Lf} (h1 : FrontAt s Lf hf) (h2 : frontEndB s = true) (h3 : frontChecksCB s = true) {k : ℕ} {P : List ConstantInfo} {S : Lean.Expr}
    {Lc : CLit} {hc : LitAt P Lc} (h4 : ClassAt k P s.view s.cfg s.e S Lc hc) (ho : outFoldB s = true) {g : List ℕ → ℕ} (hr : RunsAtFold P s.e g) :
    FoldRuns (outOf s) g := fun ws hws => by
  obtain ⟨ds, h5, h6, h7⟩ := outOf_ok ho
  obtain ⟨C, q, e1, e2, e3⟩ := code_of_parts hm hi hcfg h1 h2 h3 h4 h5 h6 h7 hr ws hws
  exact ⟨C, q, e1, e2, fun L μ hμ => (e3 L μ hμ).imp_left fun ⟨res, a, b⟩ => ⟨res, a, b.1⟩⟩

/-- **One use**: a run at the words `ws` that gave `v` says that `g ws = v`. -/
theorem FoldRuns.value {o : Output} {g : List ℕ → ℕ} (h : FoldRuns o g) {ws : List ℕ} (hws : ws.all (Nat.blt · (2 ^ 63)) = true) {v : ℕ}
    (hv : v < 2 ^ 63) (r : Ran foldCfg o (foldObs ws) v) : g ws = v :=
  value_of_ran hv (h ws fun w hw => Nat.le_of_ble_eq_true (List.all_eq_true.1 hws w hw)) r

end Hydropus.IO.Fold
