import Hydropus.IO.ReturnsPap
import Hydropus.IO.ReturnsClo

/-!
# Enough memory implies that the emitted code returns

For programs `Nat → Nat` whose closures each lack exactly one argument (`oneRunB`), with reset and reuse of cells.

* `model_returns`: from the cost of an input on λpure to a run of the model.
* `returns_total`, **`returns_of_runs_word`**: at every input below `2^63` the module returns the number, if the memory has room for the cost.
* `input_returns`: the same at the inputs where the source has a number, without the class of the source.
* `word_total`, **`word_of_runs`**: the same for a reader, with pure-veir's number kernels: the module computes the function (`Output.Computes`).
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.Inline.Big (NumLink tableB)
open PureVeir.Proof.RcEval (EvalKernels)

namespace Hydropus.IO

universe u

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
attribute [local instance] PureVeir.Proof.RcNumR.plainB
set_option linter.concreteInstances false

/-- **The class, as a check on the λpure program**: each closure in the counted program lacks exactly one argument. The program may reset and reuse cells,
also cells that a closure has captured. -/
def oneRunB (K : Kd) (ds : Array (Decl .impure)) : Bool := let X := Middle.RouteRR.RcR.cntR K ds
  oneB X.dr X.ss

/-- An accepted program is in the class if its closures are all of functions with one parameter, so also if `main` returns the only closure. -/
theorem oneRunB_of_unary {K : Kd} {ds : Array (Decl .impure)} (hk : Middle.Inline.Tag.rcCheckB K ds = true) :
    let X := Middle.RouteRR.RcR.cntR K ds
    (∀ g ∈ X.Cs LcnfProof.PassB.mainName, Live.Reu.arR X.dr X.ss g = 1) → oneRunB K ds = true :=
  oneB_of_unary (Live.Reu.rcFragR_sound (cntGate_sound (gate_parts hk).2.1).frag)

/-- **From costs to a run of the model.** If the source has the value `n` at the input `x` with fewer than `2^32` references and `A` bytes, then the run
returns on the model at some bounds, and at all larger ones, for each heap limit `l`, and each linked side whose kernels return below `B`, with
`A` bytes free: below `l`, below `B`, and below `2^64`, where the addresses end. -/
theorem model_returns {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {x n R A : Nat}
    (hd : r.direct = false) (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hc : oneRunB r.kind (r.dsBig ds) = true)
    (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q) (hg : Middle.Inline.Checks.gateT r ds C = true) (hx : x < 2 ^ 63)
    (h : CostObs (progC (srcOf (r.dsBig ds))) (.app .main (.num x)) (.num n) R A) (hR : R < 2 ^ 32) (l : Nat) (L : NumLink) {B : Nat}
    (hK : EvalKernels (q.M L.rt) B) (hA : (q.m₀ L.rt l).nextBase + A ≤ min B (min (2 ^ 64) l)) :
    ∃ N y, ∀ F fi fuel lv, N ≤ F → N ≤ fi → N ≤ fuel → N ≤ lv →
      runObs (model r ds C q L F fi fuel lv) (.app .main (.num x)) (q.m₀ L.rt l) = .ok y := by
  have hg' := hg
  simp only [Middle.Inline.Checks.gateT, Bool.and_eq_true] at hg'
  obtain ⟨⟨-, g6⟩, -⟩ := hg'
  have P := Middle.Inline.Big.facts hq hl (Middle.Inline.Checks.gateT_linked hq hg) l L
  have hgate := (gate_parts hk).2.1
  have ht : tableB r ds C = tableGR LcnfProof.PassB.mainName (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)) := by
    simp [tableB, Middle.Inline.Big.tableOn, Loop.tableSD, hd]
  have G := cntGate_sound hgate
  have hcomp := (emit_linkR (K := r.kind) rfl hgate P.emitted).1
  obtain ⟨v, b, -, -, h1, h2, h3⟩ := need_one (fwdB_sound (gate_parts hk).2.2) (RcNumR.skGood_of_gate hgate) (srcB_sound (gate_parts hk).1).2.2.2.1 hc h
  have I := total_one G hcomp g6 hc B
  have hh : (q.m₀ L.rt l).heapLimit = l := Arena.ofModule_limit _ l
  let _ : Free.LiveB := ⟨(q.m₀ L.rt l).objects.size⟩
  let _ : RcRet.LimB := ⟨min B (min (2 ^ 64) l), (q.m₀ L.rt l).depth⟩
  obtain ⟨y, p, h4, -⟩ := runObs_total I (Nat.min_le_left _ _) _ h3 ⟨trivial, hx⟩ (T := List.nil) (k := ⟨0, 0⟩)
    ⟨List.nil, List.nil, List.nil, q.m₀ L.rt l, {
      view := ⟨rfl, fun i h => by simp [killIf, h], rfl, fun _ _ _ => rfl⟩
      inv := P.heap, glob := P.globals, heap := Free.Reu.cHeap_init _ fun _ => Nat.le_refl _
      clos := fun p hp => by cases hp
      vals := fun q hq => by cases hq }, start_symbols hd hk hq hg L l, {
      refs := by simp only [Free.total, List.map_nil, List.length_nil, List.sum_nil]; omega
      room := ⟨by show _ + (b.b + 0) ≤ min B (min (2 ^ 64) l); omega, (Nat.min_le_right _ _).trans (Nat.min_le_left _ _),
        by rw [hh]; exact (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)⟩
      arena := RcRet.Arena.of_nla (nla_ofModule (q.M L.rt) l) }⟩
  exact model_of_ideal hg hK (by rw [ht]; exact h4)

/-- **The run at `x` returns, on the model at all bounds from some `N` on, and on the module with the number `n`**, if the observation costs `R` references
and `A` bytes. The limits that no bound repairs are the premises: `R < 2^32`, and `A` bytes free below `2^64`. `l` is the heap limit, and the kernels of `L`
return on numbers below the address `B`. -/
def _root_.Hydropus.Output.Returning (c : Config) (o : Output) (x n R A : Nat) : Prop :=
  ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧
    (R < 2 ^ 32 → ∀ (l : Nat) (L : NumLink) (B : Nat), EvalKernels (q.M L.rt) B → (q.m₀ L.rt l).nextBase + A ≤ min B (min (2 ^ 64) l) →
      (∃ N y, ∀ F fi fuel lv, N ≤ F → N ≤ fi → N ≤ fuel → N ≤ lv →
        runObs (model c.route o.pure C q L F fi fuel lv) (.app .main (.num x)) (q.m₀ L.rt l) = .ok y) ∧
      ∃ res, runObs (interpretSym (q.M L.rt)) (.app .main (.num x)) (q.m₀ L.rt l) = .ok res ∧
        NumFreed n (q.m₀ L.rt l) res ∧ (n < 2 ^ 63 → res.2 = box n))

/-- **From a value on λpure to a cost and a run that returns**, for an emitted program of the class `oneRunB`. -/
theorem returning_of_pure {c : Config} {ds : Array (Decl .impure)} {o : Output} (hw : E2E.NatW.wcheck ds = true) (ho : emit c ds = .ok o)
    (hb : o.whole = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) {x n : ℕ} (hx : x < 2 ^ 63)
    (hn : PureNum ds (.app .main (.num x)) n) :
    ∃ R A, CostObs (progC (srcOf (c.route.dsBig ds))) (.app .main (.num x)) (.num n) R A ∧ o.Returning c x n R A := by
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  have hS := passes_num (r := c.route) hn
  have H := back_num (a := .app .main (.num x)) (route_direct c) hk hq hl hg ⟨trivial, hx⟩ (dsBig_wcheck hw) hS
  obtain ⟨R, A, hC⟩ := cost_of_pure (dsBig_wcheck hw) hk hS
  refine ⟨R, A, hC, C, q, hq, ht, fun hR l L B hK hA => ?_⟩
  obtain ⟨N, y, h1⟩ := model_returns (route_direct c) hk hc hq hl hg hx hC hR l L hK hA
  obtain ⟨⟨res, h2⟩, h3⟩ := right_of_model H (h1 N N N N (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  exact ⟨⟨N, y, h1⟩, res, h2, h3 res h2, box_of_freed (h3 res h2)⟩

/-- **Enough memory implies that the run returns**, with the premises of `input_correct` and the class `oneRunB`: at every input `m < 2^63` where the
prepared source has a number `n`, the user's term is `n` by definition and no other number, and the run returns `n` with the cost. It does not need the
class `inClassFun` of the source, so it is for more programs than `returns_of_runs_word`; that the source has a number is a premise. -/
theorem input_returns {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : u.user.cfg = Middle.FrontProg.Inst.cfgK) (h : checksB fuel u = true) (hpl : plainB u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) :
    ∃ p p', Programs fuel u p p' ∧ ∀ m < 2 ^ 63, ∀ n, SrcNum p' (.app .main (.num m)) n → OnlyNum p (.app .main (.num m)) n ∧
      ∃ R A, CostObs (progC (srcOf (c.route.dsBig ds))) (.app .main (.num m)) (.num n) R A ∧ o.Returning c m n R A := by
  obtain ⟨p, p', hP, hw, H⟩ := front_num hcfg h hpl hp
  exact ⟨p, p', hP, fun m hm n hn => ⟨(H _ _ hn).1, returning_of_pure hw ho hb hc hm (H _ _ hn).2⟩⟩

/-- **Enough memory implies that the run returns**, for an accepted program `Nat → Nat` of the class `oneRunB` and every input below `2^63`. The other
premises are those of `code_total`. There are costs `R` and `A` of the program at `x` (`CostObs`: they are computed on λpure and do not depend on the
machine), and with these the run returns the number `f x`, where `f` is the function of the kernel. -/
theorem returns_total {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = Middle.FrontProg.Inst.cfgK)
    (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : Erasure.EnvView} (hcl : inClassFun k ns v u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) :
    ∃ f : ℕ → ℕ, NaturalModel.E4.Gen.Mach.KernelFun (NaturalModel.E4.Gen.Mach.classP v ns) u.src.e f ∧
      ∀ x < 2 ^ 63, ∃ R A, CostObs (progC (srcOf (c.route.dsBig ds))) (.app .main (.num x)) (.num (f x)) R A ∧ o.Returning c x (f x) R A := by
  obtain ⟨f, hf, hw, hn⟩ := pure_total hm hi hcfg h hcl hp
  exact ⟨f, hf, fun x hx => returning_of_pure hw ho hb hc hx (hn x)⟩

/-- **Enough memory implies that the run returns**, with the premises of `code_of_runs_word` and the class: as `returns_total`, with the Lean function `g` that
the source computes. -/
theorem returns_of_runs_word {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = Middle.FrontProg.Inst.cfgK)
    (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : Erasure.EnvView} (hcl : inClassFun k ns v u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) {g : ℕ → ℕ} (hr : RunsAt (NaturalModel.E4.Gen.Mach.classP v ns) u.src.e g) :
    ∀ x < 2 ^ 63, ∃ R A, CostObs (progC (srcOf (c.route.dsBig ds))) (.app .main (.num x)) (.num (g x)) R A ∧ o.Returning c x (g x) R A := by
  obtain ⟨f, hf, H⟩ := returns_total hm hi hcfg h hcl hp ho hb hc
  rwa [funext (kernelFun_eq hf hr)]

/-! ## For a reader -/

/-- **The emitted module computes `g`.** At each input `x < 2^63` the λpure program has a cost, `R` references and `A` bytes, which `costOf` computes. If
`R < 2^32`, and `A` bytes are free below the heap limit `l` and below `2^64`, then the emitted module, linked with the allocators of the model and
pure-veir's number kernels, returns `g x`: the word `box (g x)` if `g x < 2^63`, and a number object above; it leaves only the objects of this number. -/
def _root_.Hydropus.Output.Computes (c : Config) (o : Output) (g : ℕ → ℕ) : Prop :=
  ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧
    ∀ x < 2 ^ 63, (∃ R A, CostObs (progC (srcOf (c.route.dsBig o.pure))) (.app .main (.num x)) (.num (g x)) R A) ∧
      ∀ w R A, CostObs (progC (srcOf (c.route.dsBig o.pure))) (.app .main (.num x)) w R A → R < 2 ^ 32 →
        ∀ l, (q.m₀ goodLink.rt l).nextBase + A ≤ min (2 ^ 64) l →
          ∃ res, runObs (interpretSym (q.M goodLink.rt)) (.app .main (.num x)) (q.m₀ goodLink.rt l) = .ok res ∧
            NumFreed (g x) (q.m₀ goodLink.rt l) res ∧ (g x < 2 ^ 63 → res.2 = box (g x))

/-- **At a computed bound**: if `costOf` gives `R < 2^32` references and `A` bytes at `x`, the module returns `g x` at each heap limit with `A` bytes free
below `2^64`. -/
theorem _root_.Hydropus.Output.Computes.at_bound {c : Config} {o : Output} {g : ℕ → ℕ} (H : o.Computes c g) {C : PureVeir.Compiler.Compiled} {q : VBuilt}
    (hq : c.route.emitBig o.pure = some (C, q)) {x k R A : ℕ} {w : IVal} (hx : x < 2 ^ 63)
    (h : costOf (progC (srcOf (c.route.dsBig o.pure))) k (.app .main (.num x)) = some (w, R, A)) (hR : R < 2 ^ 32) {l : ℕ}
    (hA : (q.m₀ goodLink.rt l).nextBase + A ≤ min (2 ^ 64) l) :
    ∃ res, runObs (interpretSym (q.M goodLink.rt)) (.app .main (.num x)) (q.m₀ goodLink.rt l) = .ok res ∧
      NumFreed (g x) (q.m₀ goodLink.rt l) res ∧ (g x < 2 ^ 63 → res.2 = box (g x)) := by
  obtain ⟨C', q', hq', -, H⟩ := H
  rw [hq] at hq'
  cases hq'
  exact (H x hx).2 w R A (costOf_sound h) hR l hA

section
variable {κ : ℕ → Cardinal.{u}} {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} {k : Nat}
  {ns : List Name} {v : Erasure.EnvView}

/-- **The emitted module computes the function of the kernel.** All premises but the tower are computations, made once and not for each input. `f` agrees
with every numeral that the kernel gives to the source at an input (`KernelFun`, which does not say that there is one). -/
theorem word_total (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hcfg : u.user.cfg = Middle.FrontProg.Inst.cfgK)
    (h : checksB fuel u = true) (hcl : inClassFun k ns v u.src = true) (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) :
    ∃ f : ℕ → ℕ, NaturalModel.E4.Gen.Mach.KernelFun (NaturalModel.E4.Gen.Mach.classP v ns) u.src.e f ∧ o.Computes c f := by
  obtain ⟨f, hf, H⟩ := returns_total hm hi hcfg h hcl hp ho hb hc
  obtain ⟨rfl, -, C, q, hq, -, hg, ht⟩ := emit_big ho hb
  refine ⟨f, hf, C, q, hq, ht, fun x hx => ?_⟩
  obtain ⟨R, A, hC, C', q', hq', -, H⟩ := H x hx
  rw [hq] at hq'
  cases hq'
  refine ⟨⟨R, A, hC⟩, fun w R' A' hC' hR l hA => ?_⟩
  obtain ⟨-, rfl, rfl⟩ := hC.det hC'
  exact (H hR l goodLink (2 ^ 64) (goodLink_returns (Middle.Inline.Checks.gateT_linked hq hg) _) (by omega)).2

/-- **The emitted module computes the Lean function `g`**, if the source computes `g` (`RunsAt`). No premise speaks about a run of the model, and no case is
left where the module fails. -/
theorem word_of_runs (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hcfg : u.user.cfg = Middle.FrontProg.Inst.cfgK)
    (h : checksB fuel u = true) (hcl : inClassFun k ns v u.src = true) (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true)
    {g : ℕ → ℕ} (hr : RunsAt (NaturalModel.E4.Gen.Mach.classP v ns) u.src.e g) : o.Computes c g := by
  obtain ⟨f, hf, H⟩ := word_total hm hi hcfg h hcl hp ho hb hc
  rwa [funext (kernelFun_eq hf hr)]
end

end Hydropus.IO
