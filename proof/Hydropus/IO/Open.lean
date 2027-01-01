import Hydropus.IO.FrontPrep
import Hydropus.IO.Log

/-!
# The theorems for programs with input

**No proof is open.** `input_correct` and `tree_correct` are proved from `front_num` (`FrontPrep.lean`), `passes_num` (`Passes.lean`),
`pureNum_counted` (`Counted.lean`), `model_num` (`ModelNum.lean`), `model_drive` (`ModelDrive.lean`) and `runs_of_model` (`Link.lean`).

* `front_num`: from Lean to λpure, for observations. `compile_correct` is the observation `main`.
* `back_num`, `back_drive`: from λpure to VeIR, from the two theorems on the model.
* `input_correct`: a function `Nat → Nat`, compiled once, is right at every input.
* `tree_correct`: for every list of responses the compiled program and the source give the same operations in the same order and the same result.
* `tree_log`: if the run fails on the model, the operations before this failure are the first ones of the source, and the module performs them first
  (`Log.lean`).

**Computed premises**: `checksB`, `kernelPure`, `emit`, `o.whole` (with the option `io` the same as `o.big`: `emit_whole`), and the form of the main term (`isFunB` or `kitOf` for the
user's, `plainB` for the prepared one: no constructor, `casesOn`, recursor or quotient function), all without the input. **Not computed**: that the source has
the numbers in question (`SrcNum`), as in `compile_correct`, and that these numbers are below `2^63` (`SmallTrace`).

**The source term is the prepared one.** `SrcNum p'` speaks of the program `p'` that the compiler prepared (`u.src`), not of the user's. The conclusion about the
user's program `p` is `OnlyNum p`: its observation is this number by definition, and no other. For replaced functions (`@[csimp]`) see `Programs`.

**Assumed of the machine code** (`NumLink`): the two allocators and the seven kernels for large numbers that are linked to the module meet their contracts. The
theorems hold for every linked side `L` with these contracts; that the C code or the binary meets them is not proved here.

**Assumed of the driver**: that it is `runObs` or `drive`: that it makes these calls in this order, passes tagged words, refuses a response of `2^63` or
more, does not write to memory, performs an operation when `ask` has given it, and passes its response. A driver that prints a result of `2^63` or more
also reads the digits of a number object and releases it; the theorems do not cover these two steps.

**Failure.** `Output.Runs` says for each heap limit `l`, and each linked side: the driver returns with the stated result on the module, or on the model an operation
fails at every bound. Which of the two holds may differ from one limit to another. **No theorem shows that a run returns**, for a program or for a limit. What the
module does after the point where the model fails is not said.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec
open Middle.FrontProg.Inst
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)

namespace Hydropus.IO

/-! ## From λpure to VeIR, by `Link.lean` -/

/-- **From λpure to VeIR for one observation** (`Route.correctBig` is the case `main`). -/
theorem back_num {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {a : Obs} {n : Nat}
    (hd : r.direct = false) (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true)
    (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q) (hg : Middle.Inline.Checks.gateT r ds C = true)
    (hs : a.Small) (hw : E2E.NatW.wcheck (r.dsBig ds) = true) (h : PureNum (r.dsBig ds) a n) :
    Runs r ds C q (fun call => runObs call a) (NumFreed n) :=
  runs_of_model hd hk hq hl hg (fun _ _ L m x hm H => (runObs_link L a m x hm H).1) (model_num hd hk hq hl hg hs hw h)

/-- **From λpure to VeIR for the driver of a kit.** -/
theorem back_drive {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {rs : List Nat}
    {ops : List (Nat × Nat)} {res : Option Nat} (hd : r.direct = false)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : Middle.Inline.Checks.gateT r ds C = true) (hs : SmallTrace rs ops res) (hw : E2E.NatW.wcheck (r.dsBig ds) = true)
    (h : Trace (PureNum (r.dsBig ds)) .start rs ops res) :
    Runs r ds C q (fun call => drive call rs) (KitFreed ops res) :=
  runs_of_model hd hk hq hl hg (fun _ _ L _ _ hm H => drive_link L hm H) (model_drive hd hk hq hl hg hs hw h)

/-! ## The theorems -/

theorem route_direct (c : Config) : c.route.direct = false := by unfold Config.route; split <;> rfl

/-- The passes on λpure keep the check of the names. -/
theorem dsBig_wcheck {r : Route} {ds : Array (Decl .impure)} (h : E2E.NatW.wcheck ds = true) : E2E.NatW.wcheck (r.dsBig ds) = true :=
  Middle.Inline.Hyd.Route.dsBig_ind (r := r) (M := fun d => E2E.NatW.wcheck d = true) fun _ => Middle.Inline.Hyd.Route.pureDs_wcheck h

/-- What an output that is a whole module for numbers of any size has passed. With the option `io` each module with its own number functions is one
(`emit_whole`). -/
theorem emit_big {c : Config} {ds : Array (Decl .impure)} {o : Output} (ho : emit c ds = .ok o) (hb : o.whole = true) :
    o.pure = ds ∧ Middle.Inline.Tag.rcCheckB c.route.kind (c.route.dsBig ds) = true ∧
      ∃ C q, c.route.emitBig ds = some (C, q) ∧ FewFuncs q ∧ Middle.Inline.Checks.gateT c.route ds C = true ∧ o.text = q.C.module.print := by
  obtain ⟨rfl, ⟨-, hb', -⟩ | ⟨-, -, -, ht⟩ | ⟨hb', -⟩⟩ := emit_ok ho
  · rw [hb'] at hb; cases hb
  · obtain ⟨hk, C, q, hq, hl, hg, ht⟩ := Middle.Inline.Checks.bigTextT_ok ht
    exact ⟨rfl, hk, C, q, hq, hl, hg, (Middle.Inline.Checks.printT_ok (Middle.Inline.Checks.emitBig_built hq).2 ht).1⟩
  · rw [hb'] at hb; cases hb

/-- **(a) A program with an input.** The main term of the user's source is a constant of the type `Nat → Nat` (`_ht`, computed). It is compiled once, to the
text of `o`; `e` is the main term of the **prepared** program `p'`. At **every** input `m` below `2^63`: if `e m` evaluates to the number `n`, then

* the user's term at `m` is `n` by definition and no other number (`OnlyNum p`);
* for each heap limit, and all linked allocators and kernels that meet their contracts (`NumLink`, assumed and not proved): the driver that calls `main` and
  applies the closure to `m` gets the number `n`, of any size, and leaves only its objects; or an operation of the model fails at every bound.

No theorem shows that a run returns: for a given program and limit the second case may be the one that holds.

For `n` of `2^63` or more the driver gets a pointer to a number object. It has to read the digits and to release the object, and this theorem ends before
these two steps. An input of `2^63` or more is an object and not a tagged word. It comes in parts, as responses in `tree_correct`. -/
theorem input_correct {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : u.user.cfg = cfgK) (_ht : isFunB u.user = true) (h : checksB fuel u = true) (hpl : plainB u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ p p', Programs fuel u p p' ∧ ∀ m < 2 ^ 63, ∀ n, SrcNum p' (.app .main (.num m)) n →
      OnlyNum p (.app .main (.num m)) n ∧ o.Runs c (fun call => runObs call (.app .main (.num m))) (NumFreed n) := by
  obtain ⟨p, p', hP, hw, H⟩ := front_num hcfg h hpl hp
  refine ⟨p, p', hP, fun m hm n hn => ?_⟩
  obtain ⟨h1, h2⟩ := H _ _ hn
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  exact ⟨h1, C, q, hq, ht, back_num (route_direct c) hk hq hl hg ⟨trivial, hm⟩ (dsBig_wcheck hw) (passes_num h2)⟩

/-- **(b) A program with operations.** The main term of the user's source is `kit t`, after unfolding definitions (`_ht`, computed). For **every** list of
responses `rs`: if the **prepared** program `p'` gives the operations `ops` and the result `res`, and the numbers that pass are below `2^63` (`SmallTrace`), then

* the user's program gives them by definition, and no others (`OnlyNum p`);
* for each heap limit, and all linked allocators and kernels that meet their contracts (`NumLink`, assumed and not proved): the driver gets the same operations in
  the same order and the same result from the module, and leaves no object; or an operation of the model fails at every bound. `tree_log` says which
  operations were performed then.

No theorem shows that a run returns: for a given program and limit the second case may be the one that holds.

`res = none` says that the program waits for a response after the last operation of `ops`. `Trace.unique`: there is one such pair.

The operations are those of the observations `ask` and `next` of the main term. That these are the operations of `t` is `askTrace_eq`, a theorem in Lean about
`kit t`; no theorem links it to `Trace (SrcNum p')`, a statement about the typed environment. -/
theorem tree_correct {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} {t : Lean.Expr}
    (hcfg : u.user.cfg = cfgK) (_ht : kitOf u.user = some t) (h : checksB fuel u = true) (hpl : plainB u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ p p', Programs fuel u p p' ∧ ∀ rs ops res, Trace (SrcNum p') .start rs ops res → SmallTrace rs ops res →
      Trace (OnlyNum p) .start rs ops res ∧ o.Runs c (fun call => drive call rs) (KitFreed ops res) := by
  obtain ⟨p, p', hP, hw, H⟩ := front_num hcfg h hpl hp
  refine ⟨p, p', hP, fun rs ops res hT hs => ?_⟩
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  exact ⟨hT.mono (fun a n _ hn => (H a n hn).1) .start, C, q, hq, ht, back_drive (route_direct c) hk hq hl hg hs
    (dsBig_wcheck hw) (hT.mono (fun a n _ hn => passes_num (H a n hn).2) .start)⟩

/-- **(b) for a run that fails on the model**, with the premises of `tree_correct`; the trace is again that of the **prepared** program `p'`. For each heap limit,
and all linked allocators and kernels that meet their contracts (`NumLink`, assumed and not proved), the driver performs exactly `ops` on the module, or it fails
on the model at every bound. "Fails" is a failure of the model, not of the module. The operations that the driver had performed when the model failed are the first
ones of the source, and the driver performs them on the module too, before any other (`LogRuns`).

**This bounds the operations of the module from below only**: after them the module may do anything, also perform operations that the source does not have. They
can be none: no theorem shows that a run returns, or how far it comes. -/
theorem tree_log {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} {t : Lean.Expr}
    (hcfg : u.user.cfg = cfgK) (_ht : kitOf u.user = some t) (h : checksB fuel u = true) (hpl : plainB u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ p p', Programs fuel u p p' ∧ ∀ rs ops res, Trace (SrcNum p') .start rs ops res → SmallTrace rs ops res →
      ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ LogRuns c.route o.pure C q rs ops res := by
  obtain ⟨p, p', hP, hw, H⟩ := front_num hcfg h hpl hp
  refine ⟨p, p', hP, fun rs ops res hT hs => ?_⟩
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  exact ⟨C, q, hq, ht, log_of_trace (route_direct c) hk hq hl hg hs
    (dsBig_wcheck hw) (hT.mono (fun a n _ hn => passes_num (H a n hn).2) .start)⟩

end Hydropus.IO
