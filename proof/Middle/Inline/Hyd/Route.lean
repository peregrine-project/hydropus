import Middle.Inline.Hyd.Trap
import Middle.Inline.Dir.Link
import Middle.RouteRR.RcR.Driver

/-!
# The options of the route from λpure to counted code

* `Route`: the options. The default `{}` has the inliner, the jumps for self tail calls and the `Nat` functions on tagged
  words, contexts in the check of the sizes, and code for `unreach`; `Route.old K` is the route of `leanVeirMR_of_front`,
  without all five. `direct` (off) passes the arguments of closure calls in registers.
* `Route.ds`: the λpure program that the emitter gets. `Route.gate`, `Route.emit`: the gate and the emitter.
* `Route.Correct`: the conclusion for the built module. `Route.correct`: it holds, from the value of the λpure program.
* `Route.text`: what a driver writes: a text only after the gate, and only if VeIR reads the built module from it.
  `Route.text_ok`: a text gives every premise on the emitter's side but the bound on the run of the program after the passes
  (`BudgetR (r.ds ds)`) and `wcheck ds`, which the front's theorem gives. The gate accepts some programs without a value; the
  theorems say nothing about them.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof.RcRlink
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E

namespace Middle.Inline.Hyd

open Middle.Inline.Tag Middle.Inline.Dir
open Middle.RouteRR.Rc0 (RcRt eV srcDs)
open Middle.RouteRR.RcM (VBuilt buildC buildModule checkedText FewFuncs)
open Middle.RouteRR.RcR (cntR rcCheckR0 BudgetR VeirNumMR0 emitBuildRCR0 checkedText_ok)
open PureVeir.Proof.RcLink (ovfOf)

/-- **The options of the route.** -/
structure Route where
  /-- The shrink reducer and the checked optimiser on λpure, with its options; `none`: neither of them. -/
  inl : Option Opt.Opts := some {}
  /-- Self tail calls are jumps, also behind a change of a count. -/
  loops : Bool := true
  /-- The kind of the emitter with borrowed parameters, reset and reuse. The default has the fewest instructions on the
  corpus. -/
  kind : Kd := .br
  /-- The `Nat` functions of the module compute on the tagged words (pure-veir `natTag`). -/
  natTag : Bool := true
  /-- The gate checks the sizes of the objects also with contexts, `FlowC.sizeK`. It changes no text: it only
  accepts more programs. -/
  contexts : Bool := true
  /-- `unreach` is replaced by code of the fragment that is counted, `Trap.trapW`. Without it, the gate rejects
  every program with `unreach` in a reached function. -/
  trap : Bool := true
  /-- A saturated call of a closure of arity 1 to 8 passes its arguments in registers (pure-veir `dirMod`). The pass
  comes before the jumps and `natTag` (`Middle/Inline/Dir/Defs.lean`). If it cannot read a companion, or
  a function other than `pg_apply_1` calls through a pointer, the module is the one without the option (`dirWhy`). -/
  direct : Bool := false

/-- The route without the inliner. -/
def Route.old (K : Kd) : Route :=
  { inl := none, loops := false, kind := K, natTag := false, contexts := false, trap := false }

/-- The names of the options in the driver; `hyd` is its default, and each other name
leaves out or changes one thing. The old settings keep their names
(`Middle.RouteRR.RcR.kindOf`). -/
def Route.ofKind : String → Option Route
  | "hyd" => some {}
  | "hyd-brn" => some { kind := .brn }
  | "hyd-brd" => some { kind := .brd }
  | "hyd-noloop" => some { loops := false }
  | "hyd-noinl" => some { inl := none }
  | "hyd-notag" => some { natTag := false }
  | "hyd-direct" => some { direct := true }
  | "hyd-nodirect" => some { direct := false }
  | _ => none

/-- The λpure program after the inliner. -/
def Route.inlDs (r : Route) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  match r.inl with
  | some o => hydDs o ds
  | none => ds

/-- The λpure program that the emitter gets. -/
def Route.ds (r : Route) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  match r.trap with
  | true => Trap.trapW (r.inlDs ds)
  | false => r.inlDs ds

theorem Route.ds_num {r : Route} {ds : Array (Decl .impure)} {n : Nat} (h : PureN.Eval ds n) :
    PureN.Eval (r.ds ds) n := by
  have h1 : PureN.Eval (r.inlDs ds) n := by
    unfold Route.inlDs
    split
    · exact hydDs_num h
    · exact h
  unfold Route.ds
  split
  · exact Trap.trapW_num h1
  · exact h1

theorem Route.ds_wcheck {r : Route} {ds : Array (Decl .impure)} (h : wcheck ds = true) : wcheck (r.ds ds) = true := by
  have h1 : wcheck (r.inlDs ds) = true := by
    unfold Route.inlDs
    split
    · exact hydDs_wcheck h
    · exact h
  unfold Route.ds
  split
  · exact Trap.trapW_wcheck h1
  · exact h1

/-- The gate on the λpure program that the emitter gets. -/
def Route.gateP (r : Route) (ds : Array (Decl .impure)) : Bool :=
  if r.direct then rcCheckDir r.contexts r.natTag r.loops r.kind ds else rcCheckTag r.contexts r.natTag r.loops r.kind ds

/-- **The gate**: the check of the counted program, and of the functions with direct calls, with jumps and with `natTag`. -/
def Route.gate (r : Route) (ds : Array (Decl .impure)) : Bool := r.gateP (r.ds ds)

/-- **The passes, the emitter, the direct calls, the jumps, `natTag`, and `buildModule`.** -/
def Route.emit (r : Route) (ds : Array (Decl .impure)) : Option VBuilt :=
  emitBuildD r.direct r.natTag r.loops r.kind (r.ds ds)

/-- The functions of the module that the model runs; `pg_inc` and `pg_dec` are not among them, the model has them itself. With
`direct` their text depends on the output of the emitter: a companion of arity 1 to 8 gets a number of registers that no function
with a scalar in its signature has, a companion of larger arity keeps its one parameter, and if the pass does not apply
(`dirWhy`) the functions are those without the option. Without an output (`.error`) there is no module, and the value is a
convention. -/
def Route.table (r : Route) (ds : Array (Decl .impure)) : List (ByteArray × MFunc) :=
  if r.direct then match emitR eV LcnfProof.PassB.mainName (srcDs (r.ds ds)) r.kind with
    | .ok C => tableTD true r.natTag r.loops C (cntR r.kind (r.ds ds))
    | .error _ => tableT r.natTag r.loops (cntR r.kind (r.ds ds))
  else tableT r.natTag r.loops (cntR r.kind (r.ds ds))

/-- With jumps, the linked multiplication does not read the numbers of the stack frames. Not a premise of the theorems: it
selects the stronger form of the model in `Route.Correct`. -/
def Route.Linked (r : Route) (rt : RcRt) : Prop := r.loops = true → MulFree rt

/-- **The conclusion at the options `r`**: for **every** linked side and heap limit, VeIR's run of the built module `q`
returns the box of `n` and frees every heap object that it allocated, or the model fails at every fuel and level.

In the model, the multiplication of large factors is the linked function where it answers as the pure one (`mulOf`): with the
box of a product below `2^63` and the memory unchanged. For a linked side with `Linked` it is the linked function itself
(`ovfOf`), as in the inliner, which may also leave dead objects. -/
def Route.Correct (r : Route) (ds : Array (Decl .impure)) (q : VBuilt) (n : Nat) : Prop :=
  ∀ (l : Nat) (rt : RcRt), VeirNumK (mulOf (q.M rt)) (r.table ds) rt l q n ∧
    (r.Linked rt → VeirNumK (ovfOf (q.M rt)) (r.table ds) rt l q n)

/-- Without `direct` the conclusion speaks about `tableT`. -/
theorem Route.correct_nodirect {r : Route} (hd : r.direct = false) {ds : Array (Decl .impure)} {q : VBuilt} {n : Nat} :
    r.Correct ds q n ↔ ∀ (l : Nat) (rt : RcRt),
      VeirNumT (mulOf (q.M rt)) r.natTag r.loops rt l (cntR r.kind (r.ds ds)) q n ∧
      (r.Linked rt → VeirNumT (ovfOf (q.M rt)) r.natTag r.loops rt l (cntR r.kind (r.ds ds)) q n) := by
  have ht : r.table ds = tableT r.natTag r.loops (cntR r.kind (r.ds ds)) := by simp [Route.table, hd]
  unfold Route.Correct
  rw [ht]
  rfl

/-- **From the λpure program to VeIR, for all options.** -/
theorem Route.correct {r : Route} {ds : Array (Decl .impure)} {q : VBuilt} {n : Nat} (hm : PureN.Eval ds n)
    (hw : wcheck ds = true) (hk : r.gate ds = true) (hq : r.emit ds = some q) (hl : FewFuncs q)
    (hcost : BudgetR (r.ds ds)) : r.Correct ds q n := by
  cases hd : r.direct with
  | false =>
    simp only [Route.gate, Route.gateP, hd] at hk
    simp only [Route.emit, hd, emitBuildD_off] at hq
    exact (Route.correct_nodirect hd).2 fun _ rt =>
      veirNumT_of_pure rt (r.ds_num hm) (r.ds_wcheck hw) (by simpa using hk) hq hl hcost
  | true =>
    simp only [Route.gate, Route.gateP, hd, ite_true] at hk
    simp only [Route.emit, hd] at hq
    obtain ⟨C, hC, -⟩ := emitBuildD_ok hq
    have ht : r.table ds = tableTD true r.natTag r.loops C (cntR r.kind (r.ds ds)) := by
      simp only [Route.table, hd, ite_true, hC]
    intro l rt
    rw [ht]
    exact veirNumK_of_pure rt (r.ds_num hm) (r.ds_wcheck hw) hk hC hq hl hcost

/-- Without `natTag` and `direct` the second part is the conclusion of the inliner. -/
theorem Route.correct_notag {r : Route} (hr : r.natTag = false) (hd : r.direct = false) {ds : Array (Decl .impure)}
    {q : VBuilt} {n : Nat} (h : r.Correct ds q n) :
    ∀ (l : Nat) (rt : RcRt), r.Linked rt → VeirNumL r.loops rt l (cntR r.kind (r.ds ds)) q n := by
  intro l rt hL
  have := ((Route.correct_nodirect hd).1 h l rt).2 hL
  rw [hr] at this
  exact veirNumT_off.1 this

/-- At the old options the conclusion is that of `leanVeirMR_of_front`. -/
theorem Route.correct_old {K : Kd} {ds : Array (Decl .impure)} {q : VBuilt} {n : Nat} :
    (Route.old K).Correct ds q n ↔ ∀ (l : Nat) (rt : RcRt), VeirNumMR0 rt l (cntR K ds) q n := by
  constructor
  · intro h l rt
    exact veirNumL_false.1 (Route.correct_notag rfl rfl h l rt fun h => by cases h)
  · intro h l rt
    have h1 : VeirNumT (ovfOf (q.M rt)) false false rt l (cntR K ds) q n := veirNumT_off.2 (veirNumL_false.2 (h l rt))
    exact ⟨veirNumT_pure h1, fun _ => h1⟩

/-- At the old options the gate is the old one. -/
theorem Route.gate_old {K : Kd} {ds : Array (Decl .impure)} : (Route.old K).gate ds = rcCheckR0 K ds := by
  simp [Route.gate, Route.gateP, Route.old, Route.ds, Route.inlDs, rcCheckTag, rcCheckC_off]

/-- **The text of the route.** There is no way to switch the gate off. -/
def Route.text (r : Route) (ds : Array (Decl .impure)) : Except String String :=
  let ds' := r.ds ds
  if r.gateP ds' then
    match emitR eV LcnfProof.PassB.mainName (srcDs ds') r.kind with
    | .ok C =>
      if noMulB C then
        let C' := modD r.direct r.natTag r.loops C
        if C'.module.funcs.length < 2 ^ 59 then checkedText C' else .error "too many functions"
      else .error "the module defines the linked multiplication"
    | .error e => .error s!"emitter: {e}"
  else .error "the gate rejects the program"

/-- **A written text passed the gate**, and it is the text of the module that the theorem speaks about. -/
theorem Route.text_ok {r : Route} {ds : Array (Decl .impure)} {txt : String} (h : r.text ds = .ok txt) :
    r.gate ds = true ∧ ∃ q : VBuilt, r.emit ds = some q ∧ FewFuncs q ∧ txt = q.C.module.print := by
  unfold Route.text at h
  dsimp only at h
  split at h
  · rename_i hk
    refine ⟨hk, ?_⟩
    split at h
    · rename_i C hC
      split at h
      · rename_i hn
        split at h
        · rename_i hl
          obtain ⟨h1, b, hb⟩ := checkedText_ok h
          refine ⟨⟨modD r.direct r.natTag r.loops C, b⟩, ?_, hl, h1⟩
          unfold Route.emit emitBuildD
          rw [hC]
          simp only [hn, ite_true, buildC, hb]
        · cases h
      · cases h
    · cases h
  · cases h

/-- **The theorem of a written text**, from the value of the λpure program. -/
theorem Route.text_correct {r : Route} {ds : Array (Decl .impure)} {txt : String} {n : Nat} (hm : PureN.Eval ds n)
    (hw : wcheck ds = true) (h : r.text ds = .ok txt) (hcost : BudgetR (r.ds ds)) :
    ∃ q : VBuilt, txt = q.C.module.print ∧ r.Correct ds q n := by
  obtain ⟨hk, q, hq, hl, ht⟩ := Route.text_ok h
  exact ⟨q, ht, r.correct hm hw hk hq hl hcost⟩

end Middle.Inline.Hyd
