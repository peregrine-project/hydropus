import Middle.Inline.Hyd.Trap
import Middle.Inline.Hyd.CutSel
import Middle.Inline.Spec.Pass
import Middle.Inline.Accept.CopyPass
import Middle.Inline.Dir.Link
import Middle.RouteRR.RcR.Driver
import Middle.Shrink.Red.Box

/-!
# The options of the route from λpure to counted code

* `Route`: the options. The default `{}` has the inliner with copies for function arguments (`spec`), the jumps for self tail calls and the `Nat` functions on tagged
  words, code for `unreach`, and `cut`; `Route.old K` is the route of `leanVeirMR_of_front`, without all six and without the optional λ□ passes (`box`, on by default). `direct` (off) passes the arguments of closure calls in registers.
* `Route.ds`: the λpure program that the emitter gets. `Route.gate`, `Route.emit`: the gate and the emitter.
* `Route.Correct`: the conclusion for the built module. `Route.correct`: it holds, from the value of the λpure program.
* `Route.text`: what a driver writes: a text only after the gate, and only if VeIR reads the built module from it.
  `Route.text_ok`: a text gives every premise on the emitter's side but `wcheck ds`, which the front's theorem gives. The gate
  accepts some programs without a value; the theorems say nothing about them.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof.RcRlink
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E

namespace Middle.Inline.Hyd

open Middle.Inline.Tag Middle.Inline.Dir
open Middle.RouteRR.Rc0 (RcRt eV)
open Middle.RouteRR.RcM (VBuilt buildC buildModule checkedText FewFuncs)
open Middle.RouteRR.RcR (srcDs cntR rcCheckR0 VeirNumMR0 emitBuildRCR0 checkedText_ok)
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
  /-- `unreach` is replaced by code of the fragment that is counted, `Trap.trapW`. -/
  trap : Bool := true
  /-- A saturated call of a closure of arity 1 to 8 passes its arguments in registers (pure-veir `dirMod`). The pass
  comes before the jumps and `natTag` (`Middle/Inline/Dir/Defs.lean`). If it cannot read a companion, or
  a function other than `pg_apply_1` calls through a pointer, the module is the one without the option (`dirWhy`). -/
  direct : Bool := false
  /-- The rounds of copies for function arguments, with the inliner (`Spec.specHydDs`); `0`: no copies. If the gate rejects the program
  with the copies, the route takes the one without them (`Route.ds`). -/
  spec : Nat := 8
  /-- A call in tail position that cannot come back to its caller is no tail call where that makes a parameter borrowed (`Cut.cutTails`): then a loop
  that only reads a list does not count its cells. -/
  cut : Bool := true
  /-- The optional λ□ passes (`Middle/Shrink/Red/Box.lean`): calls of the operations of known instances, types with one kept field
  as that field, and closed fixpoints as constants. They come before λpure, so the functions of this file from a λpure program (`Route.ds`, `Route.text`) do not read
  this field: the fronts do (`Route.frontText`, `lcnfProgram`, `Hydropus.lboxFile`). -/
  box : Middle.Red.BoxOpts := {}
  /-- The names of passes on λpure that are left out (`Passes.items`, `Passes.backItems`), also in the rounds. The theorems hold for every choice. -/
  without : List String := []

/-- The route without the inliner and without the optional λ□ passes. -/
def Route.old (K : Kd) : Route :=
  { inl := none, loops := false, kind := K, natTag := false, trap := false, spec := 0, cut := false, box := .off, without := ["copyprop"] }

/-- The names of the options in the driver; `hyd` is its default, and each other name
leaves out or changes one thing. The old settings keep their names
(`Middle.RouteRR.RcR.kindOf`). -/
def Route.ofKind : String → Option Route
  | "hyd" => some {}
  | "hyd-brn" => some { kind := .brn }
  | "hyd-brd" => some { kind := .brd }
  | "hyd-nojp" => some { kind := Kd.br.noJp }
  | "hyd-noloop" => some { loops := false }
  | "hyd-noinl" => some { inl := none }
  | "hyd-notag" => some { natTag := false }
  | "hyd-noinst" => some { box := { inst := false } }
  | "hyd-nofix" => some { box := { fixConst := false } }
  | "hyd-noone" => some { box := { oneField := false } }
  | "hyd-nobox" => some { box := .off }
  | "hyd-direct" => some { direct := true }
  | "hyd-nodirect" => some { direct := false }
  | "hyd-nospec" => some { spec := 0 }
  | "hyd-nocut" => some { cut := false }
  | "hyd-nopush" => some { inl := some { push := false } }
  | "hyd-noknown" => some { inl := some { known := false } }
  | "hyd-nomoves" => some { inl := some { push := false, known := false } }
  | "hyd-nosink" => some { inl := some { sink := false } }
  | "hyd-joincall" => some { inl := some { joinCall := true } }
  | "hyd-nojoincall" => some { inl := some { joinCall := false } }
  | _ => none

/-- The passes on λpure that the options ask for, before `without`: `copyprop`, which every route has since the emitter has no code for a copy, the optimiser with the copies
of `r.spec` rounds, `trap` and `cut`. -/
def Route.allItems (r : Route) : List Passes.Item :=
  .cons (.one Accept.copyprop) ((match r.inl with
    | some o => Passes.items r.spec o
    | none => List.nil) ++ Passes.backItems r.trap r.cut)

/-- **The passes on λpure of the route.** -/
def Route.items (r : Route) : List Passes.Item := Passes.without r.without r.allItems

/-- **The λpure program after the passes.** -/
def Route.pureDs (r : Route) (ds : Array (Decl .impure)) : Array (Decl .impure) := Passes.runPasses {} (Passes.itemsPasses r.items) ds

/-- The gate on the λpure program that the emitter gets. -/
def Route.gateP (r : Route) (ds : Array (Decl .impure)) : Bool :=
  if r.direct then rcCheckDir r.natTag r.loops r.kind ds else rcCheckTag r.natTag r.loops r.kind ds

/-- The λpure program that the emitter gets: the one with the copies if the gate accepts it, else the one without them. So the gate accepts
every program that it accepts without copies. -/
def Route.ds (r : Route) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  if r.spec = 0 then r.pureDs ds else
    let ds' := r.pureDs ds
    if r.gateP ds' then ds' else { r with spec := 0 }.pureDs ds

theorem Route.pureDs_num {r : Route} {ds : Array (Decl .impure)} {n : Nat} (h : PureN.Eval ds n) :
    PureN.Eval (r.pureDs ds) n := Passes.runPasses_returns _ _ h

theorem Route.pureDs_wcheck {r : Route} {ds : Array (Decl .impure)} (h : wcheck ds = true) : wcheck (r.pureDs ds) = true :=
  Passes.runPasses_wcheck _ _ h

/-- What holds with and without the copies holds for the program that the emitter gets. -/
theorem Route.ds_ind {r : Route} {ds : Array (Decl .impure)} {M : Array (Decl .impure) → Prop} (h : ∀ r : Route, M (r.pureDs ds)) :
    M (r.ds ds) := by
  unfold Route.ds
  dsimp only
  split
  · exact h r
  · split
    · exact h r
    · exact h _

theorem Route.ds_num {r : Route} {ds : Array (Decl .impure)} {n : Nat} (h : PureN.Eval ds n) : PureN.Eval (r.ds ds) n :=
  Route.ds_ind (M := fun d => PureN.Eval d n) fun _ => Route.pureDs_num h

theorem Route.ds_wcheck {r : Route} {ds : Array (Decl .impure)} (h : wcheck ds = true) : wcheck (r.ds ds) = true :=
  Route.ds_ind (M := fun d => wcheck d = true) fun _ => Route.pureDs_wcheck h

/-- **The gate**: the check of the counted program, and of the functions with direct calls, with jumps and with `natTag`. -/
def Route.gate (r : Route) (ds : Array (Decl .impure)) : Bool := r.gateP (r.ds ds)

/-- `Route.ds` and `Route.gate` together: the gate is slow, and here it runs once on each program. -/
def Route.dsGate (r : Route) (ds : Array (Decl .impure)) : Array (Decl .impure) × Bool :=
  let ds' := r.pureDs ds
  if r.gateP ds' then (ds', true) else if r.spec = 0 then (ds', false) else
    let ds₀ := { r with spec := 0 }.pureDs ds
    (ds₀, r.gateP ds₀)

theorem Route.dsGate_eq (r : Route) (ds : Array (Decl .impure)) : r.dsGate ds = (r.ds ds, r.gate ds) := by
  unfold Route.dsGate Route.gate Route.ds
  dsimp only
  by_cases h1 : r.gateP (r.pureDs ds) = true <;> by_cases h2 : r.spec = 0 <;> simp [h1, h2]

/-- **The copies cost no program**: what the gate accepts without them, it accepts with them. -/
theorem Route.gate_spec {r : Route} {ds : Array (Decl .impure)} (h : { r with spec := 0 }.gate ds = true) : r.gate ds = true := by
  unfold Route.gate Route.ds at h ⊢
  rw [if_pos rfl] at h
  dsimp only
  split
  · rename_i h0
    have e : { r with spec := 0 } = r := by cases r; cases h0; rfl
    rwa [e] at h
  · split
    · assumption
    · exact h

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

/-- **The conclusion at the options `r`**: for **every** linked side and every start memory (`FromStart`: VeIR's own with any heap limit, or any memory with the three invariants), VeIR's
run of the built module `q` returns the box of `n` and frees every heap object that it allocated, or the model fails at every fuel and level.

The module multiplies itself if the product is below `2^63` (`PureVeir.Proof.run_mul`) and calls the linked function if not. In the
model, the linked function counts where it answers as the pure one (`mulOf`): with the
box of a product below `2^63` and the memory unchanged. For a linked side with `Linked` it is the linked function itself
(`ovfOf`), as in the inliner, which may also leave dead objects.

The model fails where the allocator refuses a request. An object that gets its `2^32`-th reference is such a case: `pg_inc` then asks
the allocator for `2^64 - 1` bytes. -/
def Route.Correct (r : Route) (ds : Array (Decl .impure)) (q : VBuilt) (n : Nat) : Prop :=
  ∀ (rt : RcRt) (μ : Veir.MemoryState), FromStart (q.M rt) μ → VeirNumK (mulOf (q.M rt)) (r.table ds) rt μ q n ∧
    (r.Linked rt → VeirNumK (ovfOf (q.M rt)) (r.table ds) rt μ q n)

/-- The conclusion from VeIR's own start memory only, for every heap limit. It is the form before other starts were covered. -/
def Route.CorrectOwn (r : Route) (ds : Array (Decl .impure)) (q : VBuilt) (n : Nat) : Prop :=
  ∀ (l : Nat) (rt : RcRt), VeirNumK (mulOf (q.M rt)) (r.table ds) rt (q.m₀ rt l) q n ∧
    (r.Linked rt → VeirNumK (ovfOf (q.M rt)) (r.table ds) rt (q.m₀ rt l) q n)

theorem Route.Correct.own {r : Route} {ds : Array (Decl .impure)} {q : VBuilt} {n : Nat} (h : r.Correct ds q n) : r.CorrectOwn ds q n :=
  fun l rt => h rt _ (.own _ l)

/-- Without `direct` the conclusion speaks about `tableT`. -/
theorem Route.correct_nodirect {r : Route} (hd : r.direct = false) {ds : Array (Decl .impure)} {q : VBuilt} {n : Nat} :
    r.Correct ds q n ↔ ∀ (rt : RcRt) (μ : Veir.MemoryState), FromStart (q.M rt) μ →
      VeirNumT (mulOf (q.M rt)) r.natTag r.loops rt μ (cntR r.kind (r.ds ds)) q n ∧
      (r.Linked rt → VeirNumT (ovfOf (q.M rt)) r.natTag r.loops rt μ (cntR r.kind (r.ds ds)) q n) := by
  have ht : r.table ds = tableT r.natTag r.loops (cntR r.kind (r.ds ds)) := by simp [Route.table, hd]
  unfold Route.Correct
  rw [ht]
  rfl

theorem Route.correctOwn_nodirect {r : Route} (hd : r.direct = false) {ds : Array (Decl .impure)} {q : VBuilt} {n : Nat} :
    r.CorrectOwn ds q n ↔ ∀ (l : Nat) (rt : RcRt),
      VeirNumT (mulOf (q.M rt)) r.natTag r.loops rt (q.m₀ rt l) (cntR r.kind (r.ds ds)) q n ∧
      (r.Linked rt → VeirNumT (ovfOf (q.M rt)) r.natTag r.loops rt (q.m₀ rt l) (cntR r.kind (r.ds ds)) q n) := by
  have ht : r.table ds = tableT r.natTag r.loops (cntR r.kind (r.ds ds)) := by simp [Route.table, hd]
  unfold Route.CorrectOwn
  rw [ht]
  rfl

/-- **From the λpure program to VeIR, for all options.** -/
theorem Route.correct {r : Route} {ds : Array (Decl .impure)} {q : VBuilt} {n : Nat} (hm : PureN.Eval ds n)
    (hw : wcheck ds = true) (hk : r.gate ds = true) (hq : r.emit ds = some q) (hl : FewFuncs q) :
    r.Correct ds q n := by
  cases hd : r.direct with
  | false =>
    simp only [Route.gate, Route.gateP, hd] at hk
    simp only [Route.emit, hd, emitBuildD_off] at hq
    exact (Route.correct_nodirect hd).2 fun rt _ hμ =>
      veirNumT_of_pure rt hμ (r.ds_num hm) (r.ds_wcheck hw) (by simpa using hk) hq hl
  | true =>
    simp only [Route.gate, Route.gateP, hd, ite_true] at hk
    simp only [Route.emit, hd] at hq
    obtain ⟨C, hC, -⟩ := emitBuildD_ok hq
    have ht : r.table ds = tableTD true r.natTag r.loops C (cntR r.kind (r.ds ds)) := by
      simp only [Route.table, hd, ite_true, hC]
    intro rt μ hμ
    rw [ht]
    exact veirNumK_of_pure rt hμ (r.ds_num hm) (r.ds_wcheck hw) hk hC hq hl

/-- Without `natTag` and `direct` the second part is the conclusion of the inliner. -/
theorem Route.correct_notag {r : Route} (hr : r.natTag = false) (hd : r.direct = false) {ds : Array (Decl .impure)}
    {q : VBuilt} {n : Nat} (h : r.CorrectOwn ds q n) :
    ∀ (l : Nat) (rt : RcRt), r.Linked rt → VeirNumL r.loops rt l (cntR r.kind (r.ds ds)) q n := by
  intro l rt hL
  have := ((Route.correctOwn_nodirect hd).1 h l rt).2 hL
  rw [hr] at this
  exact veirNumT_off.1 this

/-- At the old options the conclusion from VeIR's own start is that of `leanVeirMR_of_front`. -/
theorem Route.correct_old {K : Kd} {ds : Array (Decl .impure)} {q : VBuilt} {n : Nat} :
    (Route.old K).CorrectOwn ds q n ↔ ∀ (l : Nat) (rt : RcRt), VeirNumMR0 rt l (cntR K ds) q n := by
  constructor
  · intro h l rt
    exact veirNumL_false.1 (Route.correct_notag rfl rfl h l rt fun h => by cases h)
  · intro h l rt
    have h1 : VeirNumT (ovfOf (q.M rt)) false false rt (q.m₀ rt l) (cntR K ds) q n := veirNumT_off.2 (veirNumL_false.2 (h l rt))
    exact ⟨veirNumT_pure h1, fun _ => h1⟩

/-- At the old options the gate is the old one. -/
theorem Route.gate_old {K : Kd} {ds : Array (Decl .impure)} : (Route.old K).gate ds = rcCheckR0 K ds := by
  simp [Route.gate, Route.gateP, Route.old, Route.ds, Route.pureDs, Route.items, Route.allItems, Accept.copyprop, Passes.backItems, Passes.without, Passes.itemsPasses,
    Passes.runPasses, Passes.runList_nil, rcCheckTag]

/-- **The text of the route.** There is no way to switch the gate off. -/
def Route.text (r : Route) (ds : Array (Decl .impure)) : Except String String :=
  let p := r.dsGate ds
  let ds' := p.1
  if p.2 then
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
  rw [Route.dsGate_eq] at h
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
    (hw : wcheck ds = true) (h : r.text ds = .ok txt) :
    ∃ q : VBuilt, txt = q.C.module.print ∧ r.Correct ds q n := by
  obtain ⟨hk, q, hq, hl, ht⟩ := Route.text_ok h
  exact ⟨q, ht, r.correct hm hw hk hq hl⟩

end Middle.Inline.Hyd
