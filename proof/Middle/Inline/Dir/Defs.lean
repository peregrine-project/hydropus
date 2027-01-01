import Middle.Inline.Tag.Link
import PureVeir.Proof.DirApply.FrontS

/-!
# Direct calls of closures in the route: the module, its table and its check

pure-veir's pass `dirMod` passes the arguments of a saturated closure call of arity 1 to 8 in registers. Here it
is applied to the output `C` of the emitter with reset and reuse, and the jumps and `natTag` follow:
`natTag on (loopMod lp (dirMod d applyRCLit inlineDec C))`.

**The order.** `dirMod` is first, because it reads the companions in the text that the emitter writes and replaces the whole of
`pg_apply_1`. `loopMod` changes a function that calls itself last, and `natTag` replaces `Nat` functions by name; neither
touches a companion or `pg_apply_1`, so after `dirMod` they do what they did.

* `dirC d C`: the module after the pass; `modD d on lp C`: after all three.
* `tableID d C root X`, `tableTD d on lp C X`: the functions that the knot runs; at `d = false` those of `Tag/Link.lean`
  (`tableTD_off`).
* `dirOutB d on lp C X`: their computed check, `tagOutB` with this table.
* `emitBuildD`, `rcCheckDir`: the emitter with `buildModule`, and the gate.
* `dirWhy C`: why the pass leaves the module `C` as it is.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.RcTag (tagT tagOKT)

namespace Middle.Inline.Dir

open Middle.Inline.Hyd Middle.Inline.Tag
open Middle.RouteRR.Rc0 (RcRt eV)
open Middle.RouteRR.RcM (VBuilt buildC)
open Middle.RouteRR.RcR (srcDs cntR rcCheckR0)

/-- The module of the emitter with calls of closures on registers. -/
def dirC (d : Bool) (C : Compiled) : Compiled := dirMod d applyRCLit inlineDec C

/-- **The module of the route**: the direct calls, then the jumps, then `natTag`. -/
def modD (d on lp : Bool) (C : Compiled) : Compiled := natTag on (loopMod lp (dirC d C))

/-- The functions of the emitted program after the pass, with the inline fast path of `pg_dec`. -/
def tableID (d : Bool) (C : Compiled) (root : Name) (X : Cnt) : List (ByteArray × MFunc) :=
  (tableSD d C root X).map fun q => (q.1, inlineDec q.2)

/-- The functions that the knot runs. -/
abbrev tableTD (d on lp : Bool) (C : Compiled) (X : Cnt) : List (ByteArray × MFunc) :=
  tagT on (loopT lp (tableID d C LcnfProof.PassB.mainName X))

/-- **The check of the functions**: `tagOutB` with the table of the module with direct calls, and the check of the inline fast
path of `pg_dec` for the new functions. -/
def dirOutB (d on lp : Bool) (C : Compiled) (X : Cnt) : Bool :=
  loopOKT lp (tableID d C LcnfProof.PassB.mainName X) &&
    tagOKT on (loopT lp (tableID d C LcnfProof.PassB.mainName X)) &&
    ((tableSD d C LcnfProof.PassB.mainName X).all fun q => inlOK q.2) &&
    typedRC (fueled 0 (tableTD d on lp C X)) && (tableTD d on lp C X).all fun q => !q.2.blocks.isEmpty

/-- **The emitter, the direct calls, the jumps, `natTag`, and `buildModule`.** -/
def emitBuildD (d on lp : Bool) (K : Kd) (ds : Array (Decl .impure)) : Option VBuilt :=
  match emitR eV LcnfProof.PassB.mainName (srcDs ds) K with
  | .ok C => if noMulB C then buildC (modD d on lp C) else none
  | .error _ => none

/-- **The gate of the module with direct calls.** -/
def rcCheckDir (on lp : Bool) (K : Kd) (ds : Array (Decl .impure)) : Bool :=
  rcCheckR0 K ds && match emitR eV LcnfProof.PassB.mainName (srcDs ds) K with
    | .ok C => dirOutB true on lp C (cntR K ds)
    | .error _ => false

/-- **The conclusion for a table `t`**: VeIR's run of the built module returns the box of `n` and every heap object that the run
allocated is freed, or the model over the functions `t`, with the multiplication `R`, fails at every fuel and level. The run starts from the memory `μ`. -/
def VeirNumK (R : OvfRt) (t : List (ByteArray × MFunc)) (rt : RcRt) (μ : MemoryState) (q : VBuilt) (n : Nat) : Prop :=
  (∃ r, interpretSym (q.M rt) E2E.rootSym #[] μ = .ok r ∧ RunFreed n μ r) ∨
  ∀ fi fuel lv, ∃ op, @knotRCN R E2E.Tm fi (fueled (fuel + 4) t) lv E2E.rootSym #[] μ = .fail op

theorem veirNumK_tag {R : OvfRt} {on lp : Bool} {rt : RcRt} {μ : MemoryState} {n : Nat} {X : Cnt} {q : VBuilt} :
    VeirNumK R (tableT on lp X) rt μ q n ↔ VeirNumT R on lp rt μ X q n := Iff.rfl

/-- Why the pass leaves the module as it is: the companions that it cannot read, and the functions other than `pg_apply_1`
that call through a pointer. `none`: the pass applies. -/
def dirWhy (C : Compiled) : Option String :=
  if dirOK C then none
  else
    let bad := C.module.funcs.filter fun f => (dirFn (dirPad (dirBad C)) C f).isNone
    let ind := C.module.funcs.filter fun f => f.name != "pg_apply_1" && hasInd f
    some s!"companions that the pass cannot read: {bad.map (·.name)}; other functions that call through a pointer: {ind.map (·.name)}"

/-- `dirWhy` gives a reason exactly when the pass does not apply. -/
theorem dirWhy_none {C : Compiled} : dirWhy C = none ↔ dirOK C = true := by
  unfold dirWhy; split <;> simp_all

theorem dirC_off (C : Compiled) : dirC false C = C := rfl

/-- If the pass does not apply, the module is the one without it. -/
theorem dirC_why {C : Compiled} {s : String} (h : dirWhy C = some s) (d : Bool) : dirC d C = C := by
  have h1 : dirOK C = false := by
    cases hc : dirOK C with
    | false => rfl
    | true => rw [dirWhy_none.2 hc] at h; cases h
  exact PureVeir.Proof.Dir.dirMod_off (by rw [h1, Bool.and_false])

theorem modD_off (on lp : Bool) (C : Compiled) : modD false on lp C = natTag on (loopMod lp C) := rfl

theorem tableID_off (C : Compiled) (root : Name) (X : Cnt) : tableID false C root X = tableIR root X := rfl

theorem tableTD_off (on lp : Bool) (C : Compiled) (X : Cnt) : tableTD false on lp C X = tableT on lp X := rfl

theorem emitBuildD_off (on lp : Bool) (K : Kd) (ds : Array (Decl .impure)) :
    emitBuildD false on lp K ds = emitBuildT on lp K ds := rfl

end Middle.Inline.Dir
