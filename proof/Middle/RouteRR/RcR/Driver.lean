import Middle.RouteRR.RcR.Defs
import Middle.RouteRR.RcM.Check

/-!
# The text of the emitter with reset and reuse, only after the gate

`reuseText K ds` is what a driver writes for the kinds `br0`, `brn0`, `brd0`: the text of the emitted module, if the gate
`rcCheckR0 K ds` holds and VeIR reads the built module from the text (`checkedText`). There is no way to switch the gate
off. `reuseText_ok`: a text gives every hypothesis of `leanVeirMR_of_front` on the emitter's side except `BudgetR ds`,
which bounds the run and not the module.
-/

open Lean Lean.Compiler.LCNF PureVeir.Compiler PureVeir.Proof.RcRlink

namespace Middle.RouteRR.RcR

open Middle.RouteRR.Rc0 (eV srcDs)
open Middle.RouteRR.RcM (VBuilt buildC buildModule checkedText FewFuncs)

/-- The kinds of the driver whose emitter is that of `leanVeirMR_of_front`. -/
def kindOf : String → Option Kd
  | "br0" => some .br
  | "brn0" => some .brn
  | "brd0" => some .brd
  | _ => none

/-- **The text of the emitter with reset and reuse, after the gate.** -/
def reuseText (K : Kd) (ds : Array (Decl .impure)) : Except String String :=
  if rcCheckR0 K ds then
    match emitR eV LcnfProof.PassB.mainName (srcDs ds) K with
    | .ok C =>
      if C.module.funcs.length < 2 ^ 59 then checkedText C else .error "too many functions"
    | .error e => .error s!"emitter: {e}"
  else .error "the gate rcCheckR0 rejects the program"

theorem checkedText_ok {C : Compiled} {txt : String} (h : checkedText C = .ok txt) :
    txt = C.module.print ∧ ∃ b, buildModule C.module = some b := by
  unfold checkedText at h
  dsimp only at h
  split at h
  · rename_i b _ hb
    split at h
    · cases h; exact ⟨rfl, b, hb⟩
    · cases h
  · cases h
  · cases h

/-- **A written text passed the gate**, and it is the text of a module that `emitBuildRCR0` gives. -/
theorem reuseText_ok {K : Kd} {ds : Array (Decl .impure)} {txt : String} (h : reuseText K ds = .ok txt) :
    rcCheckR0 K ds = true ∧ ∃ q : VBuilt, emitBuildRCR0 K ds = some q ∧ FewFuncs q ∧ txt = q.C.module.print := by
  unfold reuseText at h
  split at h
  · rename_i hk
    refine ⟨hk, ?_⟩
    split at h
    · rename_i C hC
      split at h
      · rename_i hl
        obtain ⟨h1, b, hb⟩ := checkedText_ok h
        refine ⟨⟨C, b⟩, ?_, hl, h1⟩
        unfold emitBuildRCR0
        rw [hC]
        simp only [buildC, hb]
      · cases h
    · cases h
  · cases h

end Middle.RouteRR.RcR
